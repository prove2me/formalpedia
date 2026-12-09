-- Prove2me | solution 1 for HKOT23.FiniteDecoder.rounded_estimator_event_measurable
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T00:50:54.617995+00:00
-- url     : https://prove2.me/submissions/e7128062-14e0-4c7c-a0c5-432cd0f92efc

import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
set_option linter.all false

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

private noncomputable def chop (f : ℕ) (x : ℝ) : ℤ :=
  if x < 0 then -⌊(2:ℝ)^f*(-x)⌋ else ⌊(2:ℝ)^f*x⌋

private theorem measurable_chop (f : ℕ) : Measurable (chop f) := by
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const)
  · exact (Int.measurable_floor.comp (measurable_const.mul measurable_id.neg)).neg
  · exact Int.measurable_floor.comp (measurable_const.mul measurable_id)

theorem solution (d m f : ℕ) (B : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) :
    let chopR (x : ℝ) : ℤ := if x < 0 then -⌊(2:ℝ)^f*(-x)⌋ else ⌊(2:ℝ)^f*x⌋
    let R (V : Matrix.unitaryGroup (Fin d) ℂ × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
      fun i j => ((2:ℂ)^f)⁻¹ *
        ((chopR (HKOT23.columnProjector V.1.val V.2 i j).re : ℂ) +
          (chopR (HKOT23.columnProjector V.1.val V.2 i j).im : ℂ)*Complex.I)
    MeasurableSet {x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d |
      2*r < ‖B-(((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t)) + 1‖} := by
  intro chopR R
  letI : MeasurableSpace (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℂ))
  letI : BorelSpace (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℂ))
  let X := Matrix.unitaryGroup (Fin d) ℂ × Fin d
  have hcol (i : Fin d) : Measurable (fun V : X => V.1.val i V.2) := by
    have H : (fun V : X => V.1.val i V.2) =
        (fun V : X => ∑ j : Fin d, if V.2=j then V.1.val i j else 0) := by
      funext V
      simp
    rw [H]
    apply Finset.measurable_sum
    intro j _
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    · have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => U.val i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
      exact hcont.measurable.comp measurable_fst
    · exact measurable_const
  have hproj (i j : Fin d) :
      Measurable (fun V : X => HKOT23.columnProjector V.1.val V.2 i j) :=
    (hcol i).mul (Complex.continuous_conj.measurable.comp (hcol j))
  have hcast : Measurable (fun z : ℤ => (z:ℂ)) := measurable_of_countable _
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    apply measurable_const.mul
    apply Measurable.add
    · exact hcast.comp ((measurable_chop f).comp (Complex.continuous_re.measurable.comp (hproj i j)))
    · exact (hcast.comp ((measurable_chop f).comp (Complex.continuous_im.measurable.comp (hproj i j)))).mul
        measurable_const
  have H : Measurable (fun x : Fin m → X => ∑ t, R (x t)) := by
    exact Finset.measurable_sum _ (fun t _ => hR.comp (measurable_pi_apply t))
  let c : ℝ := ((d:ℝ)+1)/(m:ℝ)
  let E : (Fin m → X) → Matrix (Fin d) (Fin d) ℂ := fun x => B-c • (∑ t, R (x t)) + 1
  have hC : Measurable (fun _ : Fin m → X => c) := measurable_const
  have hm : Measurable (fun x : Fin m → X => c • (∑ t, R (x t))) :=
    Measurable.smul hC H
  have hB : Measurable (fun _ : Fin m → X => B) := measurable_const
  have h1 : Measurable (fun _ : Fin m → X => (1 : Matrix (Fin d) (Fin d) ℂ)) := measurable_const
  have hE : Measurable E := Measurable.add (Measurable.sub hB hm) h1
  have hN : Measurable (norm : Matrix (Fin d) (Fin d) ℂ → ℝ) :=
    continuous_norm.measurable
  have hlt : MeasurableSet {x : Fin m → X | 2*r < ‖E x‖} :=
    measurableSet_lt (measurable_const (a := 2*r)) (hN.comp hE)
  exact hlt
