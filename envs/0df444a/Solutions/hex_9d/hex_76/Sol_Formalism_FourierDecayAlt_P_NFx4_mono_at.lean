-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.mono_at
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:48:07.192157+00:00
-- url     : https://prove2.me/submissions/2e34aaf6-b905-409d-8833-ac427706d5c3

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Mathlib.Tactic
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem _root_.solution (ζ0 : ℂ) (j l : ℕ) :
    mono ζ0 j l ζ0 = (if j = 0 ∧ l = 0 then 1 else 0) ∧
      dZ (mono ζ0 j l) ζ0 = (if j = 1 ∧ l = 0 then 1 else 0) ∧
      dZb (mono ζ0 j l) ζ0 = (if j = 0 ∧ l = 1 then 1 else 0)  := by
  have ha : HasFDerivAt (fun w : ℂ => w - ζ0) (ContinuousLinearMap.id ℝ ℂ) ζ0 := (hasFDerivAt_id ζ0).sub_const ζ0
  have hb : HasFDerivAt (fun w : ℂ => star w - star ζ0) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ζ0 :=
    (Complex.conjCLE.hasFDerivAt (x := ζ0)).sub_const (star ζ0)
  have hf := (ha.pow j).mul (hb.pow l)
  have hm : mono ζ0 j l = fun w => (w - ζ0) ^ j * (star w - star ζ0) ^ l := rfl
  have hd' : fderiv ℝ (mono ζ0 j l) ζ0 = _ := hf.fderiv
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]; rcases j with _ | j <;> rcases l with _ | l <;> simp
  · unfold NF.dZ
    rw [hd']
    rcases j with _ | _ | j <;> rcases l with _ | _ | l <;> simp [Complex.ext_iff] <;> norm_num
  · unfold NF.dZb
    rw [hd']
    rcases j with _ | _ | j <;> rcases l with _ | _ | l <;> simp [Complex.ext_iff] <;> norm_num

