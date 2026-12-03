-- Prove2me | solution 1 for PI.AmpOrbQuot.Phi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:58.674813+00:00
-- url     : https://prove2.me/submissions/f3499051-be48-446b-962d-0ae13860b2ef

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_d8.hex_b4.Thm_PI_AmpOrbQuot_continuousAt_inv_of_det
import Theorems.hex_f5.hex_26.Thm_PI_AmpOrbQuot_continuous_ofM
import Theorems.hex_59.hex_a6.Thm_PI_AmpOrbQuot_continuous_toMt
import Theorems.hex_1f.hex_7d.Thm_PI_AmpOrbQuot_rhaar_props
import Theorems.hex_94.hex_5d.Thm_PI_AmpOrbQuot_rstab_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
variable {g μR K}
namespace PI.AmpOrbQuot
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) (hμ : IsHaarOn (RStab k r g) μR)
    (m : ℕ) {y : PairSp k r} (hy : y.1.2 ∈ interior (K m)) : Phi g μR K m y ≠ 0 := by
  let G : Mt k r → Mt k r := fun a => fun i j => ((Matrix.of a)⁻¹ * Matrix.of y.1.2) i j
  have hdet : Continuous (fun a : Mt k r => (Matrix.of a).det) := (continuous_ofM continuous_id).matrix_det
  have hO : IsOpen {a : Mt k r | (Matrix.of a).det ≠ 0} := isOpen_ne_fun hdet continuous_const
  have hG : ContinuousOn G {a : Mt k r | (Matrix.of a).det ≠ 0} := by
    intro x hx
    have hout : Continuous (fun M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ =>
        (fun i j => (M * Matrix.of y.1.2) i j : Mt k r)) :=
      continuous_toMt (continuous_id.matrix_mul continuous_const)
    exact (hout.continuousAt.comp ((continuousAt_inv_of_det hx).comp
      (continuous_ofM continuous_id).continuousAt)).continuousWithinAt
  have hV := hG.isOpen_inter_preimage hO (isOpen_interior (s := K m))
  have h1 : (fun i j => (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j : Mt k r) ∈
      ({a : Mt k r | (Matrix.of a).det ≠ 0} ∩ G ⁻¹' interior (K m)) ∩ RS k r g := by
    refine ⟨⟨?_, ?_⟩, rstab_one hg⟩
    · show (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ).det ≠ 0
      rw [Matrix.det_one]; exact one_ne_zero
    · show (fun i j => ((1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)⁻¹ * Matrix.of y.1.2) i j) ∈ interior (K m)
      rw [inv_one, Matrix.one_mul]; exact hy
  have hpos := (rhaar_props hg hμ).2 _ hV ⟨_, h1⟩
  intro h0
  apply hpos
  refine measure_mono_null ?_ h0
  rintro a ⟨-, ha⟩
  exact interior_subset (s := K m) ha
end PI.AmpOrbQuot
