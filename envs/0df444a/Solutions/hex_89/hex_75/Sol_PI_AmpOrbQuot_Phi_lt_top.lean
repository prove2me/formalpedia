-- Prove2me | solution 1 for PI.AmpOrbQuot.Phi_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:23:12.961561+00:00
-- url     : https://prove2.me/submissions/16315676-8591-43bc-b80c-33f93aa5d45b

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_f5.hex_26.Thm_PI_AmpOrbQuot_continuous_ofM
import Theorems.hex_59.hex_a6.Thm_PI_AmpOrbQuot_continuous_toMt
import Theorems.hex_db.hex_2d.Thm_PI_AmpOrbQuot_isClosed_NS
import Theorems.hex_51.hex_45.Thm_PI_AmpOrbQuot_nset_inv
import Theorems.hex_3c.hex_b0.Thm_PI_AmpOrbQuot_nset_mul
import Theorems.hex_1f.hex_7d.Thm_PI_AmpOrbQuot_rhaar_props
import Theorems.hex_bc.hex_98.Thm_PI_AmpRootCommon_uh_mul_inv
import Theorems.hex_72.hex_20.Thm_ReciprocityTheory_Gal_isClosed_NS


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
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) (hμ : IsHaarOn (RStab k r g) μR) (hKc : ∀ m, IsCompact (K m))
    (m : ℕ) {y : PairSp k r} (hy : y.1.2 ∈ NS k r) : Phi g μR K m y < ⊤ := by
  set n : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := Matrix.of y.1.2
  have hnU : n ∈ UH (Hpk k r) := hy.1
  let F : Mt k r → Mt k r := fun x => fun i j => (n * (Matrix.of x)⁻¹) i j
  have hF : ContinuousOn F (K m ∩ NS k r) := by
    intro x hx
    have hout : Continuous (fun M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ => (fun i j => (n * M) i j : Mt k r)) :=
      continuous_toMt (continuous_const.matrix_mul continuous_id)
    exact (hout.continuousAt.comp ((continuousAt_inv_of_uh hx.2.1).comp
      (continuous_ofM continuous_id).continuousAt)).continuousWithinAt
  have hC : IsCompact (F '' (K m ∩ NS k r)) := ((hKc m).inter_right isClosed_NS).image_of_continuousOn hF
  have hsub : {a | nInv g a y ∈ K m} ∩ RS k r g ⊆ F '' (K m ∩ NS k r) := by
    rintro a ⟨ha, haR⟩
    have haU : Matrix.of a ∈ UH (Hpk k r) := haR.1.1
    refine ⟨nInv g a y, ⟨ha, ?_⟩, ?_⟩
    · show (Matrix.of a)⁻¹ * n ∈ Nset k r
      exact nset_mul (nset_inv haR.1) hy
    · have hu : IsUnit (Matrix.of a).det := isUnit_iff_ne_zero.2 (det_ne_of_uh haU)
      have hm : n * ((Matrix.of a)⁻¹ * n)⁻¹ = Matrix.of a := by
        rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, uh_mul_inv hnU,
          Matrix.one_mul]
      funext i j
      exact congrFun (congrFun hm i) j
  have hc : μR (RS k r g)ᶜ = 0 := hμ.2.2.1
  unfold Phi
  rw [← measure_inter_conull hc]
  exact lt_of_le_of_lt (measure_mono hsub) ((rhaar_props hg hμ).1 _ hC)
end PI.AmpOrbQuot
