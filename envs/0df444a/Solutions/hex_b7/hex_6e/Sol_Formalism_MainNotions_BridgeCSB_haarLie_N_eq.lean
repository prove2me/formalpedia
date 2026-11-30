-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.haarLie_N_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:20.120005+00:00
-- url     : https://prove2.me/submissions/dbf3d44a-05d6-491c-852e-fa5eb45825b7

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_cf.hex_20.Thm_Formalism_MainNotions_BridgeCSB_continuous_expLie
import Theorems.hex_61.hex_eb.Thm_Formalism_MainNotions_BridgeCSB_unrealify_RL
import Theorems.hex_05.hex_51.Thm_Formalism_MainNotions_BridgeCSB_eL_bijective
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ κ : ℝ≥0∞, haarLie (Nset k r) κ = κ • (c • nuN k r) := by
  let E := (LinearEquiv.ofBijective (eL (k := k) (r := r)) eL_bijective).toContinuousLinearEquiv
  have hE : IsAddHaarMeasure ((volume : Measure (Ix k r → ℝ)).map E) := E.isAddHaarMeasure_map _
  set c := addHaarScalarFactor ((volume : Measure (Ix k r → ℝ)).map E) (volume : Measure (lieE (Nset k r))) with hc
  have hcpos : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hμ : (volume : Measure (Ix k r → ℝ)).map E = c • (volume : Measure (lieE (Nset k r))) :=
    isAddLeftInvariant_eq_smul _ _
  let F : lieE (Nset k r) → Mt k r := fun x => fun i j => NormedSpace.exp (unrealify (x : EuclideanSpace ℝ _)) i j
  have hFE : F ∘ E = Ex := by
    funext x
    show (fun i j => NormedSpace.exp (unrealify (RL (Lc x))) i j) = Ex x
    rw [unrealify_RL]; rfl
  have hFm : Measurable F := (continuous_expLie (Nset k r)).measurable
  refine ⟨c⁻¹, inv_ne_zero hcpos.ne', fun κ => ?_⟩
  have h2 : (volume : Measure (lieE (Nset k r))).map F = c⁻¹ • nuN k r := by
    have h3 : ((volume : Measure (Ix k r → ℝ)).map E).map F = nuN k r := by
      rw [Measure.map_map hFm E.continuous.measurable, hFE]; rfl
    rw [hμ, Measure.map_smul] at h3
    rw [← h3, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
  rw [← h2]
  rfl
end Formalism.MainNotions.BridgeCSB
