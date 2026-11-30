-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_exists_complement_sample_638be8e2b679
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:32.598204+00:00
-- url     : https://prove2.me/submissions/45b5c635-3d65-4e48-ae9d-e67db89e11e6

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg
import Theorems.hex_1c.hex_19.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_UDelInv_le_sample_3b654ebfc2f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution : ∃ V', IsComplInV (Fin 3) 2 1 V' := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (UDelInv (Fin 3) 2 1)
  refine ⟨W ⊓ antisymSpace (Fin 3) 2 1, inf_le_right, hW.disjoint.symm.mono_left inf_le_left, ?_⟩
  rw [sup_comm, ← sup_inf_assoc_of_le W UDelInv_le_sample, hW.sup_eq_top, top_inf_eq]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
