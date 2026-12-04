-- Prove2me | solution 1 for GlobalTheory.T.cartan_commuting_isometries_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:36.742079+00:00
-- url     : https://prove2.me/submissions/e3168b70-afab-4c95-8f7e-3951124f7103

import Mathlib
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBoundedStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_d1.hex_2c.Thm_GlobalTheory_isCartan_entries_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsCartan M θ → ∃ R : ℝ, ∀ A : Matrix (Fin n) (Fin n) ℂ, A.transpose * M * A.map star = M → A * θ = θ * A → ∀ i j, ‖A i j‖ ≤ R := by
  first | exact @GlobalTheory.isCartan_entries_bounded | exact GlobalTheory.isCartan_entries_bounded | (intros; apply GlobalTheory.isCartan_entries_bounded <;> assumption)
end _root_.GlobalTheory.T
