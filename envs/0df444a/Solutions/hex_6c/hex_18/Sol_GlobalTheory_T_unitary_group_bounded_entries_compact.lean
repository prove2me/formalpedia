-- Prove2me | solution 1 for GlobalTheory.T.unitary_group_bounded_entries_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:02.389766+00:00
-- url     : https://prove2.me/submissions/94fcb70e-1786-48f4-a498-f2af3fb99d9c

import Mathlib
import Definitions.hex_9e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupBoundedEntriesCompact
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupBoundedEntriesCompactStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_20.hex_dc.Thm_GlobalTheory_UnitaryEntriesCompact_exists_compact_of_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 → ∀ K : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), IsCompact K → ∃ C : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ J), IsCompact C ∧ ∀ g : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ J, (∀ i j, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat g i j ∈ K) → g ∈ C := by
  first | exact @GlobalTheory.UnitaryEntriesCompact.exists_compact_of_entries | exact GlobalTheory.UnitaryEntriesCompact.exists_compact_of_entries | (intros; apply GlobalTheory.UnitaryEntriesCompact.exists_compact_of_entries <;> assumption)
end _root_.GlobalTheory.T
