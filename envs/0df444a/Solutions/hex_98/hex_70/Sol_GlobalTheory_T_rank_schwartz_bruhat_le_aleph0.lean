-- Prove2me | solution 1 for GlobalTheory.T.rank_schwartz_bruhat_le_aleph0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:02.887739+00:00
-- url     : https://prove2.me/submissions/e49d7503-3041-47f8-93a3-85eab7e7614a

import Mathlib
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0
import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_65.hex_7a.Thm_GlobalTheory_SBCountAdele_rank_sb_finiteAdele_le
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], Module.rank ℂ (SB (κ → Af F)) ≤ Cardinal.aleph0 := by
  first | exact @GlobalTheory.SBCountAdele.rank_sb_finiteAdele_le | exact GlobalTheory.SBCountAdele.rank_sb_finiteAdele_le | (intros; apply GlobalTheory.SBCountAdele.rank_sb_finiteAdele_le <;> assumption)
end _root_.GlobalTheory.T
