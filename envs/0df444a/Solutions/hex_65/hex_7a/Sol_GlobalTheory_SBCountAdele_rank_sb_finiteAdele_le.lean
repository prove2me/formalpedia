-- Prove2me | solution 1 for GlobalTheory.SBCountAdele.rank_sb_finiteAdele_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:40:08.107602+00:00
-- url     : https://prove2.me/submissions/031d4ca5-a006-4bc1-a456-8f66e1c8ccc6

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_19.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatFinitePlaceCompletionLeAleph0
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_c8.hex_7d.Thm_GlobalTheory_SBCount_rank_sb_le_aleph0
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
open GlobalTheory GlobalTheory.SBCountAdele
namespace GlobalTheory.SBCountAdele
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ],
      Module.rank ℂ (SB (κ → Af F)) ≤ Cardinal.aleph0 := by
  intro F _ _ κ _
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele F
  exact GlobalTheory.SBCount.rank_sb_le_aleph0 _
end GlobalTheory.SBCountAdele
