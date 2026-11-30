-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaFinalMetadata.host_from_full_done
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T23:25:47.513085+00:00
-- url     : https://prove2.me/submissions/5e7ef516-74c5-487f-8bc8-f65323bb926c

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_9b.hex_63.Def_Submission_Weighted_Global_TernaryArenaSeedScoreReady
import Definitions.hex_bd.hex_f2.Def_Submission_Weighted_Global_TernaryArenaPostMemory
import Definitions.hex_11.hex_c4.Def_Submission_Weighted_Global_LightTernaryControllerFull
import Definitions.hex_88.hex_56.Def_Submission_Weighted_Global_TernaryArenaPrefixCommit
import Definitions.hex_c6.hex_1c.Def_Submission_Weighted_Global_TernaryArenaSeedCandidate
import Definitions.hex_f4.hex_ba.Def_Submission_Weighted_Global_TernaryArenaFinalMetadata
import Theorems.hex_23.hex_10.Thm_ThreeSum_WeightedGlobalArenaFinalMetadata_keep_low
import Theorems.hex_91.hex_0e.Thm_ThreeSum_WeightedGlobalArenaSeedScoreReady_count_eq
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaFinalMetadata
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory WeightedGlobalArenaPostMemory
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {p m F r : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaFinalMetadata
theorem _root_.solution (maps : Fin F→Weight m p) (τ cap K : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs) (seed : ℕ)
    (D : Candidate (config p r I A seed)) (μ ν : ℕ→ℤ)
    (H : D.FullDone K (4^fixedLength m) F (WeightedGlobalGoodOutputCatalog.raws maps τ)
      (WeightedGlobalGoodOutputCatalog.wordCodes maps τ) (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ ν)
    (hcap : 106≤I.capacity)
    (hheader : ∀i<106,i≠104→μ (addr I.free I.capacity 1+i)=
      (setup (r := r) maps τ cap Q (sourceInput I A seed D.data)).argv.getD i 0) :
    Seg ν (addr I.free I.capacity 1)
      (setup (r := r) maps τ cap Q (sourceInput I A seed D.data)).argv := by
  intro i hi
  have hii : i<106 := hi
  by_cases he : i=104
  · subst i
    change ν (addr I.free I.capacity 1+104)=
      ((setup (r := r) maps τ cap Q (sourceInput I A seed D.data)).front.count : ℤ)
    rw [WeightedGlobalArenaSeedScoreReady.count_eq maps τ cap Q I A seed D.data]
    exact H.2.count
  · rw [keep_low H.1 (by unfold addr; omega) (by omega)]
    exact (hheader i hii he).trans (List.getD_eq_getElem _ _ hi)
end ThreeSum.WeightedGlobalArenaFinalMetadata
