-- Prove2me | solution 1 for GlobalTheory.T.lseq_of_flat_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:15.900752+00:00
-- url     : https://prove2.me/submissions/a2fd902a-728a-4786-ad56-0d5a2900189d

import Mathlib
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_ab.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTowerStatement
import Theorems.hex_ad.hex_ba.Thm_GlobalTheory_CompanionTheory_TowFlat_nonempty_lSeq_tsys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W : Type) [CommRing W] (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W)) (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j)), (∀ c, FlatL l c (Kt c)) → (∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j)) → ∀ j, Nonempty (LSeq l (tsys l Kt ψ hψ j) (tsys l Kt ψ hψ (j + 1))) := by
  first | exact @GlobalTheory.CompanionTheory.TowFlat.nonempty_lSeq_tsys | exact GlobalTheory.CompanionTheory.TowFlat.nonempty_lSeq_tsys | (intros; apply GlobalTheory.CompanionTheory.TowFlat.nonempty_lSeq_tsys <;> assumption)
end _root_.GlobalTheory.T
