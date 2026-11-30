-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwCok.lim_cokernel_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:55.813264+00:00
-- url     : https://prove2.me/submissions/ab143270-232c-4c4a-9ba9-0e7c50b84362

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatibleStatement
import Definitions.hex_e4.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevel
import Theorems.hex_e3.hex_a7.Thm_GlobalTheory_CompanionTheory_TwCok_pow_torsion_bounded
import Theorems.hex_02.hex_2c.Thm_GlobalTheory_CompanionTheory_TwCok_conn_smul
import Theorems.hex_b6.hex_19.Thm_GlobalTheory_CompanionTheory_TwCok_conn_kill
import Theorems.hex_66.hex_a7.Thm_GlobalTheory_CompanionTheory_TwCok_lift_of_conn_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwCok
variable {W : Type} [CommRing W] {l : ℕ} {S S' : Sys.{1} W}
namespace GlobalTheory.CompanionTheory.TwCok
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsNoetherianRing W] (l : ℕ) (S S' : Sys.{1} W)
    (_ : LSeq l S S'), (∀ n, IsArtinian W (S.M n)) → Module.Finite W S'.lim →
    ∃ c : ℕ, ∀ n (x : S.M n), ∃ y : S.lim, y.1 n = ((l : W) ^ c) • x := by
  intro W _ _ l S S' Q hA hF
  obtain ⟨c, hc⟩ := pow_torsion_bounded ((l : W)) S'.lim
  refine ⟨c, fun n x => lift_of_conn_zero Q hA n _ (fun a => ?_)⟩
  have h0 : conn Q n ((l : W) ^ c • x) = 0 := by
    rw [← conn_smul]
    exact hc n _ (conn_kill Q n x)
  have h3 := congrArg (fun v : S'.lim => (v : ∀ m, S'.M m) a) h0
  simpa [conn] using h3
end GlobalTheory.CompanionTheory.TwCok
