-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.serre_Ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:00:00.84325+00:00
-- url     : https://prove2.me/submissions/1e5b2d51-a191-4270-b0bf-55b379887d1c

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_da.hex_7c.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_step
import Theorems.hex_44.hex_65.Thm_GlobalTheory_CompanionTheory_CechSerre_psi_exists
import Theorems.hex_94.hex_e4.Thm_GlobalTheory_CompanionTheory_CechSerre_Ff_top_subsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (𝒮 : Serre.{w} R) (K : DCx.{w} R) (n : ℕ)
    (h : ∀ p q, p + q = n → 𝒮.P ((colH K q).H p)) : ∀ k a, a + k = n + 1 → 𝒮.P (Ff K n a) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    obtain rfl : a = n + 1 := by omega
    exact 𝒮.zero _ (Ff_top_subsingleton K n)
  | succ k ih =>
    intro a ha
    obtain ⟨q, hq⟩ : ∃ q, a + q = n := ⟨n - a, by omega⟩
    obtain ⟨ψ, hψ⟩ := psi_exists K n a q hq
    exact serre_step 𝒮 (clsZ K n a) ψ (Ff K n (a + 1)) hψ (ih (a + 1) (by omega)) (h a q hq)
end GlobalTheory.CompanionTheory.CechSerre
