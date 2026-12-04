-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DescTest.fil_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:46.369032+00:00
-- url     : https://prove2.me/submissions/9d816331-bdca-4bfc-b613-322dadffa547

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Definitions.hex_3e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
import Theorems.hex_50.hex_4b.Thm_CrystallineSemistableComparison_B_pdPow_eq_fil
import Theorems.hex_4f.hex_23.Thm_GlobalTheory_CompanionTheory_AcrMod_acr_modp
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
universe w v u t
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DescTest
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
namespace GlobalTheory.CompanionTheory.DescTest
theorem _root_.solution (k : Bool) (n : ℕ) (ρ : ℕ → ℕ) (hk : k = false ∨ ρ = 0) (T : (F.pt κ).Elements) (r : ℕ) :
    (gObj F κ k n T).pdPow (ρ r) = T.1.Fil n (ρ r) := by
  have h := (GlobalTheory.CompanionTheory.AcrMod.acr_modp T.1 n).2.2.2.1
  rcases hk with rfl | rfl
  · exact (pdPow_eq_fil _ _ _).trans (h (ρ r))
  · have h0 : (gObj F κ false n T).pdPow 0 = T.1.Fil n 0 := (pdPow_eq_fil _ _ _).trans (h 0)
    rw [Thick.pdPow_zero] at h0
    exact (Thick.pdPow_zero _).trans h0
end GlobalTheory.CompanionTheory.DescTest
