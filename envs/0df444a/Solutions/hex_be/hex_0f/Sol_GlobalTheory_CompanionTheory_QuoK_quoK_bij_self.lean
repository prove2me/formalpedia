-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuoK.quoK_bij_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:37:25.148595+00:00
-- url     : https://prove2.me/submissions/9237da76-b664-4ca6-b1b7-9cf24a13e841

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_2f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCover
import Theorems.hex_b3.hex_61.Thm_GlobalTheory_CompanionTheory_QuoK_toSq_bijective_of_bot
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuoK
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
namespace GlobalTheory.CompanionTheory.QuoK
theorem _root_.solution {u : ℕ} (𝒱 : Set X.Opens) (j : ℕ) (h : Function.Bijective (resK q (KS q u 𝒱) j)) :
    Function.Bijective (quoK q (KS q u 𝒱) (u : ℤ) j) := by
  have hB := toSq_bijective_of_bot (sFil (KS q u 𝒱) 0) (sFil (KS q u 𝒱) (u : ℤ)) (fun T => T.obj.pdPow_zero)
    (fun T => by
      have h := T.property.1.1
      change T.obj.pdPow ((u : ℤ).toNat) = ⊥
      rw [Int.toNat_natCast]
      exact h) j
  exact hB.comp h
end GlobalTheory.CompanionTheory.QuoK
