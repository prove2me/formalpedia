-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.dp0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:19:34.652675+00:00
-- url     : https://prove2.me/submissions/b9bd7602-976a-4621-82b0-8a3f124a5619

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_a5.hex_59.Thm_GlobalTheory_CompanionTheory_NatCoh_cochain_degree_zero_subsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution (φ : Ch 0 → Vv N) (t : Ch 1) : dp N φ t = φ m0 := by
  change ∑ i : Fin 1, (-1 : ℤ) ^ (i : ℕ) • φ (face i.castSucc t) = φ m0
  rw [Fin.sum_univ_one, cochain_degree_zero_subsingleton (face _ t) m0]
  simp
end GlobalTheory.CompanionTheory.NatCoh
