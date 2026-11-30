-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.dp_EE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:27.163461+00:00
-- url     : https://prove2.me/submissions/bc6bd9a0-ab82-482b-8b35-5bd12aed6aef

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_c6.hex_b4.Thm_GlobalTheory_CompanionTheory_NatCoh_face_E
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_CompanionTheory_NatCoh_face_EE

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
theorem _root_.solution {p : ℕ} (φ : Ch (p + 1) → Vv N) (a b : ℕ) (m : Ch p) :
    dp N φ (E b (E a m)) = dp N (fun x => φ (E b x)) (E a m) + (-1 : ℤ) ^ (p + 1) • φ (E (a + b) m) := by
  unfold dp
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [face_E]; simp
  · rw [face_EE]; simp
end GlobalTheory.CompanionTheory.NatCoh
