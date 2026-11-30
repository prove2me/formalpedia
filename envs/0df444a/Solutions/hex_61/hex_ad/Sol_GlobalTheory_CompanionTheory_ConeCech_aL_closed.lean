-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.aL_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:21.30308+00:00
-- url     : https://prove2.me/submissions/dbbdc759-acc5-47a0-94e8-0b2fbd799d5d

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_succ
import Theorems.hex_d6.hex_f9.Thm_GlobalTheory_CompanionTheory_ConeCech_cech_d_one_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution {p : ℕ} (β : Fin (p + 1) → Co A 1) (hβ : ∀ i j, CH.d _ 1 (β i) = CH.d _ 1 (β j)) :
    CH.d _ p (aL A β) = 0 := by
  induction p with
  | zero => exact cech_d_one_zero A
  | succ p ih =>
    rw [aL_succ, P.leibniz, ih _ fun i j => hβ _ _, map_sub, hβ 0 1, sub_self]
    simp
end GlobalTheory.CompanionTheory.ConeCech
