-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.aL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:54:59.846329+00:00
-- url     : https://prove2.me/submissions/721b12f1-0c3c-4455-8c1b-5880cb0cb45e

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_succ
import Theorems.hex_b1.hex_9b.Thm_GlobalTheory_CompanionTheory_ConeCech_cupList_left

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
theorem _root_.solution {p : ℕ} (β : Fin (p + 1) → Co A 1) : aL A β = cupListC A fun k : Fin p => β k.castSucc - β k.succ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [aL_succ, ih, cupList_left]
    rfl
end GlobalTheory.CompanionTheory.ConeCech
