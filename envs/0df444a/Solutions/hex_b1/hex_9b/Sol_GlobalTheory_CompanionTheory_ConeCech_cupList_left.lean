-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.cupList_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:50.109739+00:00
-- url     : https://prove2.me/submissions/53b2eb99-0709-408c-b0b1-0e9a22bdd13e

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_89.hex_25.Thm_CrystallineSemistableComparison_Auxff_unit_left
import Theorems.hex_b2.hex_6b.Thm_CrystallineSemistableComparison_Auxff_unit_right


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
theorem _root_.solution {k : ℕ} (l : Fin (k + 1) → Co A 1) :
    cupListC A l = (CH.mulP A).cupC (by omega : 1 + k = k + 1) (l 0) (cupListC A fun i => l i.succ) := by
  induction k with
  | zero =>
    have e1 : cupListC A l = (CH.mulP A).cupC (Nat.zero_add 1) (one0 A) (l (Fin.last 0)) := rfl
    have e2 : (cupListC A fun i : Fin 0 => l i.succ) = one0 A := rfl
    rw [e1, e2]
    exact (Auxff.unit_left A _).trans (Auxff.unit_right A _).symm
  | succ k ih =>
    have e1 : cupListC A l = (CH.mulP A).cupC (by omega : k + 1 + 1 = k + 1 + 1)
      (cupListC A fun i : Fin (k + 1) => l i.castSucc) (l (Fin.last (k + 1))) := rfl
    have e2 : (cupListC A fun i : Fin (k + 1) => l i.succ) = (CH.mulP A).cupC (by omega : k + 1 = k + 1)
      (cupListC A fun i : Fin k => l i.castSucc.succ) (l (Fin.last k).succ) := rfl
    rw [e1, e2, ih (fun i => l i.castSucc)]
    exact Auxff.assoc A _ _ (by omega : k + 1 = k + 1) (by omega) _ _ _
end GlobalTheory.CompanionTheory.ConeCech
