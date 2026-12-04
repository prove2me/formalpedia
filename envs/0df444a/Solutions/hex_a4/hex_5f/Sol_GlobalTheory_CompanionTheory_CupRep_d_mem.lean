-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.d_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:33:59.968816+00:00
-- url     : https://prove2.me/submissions/8741165f-c211-45d8-9344-bbc34677ddd4

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution {a : IdF A} {k : ℕ} {f : CH.Cn (CH.modF A) k} (hf : f ∈ FC a k) :
    CH.d (CH.modF A) k f ∈ FC a (k + 1) := by
  refine mem_FC.2 fun s => ?_
  change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (show A.obj (s.obj (Fin.last (k + 1))) from
    (A.map (toLast i s)).hom (f (face i s)))) ∈ a.S _
  exact Ideal.sum_mem _ fun i _ => zsmul_mem (a.map_mem _ (mem_FC.1 hf (face i s))) _
end GlobalTheory.CompanionTheory.CupRep
