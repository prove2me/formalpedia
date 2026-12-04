-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinOverO.sq_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:36:05.851232+00:00
-- url     : https://prove2.me/submissions/f9168aaa-f40f-40e9-8eb2-36d205d6641e

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_d6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableFamilyPropertiesStatement
import Definitions.hex_94.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapOAffine
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_CompanionTheory_FinOverO_tau_inj
import Theorems.hex_1d.hex_68.Thm_GlobalTheory_CompanionTheory_FinOverO_tau_surj
import Theorems.hex_67.hex_c2.Thm_GlobalTheory_CompanionTheory_FinOverO_tau_ex
import Theorems.hex_c2.hex_c7.Thm_GlobalTheory_CompanionTheory_FinOverO_tau_comp
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinOverO
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
variable (a c b : IdF A) (hbc : ∀ T, b.S T ≤ c.S T) (hca : ∀ T, c.S T ≤ a.S T)
namespace GlobalTheory.CompanionTheory.FinOverO
theorem _root_.solution (j : ℕ) :
    Function.Exact ((sqLe (a := c) (b := b) (a' := a) (b' := b) hca (fun _ => le_rfl)).pull j)
      ((sqLe (a := a) (b := b) (a' := a) (b' := c) (fun _ => le_rfl) hbc).pull j) := by
  have inj : ∀ n, Function.Injective ((sqLe (a := c) (b := b) (a' := a) (b' := b) hca (fun _ => le_rfl)).hom.f n) :=
    fun n f g h => funext fun s => tau_inj a c b hca _ _ _ (congrFun h s)
  have surj : ∀ n, Function.Surjective ((sqLe (a := a) (b := b) (a' := a) (b' := c) (fun _ => le_rfl) hbc).hom.f n) := by
    intro n f
    choose y hy using fun s : ComposableArrows C n => tau_surj a c b hbc _ (f s)
    exact ⟨y, funext hy⟩
  have ex : ∀ n, Function.Exact ((sqLe (a := c) (b := b) (a' := a) (b' := b) hca (fun _ => le_rfl)).hom.f n)
      ((sqLe (a := a) (b := b) (a' := a) (b' := c) (fun _ => le_rfl) hbc).hom.f n) := by
    intro n f
    constructor
    · intro h
      choose y hy using fun s : ComposableArrows C n => tau_ex a c b hbc hca _ (f s) (congrFun h s)
      exact ⟨y, funext hy⟩
    · rintro ⟨g, rfl⟩
      exact funext fun s => tau_comp a c b hbc hca _ (g s)
  obtain ⟨δ, -, -, e1, -, -⟩ := CrystallineSemistableComparison.P.les _ _ inj ex surj
  exact e1 j
end GlobalTheory.CompanionTheory.FinOverO
