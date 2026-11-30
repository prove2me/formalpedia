-- Prove2me | solution 1 for GlobalTheory.MaxCuspCheck.premises_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:11:14.884598+00:00
-- url     : https://prove2.me/submissions/5de2d8bf-5dc5-49a8-b7fa-7ab75cffd508

import Mathlib
import Definitions.hex_1e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermitianMatrixRealizesCuspCoords
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspMemCuspFormsOfKilledCoefZero
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArithmeticGroupCuspCentreLattice
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TransvMemZGam
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsExpoScalar
import Theorems.hex_43.hex_4c.Thm_GlobalTheory_MaxCuspCheck_basis_exists
import Theorems.hex_23.hex_27.Thm_GlobalTheory_MaxCuspCheck_cover_one
import Theorems.hex_a9.hex_32.Thm_GlobalTheory_MaxCuspCheck_chi_zero
import Theorems.hex_23.hex_e1.Thm_GlobalTheory_MaxCuspCheck_isExpo_zero
import Theorems.hex_27.hex_20.Thm_GlobalTheory_MaxCuspCheck_killed_zero
import Theorems.hex_ca.hex_3d.Thm_GlobalTheory_MaxCuspCheck_exists_expo_scalar
import Theorems.hex_72.hex_86.Thm_GlobalTheory_MaxCuspCheck_not_killed_scalar
import Theorems.hex_34.hex_9e.Thm_GlobalTheory_exists_cuspData_hyperbolic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MaxCuspCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r ρ : ℕ}
namespace GlobalTheory.MaxCuspCheck
theorem _root_.solution : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
    (X : Data E 2), X.dom.Nonempty ∧ (∃ ξ, X.IsIso ξ) ∧
    (∀ ξ, X.IsIso ξ → ∃ cu : CuspFD X 1, ξ ∈ Submodule.span E (Set.range cu.e)) ∧
    (∀ cu : CuspFD X 1, ∃ bs, IsZBasis X cu bs) ∧
    (∀ γ ∈ X.Γ, X.χ 0 γ = 1) ∧
    ∃ (cu : CuspFD X 1) (χ χ' : Matrix (Fin 1) (Fin 1) E), IsExpoFD X cu χ ∧ KilledFD X cu χ 0 ∧
      IsExpoFD X cu χ' ∧ ¬ KilledFD X cu χ' 0 := by
  obtain ⟨X, -, -, hd, ⟨ξ, hξ⟩, -⟩ := GlobalTheory.exists_cuspData_hyperbolic
  obtain ⟨cu, -⟩ := cover_one X.toData ξ hξ
  obtain ⟨n, hn, he⟩ := exists_expo_scalar X.toData cu
  exact ⟨_, _, _, _, X.toData, hd, ⟨ξ, hξ⟩, cover_one _, basis_exists _, chi_zero _, cu, 0, _,
    isExpo_zero _ cu, killed_zero _ cu le_rfl, he, not_killed_scalar _ cu hn le_rfl⟩
end GlobalTheory.MaxCuspCheck
