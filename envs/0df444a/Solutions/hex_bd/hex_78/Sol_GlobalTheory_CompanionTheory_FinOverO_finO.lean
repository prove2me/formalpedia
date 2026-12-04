-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinOverO.finO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:52:01.463621+00:00
-- url     : https://prove2.me/submissions/39861608-e6bb-4dc1-ab41-a7e21da0ab3d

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
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_CompanionTheory_FinOverO_range_fin
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_CompanionTheory_FinOverO_fin_surj
import Theorems.hex_b6.hex_56.Thm_GlobalTheory_CompanionTheory_FinOverO_fin_bij
import Theorems.hex_9a.hex_da.Thm_GlobalTheory_CompanionTheory_FinOverO_inU_top
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_T_cech_refinement_cohomology_bijective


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
namespace GlobalTheory.CompanionTheory.FinOverO
theorem _root_.solution : KH.LocGr → KH.PolyTf → KH.GlobSerreSt → KH.GrCechFin → FinO := by
  intro hLoc hPoly hSer hCech O _ _ l s hb X q _ U 𝒱 h𝒱 r r' hr hr' j
  have hU : Used (TF l s : ObjectProperty (Thick (nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥)))) :=
    Or.inl ⟨rfl, l, s, rfl⟩
  have h1 : TO q l s (Set.range U.U) ≤ TO q l s {⊤} :=
    fun T hT => ⟨hT.1, ⊤, rfl, inU_top T⟩
  have h2 : TO q l s 𝒱 ≤ TO q l s {⊤} :=
    fun T hT => ⟨hT.1, ⊤, rfl, inU_top T⟩
  have c1 : ∀ W ∈ ({⊤} : Set X.Opens), W ≤ sSup (Set.range U.U) := by
    rintro W rfl
    rw [sSup_range, U.cover]
  have c2 : ∀ W ∈ ({⊤} : Set X.Opens), W ≤ sSup 𝒱 := by
    rintro W rfl
    rw [h𝒱]
  have B1 := (GlobalTheory.T.cech_refinement_cohomology_bijective _ hU _ _ h1 c1 j).1 r r'
  have B2 := (GlobalTheory.T.cech_refinement_cohomology_bijective _ hU _ _ h2 c2 j).1 r r'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r' = r + n := ⟨(r' - r).toNat, by omega⟩
  have hR := range_fin hLoc hPoly hSer hCech l s hb q U n r r' hn hr' j
  exact fin_surj _ B2.2 (fin_bij _ B1 hR)
end GlobalTheory.CompanionTheory.FinOverO
