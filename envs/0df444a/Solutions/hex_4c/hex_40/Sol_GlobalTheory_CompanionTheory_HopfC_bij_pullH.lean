-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.bij_pullH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:49:50.525496+00:00
-- url     : https://prove2.me/submissions/f122b818-3485-4bee-b40f-021f39dd6fa8

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_0f.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormulaStatement
import Definitions.hex_02.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZeroStatement
import Definitions.hex_44.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1FormulaPositiveDegreeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1DegreeZeroFormulaStatement
import Definitions.hex_64.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialValueOfFactorPullbacksStatement
import Definitions.hex_09.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFaceOfOneCocycleEqZeroStatement
import Definitions.hex_ad.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMapsStatement
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionMulLeftRightAndOneStatement
import Definitions.hex_e4.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLinearInFunctionalStatement
import Definitions.hex_63.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitUniversalEqPullbackBoxEvaluationStatement
import Definitions.hex_2e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRightStatement
import Definitions.hex_ab.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormulaStatement
import Definitions.hex_71.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeCocyclesLiftToNerveStatement
import Definitions.hex_3d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoiceStatement
import Definitions.hex_8b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductCompatibleWithComparisonStatement
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SteinCocyclesDegreeZeroAreConstantsStatement
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFunctorCategoryOfMeetLatticeStatement
import Definitions.hex_6a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorSpaceHasBasisOfDimensionStatement
import Definitions.hex_60.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorSquareTransportAlongEquivStatement
import Definitions.hex_af.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferSumProjectionsDegreeZero
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_0e.hex_74.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_eq_mk
import Theorems.hex_e4.hex_1d.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_surjective
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_CompanionTheory_HopfC_pullH_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R} {E : Type} [Category.{0} E]
    {F' : E ⥤ CommAlgCat.{0} R} {π : CoefMap (RingHom.id R) F' G} (hπ : AllQIso π) (n : ℕ) :
    Function.Bijective (pullH π n) := by
  obtain ⟨h0, hs⟩ := hπ
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨z, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective F' n c
    rw [GlobalTheory.CompanionTheory.HopfC.pullH_mk, GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_zero] at hc
    rw [GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_zero]
    have hz : MainStatements.Hodge.dn F' n z.1 = 0 := LinearMap.mem_ker.mp z.2
    cases n with
    | zero =>
      have hc' : MainStatements.Hodge.pulln π 0 z.1 = 0 := (Submodule.mem_bot R).mp hc
      obtain ⟨y, hy⟩ := h0.1 z.1 hz ⟨0, by simp [hc']⟩
      show z.1 ∈ (⊥ : Submodule R _)
      rw [Submodule.mem_bot, ← hy, LinearMap.zero_apply]
    | succ k =>
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hc
      obtain ⟨y', hy'⟩ := (hs k).1 z.1 hz ⟨y, hy⟩
      exact LinearMap.mem_range.mpr ⟨y', hy'⟩
  · intro c
    obtain ⟨z, rfl⟩ := GlobalTheory.CompanionTheory.HopfC.HH.mk_surjective G n c
    have hz : MainStatements.Hodge.dn G n z.1 = 0 := LinearMap.mem_ker.mp z.2
    cases n with
    | zero =>
      obtain ⟨x, y, hx, hxy⟩ := h0.2 z.1 hz
      refine ⟨GlobalTheory.CompanionTheory.HopfC.HH.mk F' 0 ⟨x, LinearMap.mem_ker.mpr hx⟩, ?_⟩
      rw [GlobalTheory.CompanionTheory.HopfC.pullH_mk, GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_mk]
      show _ ∈ (⊥ : Submodule R _)
      rw [Submodule.mem_bot]
      rw [LinearMap.zero_apply] at hxy
      exact hxy
    | succ k =>
      obtain ⟨x, y, hx, hxy⟩ := (hs k).2 z.1 hz
      refine ⟨GlobalTheory.CompanionTheory.HopfC.HH.mk F' (k + 1) ⟨x, LinearMap.mem_ker.mpr hx⟩, ?_⟩
      rw [GlobalTheory.CompanionTheory.HopfC.pullH_mk, GlobalTheory.CompanionTheory.HopfC.HH.mk_eq_mk]
      exact LinearMap.mem_range.mpr ⟨y, hxy.symm⟩
end GlobalTheory.CompanionTheory.HopfC
