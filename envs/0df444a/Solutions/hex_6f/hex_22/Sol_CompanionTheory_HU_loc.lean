-- Prove2me | solution 1 for CompanionTheory.HU.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:47.726863+00:00
-- url     : https://prove2.me/submissions/5b43f977-facb-45f0-b8f9-be93e287ec52

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_f6.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueNonnegative
import Definitions.hex_fa.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasures
import Definitions.hex_a3.hex_0b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsIsCharAF
import Definitions.hex_54.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualAdelicMeasures
import Definitions.hex_68.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureRankOne
import Definitions.hex_bf.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosureProperties
import Definitions.hex_d8.hex_50.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsGramFiberMeasures
import Definitions.hex_d9.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresScaling
import Definitions.hex_7d.hex_7e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuity
import Definitions.hex_48.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContinuousHermScal
import Definitions.hex_50.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainExistsUnitary
import Definitions.hex_1a.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarMeasureNonunitsNull
import Definitions.hex_20.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousDiag
import Definitions.hex_ce.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsFibreFamilyLength
import Definitions.hex_eb.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsUnitOfTmulOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_17.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FinprodEqIndicator
import Definitions.hex_ff.hex_c9.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_UnitsAinf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ee.hex_cd.Thm_GlobalTheory_CompanionTheory_SW_QTie_fib_eq_gramFib
import Theorems.hex_af.hex_be.Thm_GlobalTheory_CompanionTheory_SW_Rescale_isGramFib_rescale
import Theorems.hex_44.hex_ff.Thm_GlobalTheory_CompanionTheory_SW_coord_measures_haar
import Theorems.hex_1f.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_hermScal_main
import Theorems.hex_db.hex_8e.Thm_GlobalTheory_CompanionTheory_SW_isFibreFamily_length
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.HU
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct NNReal ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace CompanionTheory.HU
theorem _root_.solution (hcm : IsCMExt F E σ) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J)
    (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R] (hR : IsLocR R)
    (hnull : ∀ (μ : Measure (Fin 1 → Fin M → R ⊗[F] E)) (ν : Measure R), μ.IsAddHaarMeasure → ν.IsAddHaarMeasure →
      ν {c | ¬ IsUnit c} = 0 ∧ μ {X | ¬ IsUnit (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.qR R σ J (X 0))} = 0)
    {d : ℕ} (b : Module.Basis (Fin d) F E) (lam : Measure R) (hlam : lam.IsAddHaarMeasure)
    (m : HermR R σ 1 → Measure (Fin 1 → Fin M → R ⊗[F] E))
    (hm : IsGramFib R σ J 1 (coordW R b lam 1 M) (coordHerm R σ b lam 1) m) (a c : ℝ≥0) (ha : a ≠ 0) (hc : c ≠ 0) :
    (∃ fib, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily (a • coordW R b lam 1 M)
      (fun X => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.qR R σ J (X 0)) id Set.univ (c • lam) {x | IsUnit x} fib) ∧
    ∀ fib, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily (a • coordW R b lam 1 M)
      (fun X => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.qR R σ J (X 0)) id Set.univ (c • lam) {x | IsUnit x} fib →
      ∀ x : R, IsUnit x → fib x = (a / c) • m (hermScal R σ x) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := id hR
  obtain ⟨-, hW, hH⟩ := coord_measures_haar F E σ hcm R d b lam hlam
  have hW1 := hW 1 M
  have hμ : (a • coordW R b lam 1 M).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ ha
  have hν : (c • lam).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ hc
  have hmap : (c • lam).map (hermScal R σ) = c • coordHerm R σ b lam 1 := by
    rw [Measure.map_smul, (hermScal_main F E σ hcm R d b).2.2 lam hlam]
  have G := Rescale.isGramFib_rescale F E σ hcm M J hJ R hR 1 _ _ m hW1 (hH 1) hm a c ha hc
  rw [← hmap] at G
  obtain ⟨n1, n2⟩ := hnull _ _ hμ hν
  exact ⟨⟨_, isFibreFamily_length F E σ hcm M J hJ R hR _ _ hμ hν n1 n2 _ G⟩,
    fun fib hf x hx => QTie.fib_eq_gramFib F E σ hcm M J hJ R hR _ _ hμ hν n1 n2 fib hf _ G x hx⟩
end CompanionTheory.HU
