-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.map_inclR_prodFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:27:54.046142+00:00
-- url     : https://prove2.me/submissions/35855dfb-6a9b-4925-b695-11e9044d1f3d

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_b5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ScalarMultiplicationEulerProduct
import Theorems.hex_54.hex_5a.Thm_GlobalTheory_CompanionTheory_SW_PfK_map_inclR_mul
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv
import Theorems.hex_25.hex_49.Thm_GlobalTheory_T_addHaar_map_mulVec_eq_smul_at_all_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory.CompanionTheory.SW.PfK
namespace GlobalTheory.CompanionTheory.SW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ t : E, t ≠ 0 → ∃ (cinf : ℝ≥0) (c : HeightOneSpectrum (𝓞 F) → ℝ≥0), IsUnitProd cinf c ∧ (∀ μ : Measure (Ainf F ⊗[F] E), μ.IsAddHaarMeasure → μ.map (fun y => inclR (Ainf F) t * y) = cinf • μ) ∧ ∀ v : HeightOneSpectrum (𝓞 F), (∀ μ : Measure (Fv F v ⊗[F] E), μ.IsAddHaarMeasure → μ.map (fun y => inclR (Fv F v) t * y) = c v • μ) := by
  intro F E _ _ _ _ _ σ hCM t ht
  have hfin : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨cinf, c, hU, hinf, hv⟩ := T.addHaar_map_mulVec_eq_smul_at_all_places F (Fin (Module.finrank F E))
    (Algebra.leftMulMatrix (Module.finBasis F E) t) (by
      rw [← Algebra.norm_eq_matrix_det]
      exact Algebra.norm_ne_zero_iff.2 ht)
  refine ⟨cinf, c, hU, fun μ hμ => ?_, fun v μ hμ => ?_⟩
  · have : BorelSpace (Ainf F) := ⟨rfl⟩
    exact map_inclR_mul (Ainf F) (Module.finBasis F E) t cinf hinf μ hμ
  · have : SecondCountableTopology (Fv F v) := (LocFv.isLocR_Fv F v).2.2.1
    have : BorelSpace (Fv F v) := ⟨rfl⟩
    exact map_inclR_mul (Fv F v) (Module.finBasis F E) t (c v) (hv v) μ hμ
end GlobalTheory.CompanionTheory.SW
