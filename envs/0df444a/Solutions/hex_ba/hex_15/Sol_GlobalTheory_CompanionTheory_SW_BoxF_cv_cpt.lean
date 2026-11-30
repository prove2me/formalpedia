-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.cv_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:46.748658+00:00
-- url     : https://prove2.me/submissions/f82585d7-3827-435b-932d-c926182f7c02

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_LocalDensityCompare_topRing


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (N : ℕ) (hN : 0 < N) (v : HeightOneSpectrum (𝓞 F))
    (hL : IsCompact (latV b v : Set (Fin n → Fin M → Fv F v ⊗[F] E))) :
    IsCompact {Y : Fin n → Fin M → Fv F v ⊗[F] E |
      (fun a i => (N : Fv F v ⊗[F] E) * Y a i) ∈ latV b v} := by
  haveI : IsTopologicalRing (Fv F v ⊗[F] E) := topRing (Fv F v)
  have hN0 : (N : Fv F v) ≠ 0 := by
    have h0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [← map_natCast (algebraMap F (Fv F v)) N]
    exact (map_ne_zero (algebraMap F (Fv F v))).2 h0
  have hu : ((N : Fv F v)⁻¹ ⊗ₜ[F] (1 : E)) * (N : Fv F v ⊗[F] E) = 1 := by
    have h : (N : Fv F v ⊗[F] E) = (N : Fv F v) ⊗ₜ[F] (1 : E) := by
      rw [← map_natCast (algebraMap (Fv F v) (Fv F v ⊗[F] E)) N]; rfl
    rw [h, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hN0, mul_one]; rfl
  let u : Fv F v ⊗[F] E := (N : Fv F v)⁻¹ ⊗ₜ[F] (1 : E)
  let e : (Fin n → Fin M → Fv F v ⊗[F] E) ≃ₜ (Fin n → Fin M → Fv F v ⊗[F] E) :=
    { toFun := fun Y a i => (N : Fv F v ⊗[F] E) * Y a i
      invFun := fun Y a i => u * Y a i
      left_inv := fun Y => by
        funext a i
        show u * ((N : Fv F v ⊗[F] E) * Y a i) = Y a i
        rw [← mul_assoc, hu, one_mul]
      right_inv := fun Y => by
        funext a i
        show (N : Fv F v ⊗[F] E) * (u * Y a i) = Y a i
        rw [← mul_assoc, mul_comm _ u, hu, one_mul]
      continuous_toFun := continuous_pi fun a => continuous_pi fun i =>
        continuous_const.mul ((continuous_apply i).comp (continuous_apply a))
      continuous_invFun := continuous_pi fun a => continuous_pi fun i =>
        continuous_const.mul ((continuous_apply i).comp (continuous_apply a)) }
  exact e.isCompact_preimage.2 hL
end GlobalTheory.CompanionTheory.SW.BoxF
