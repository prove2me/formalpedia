-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Scale.unitary_conjugate_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:24:49.751425+00:00
-- url     : https://prove2.me/submissions/fa913096-2924-46f8-9f77-6380b36803de

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_e5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeStableAlmostEverywhere
import Definitions.hex_fe.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureTransportStatement
import Definitions.hex_3a.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresSupportStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_ae.hex_41.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatrixEulerProductStatement
import Definitions.hex_75.hex_14.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RightMultiplicationEulerProductStatement
import Definitions.hex_1b.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightMulActionLawsStatement
import Definitions.hex_72.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueNonnegativeStatement
import Definitions.hex_7d.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosurePropertiesStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Theorems.hex_d6.hex_61.Thm_GlobalTheory_CompanionTheory_SW_Scale_tauH_hermOf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_44.hex_ff.Thm_GlobalTheory_CompanionTheory_SW_coord_measures_haar
import Theorems.hex_ab.hex_c2.Thm_GlobalTheory_T_gram_fiber_measures_rmul_equivariant
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Scale
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.Scale
theorem _root_.solution (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) (hinv : ∀ x, σ (σ x) = x) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R] (hR : IsLocR R) {n d : ℕ}
    (b : Module.Basis (Fin d) F E) (lam : Measure R) (hlam : lam.IsAddHaarMeasure)
    (m : HermR R σ n → Measure (Fin n → Fin M → R ⊗[F] E))
    (hm : IsGramFib R σ J n (coordW R b lam n M) (coordHerm R σ b lam n) m)
    (H T T' : Matrix (Fin n) (Fin n) E) (hH : H.det ≠ 0) (hT : ∀ a b, σ (T b a) = T a b)
    (hT' : ∀ a b, σ (T' b a) = T' a b) (hrel : cT (σ : E →+* E) H * T' * H = T)
    (a c : ℝ≥0) (hc : c ≠ 0)
    (ha : ∀ μ : Measure (Fin n → Fin M → R ⊗[F] E), μ.IsAddHaarMeasure →
      μ.map (fun X => rmul R X (H.map (inclR R))) = a • μ)
    (hc' : ∀ ν : Measure (HermR R σ n), ν.IsAddHaarMeasure → ∀ τ : HermR R σ n → HermR R σ n,
      (∀ S, (τ S : Matrix (Fin n) (Fin n) (R ⊗[F] E)) = cT (sigR R σ) (H.map (inclR R)) *
        (S : Matrix (Fin n) (Fin n) (R ⊗[F] E)) * H.map (inclR R)) → ν.map τ = c • ν) :
    (m (hermOf R σ T' hT')).map (fun X => rmul R X (H.map (inclR R))) =
      (a / c) • m (hermOf R σ T hT) := by
  have hR' := hR
  obtain ⟨r1, r2, r3, r4, -⟩ := hR'
  obtain ⟨-, hW, hHm⟩ := coord_measures_haar F E σ hcm R d b lam hlam
  have hμ := hW n M
  have hν := hHm n
  have hdet : IsUnit (H.map (inclR (F := F) R)).det := by
    have h1 : IsUnit ((inclR (F := F) R) H.det) := (IsUnit.mk0 _ hH).map (inclR (F := F) R)
    rw [RingHom.map_det] at h1
    exact h1
  let τ := tauH R σ hinv (H.map (inclR R))
  have key := GlobalTheory.T.gram_fiber_measures_rmul_equivariant F E σ hcm M J hJ R hR n _ _ m hμ hν hm (H.map (inclR R)) hdet τ
    (fun S => rfl) a c (ha _ hμ) (hc' _ hν τ (fun S => rfl)) (hermOf R σ T' hT')
  have hτ : τ (hermOf R σ T' hT') = hermOf R σ T hT := tauH_hermOf R σ hinv H T T' hT hT' hrel
  rw [hτ] at key
  rw [div_eq_inv_mul, mul_smul, key, inv_smul_smul₀ hc]
end GlobalTheory.CompanionTheory.SW.Scale
