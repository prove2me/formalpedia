-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermSd.sd_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:36.708028+00:00
-- url     : https://prove2.me/submissions/5f91034a-e0ae-4c33-a48e-94868d032310

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_55.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeightStatement
import Definitions.hex_9d.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquivStatement
import Definitions.hex_3c.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
import Theorems.hex_7a.hex_31.Thm_GlobalTheory_CompanionTheory_SW_HermSd_pair_eq
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_CompanionTheory_SW_HermSd_mp_hermVec
import Theorems.hex_dc.hex_c7.Thm_GlobalTheory_CompanionTheory_SW_HermSd_hermVec_add
import Theorems.hex_ae.hex_1f.Thm_GlobalTheory_CompanionTheory_SW_HermSd_hermVec_isHomeomorph
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_de.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_conj_facts
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_97.hex_ea.Thm_GlobalTheory_T_selfdual_measure_transport_equiv
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ)
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
variable [MeasurableSpace R] [BorelSpace R]
include hcm
namespace GlobalTheory.CompanionTheory.SW.HermSd
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ) (lam : Measure R)
    [lam.IsAddHaarMeasure] (ψR : R → ℂ) (c : ℝ≥0)
    (h : ∀ μ : Measure (Idx n d → R),
      SelfDual μ (fun x y => ψR (x ⬝ᵥ ((formB σ b n).map (algebraMap F R) *ᵥ y))) ↔
        μ = c • Measure.pi fun _ => lam)
    (ν : Measure (HermR R σ n)) :
    SdHerm F E σ R ψR n ν ↔ ν = c • coordHerm R σ b lam n := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, -, -, -⟩ := GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hcm R
  obtain ⟨hinv, δ, hδ, hσδ⟩ := HaarCoord.conj_facts hcm
  haveI : BorelSpace (HermR R σ n) := ⟨rfl⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hcm.2.2.1]; omega)
  let hh := (hermVec_isHomeomorph hcm R b n).homeomorph _
  let e : HermR R σ n ≃ₜ+ (Idx n d → R) :=
    { AddEquiv.mk' hh.toEquiv (hermVec_add R b n) with
      continuous_toFun := hh.continuous
      continuous_invFun := hh.symm.continuous }
  have hT := GlobalTheory.T.selfdual_measure_transport_equiv (HermR R σ n) (Idx n d → R) e ν
    (fun x y => ψR (x ⬝ᵥ ((formB σ b n).map (algebraMap F R) *ᵥ y)))
  have hp : (fun S T : HermR R σ n => ψR (pairHerm R σ n S T)) =
      fun S T => ψR (e S ⬝ᵥ ((formB σ b n).map (algebraMap F R) *ᵥ e T)) := by
    funext S T
    rw [pair_eq R hinv hcm.2.2.1 hδ hσδ b n S T]
    rfl
  have hmp := mp_hermVec hcm R b n lam
  unfold SdHerm
  rw [hp, hT, h, ← hmp.map_eq]
  have hinj := hh.toMeasurableEquiv.map_measurableEquiv_injective
  have hsm : c • Measure.map (hermVec R σ b n) (coordHerm R σ b lam n) =
      Measure.map hh.toMeasurableEquiv (c • coordHerm R σ b lam n) := by
    rw [Measure.map_smul]
    rfl
  rw [hsm]
  exact hinj.eq_iff
end GlobalTheory.CompanionTheory.SW.HermSd
