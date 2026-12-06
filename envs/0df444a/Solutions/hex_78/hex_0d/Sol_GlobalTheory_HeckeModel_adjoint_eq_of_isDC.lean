-- Prove2me | solution 1 for GlobalTheory.HeckeModel.adjoint_eq_of_isDC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:37:18.438071+00:00
-- url     : https://prove2.me/submissions/9a5a3976-e8f0-44cc-81e0-48833ec41fe3

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_3c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMultMapRightTranslateFiniteAdelicNormalizerStatement
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_95.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfCharsStatement
import Definitions.hex_c9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomainStatement
import Definitions.hex_cb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomainStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModelStatement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_42.hex_99.Thm_GlobalTheory_SchurConst_exists_vec
import Theorems.hex_04.hex_06.Thm_GlobalTheory_SchurConst_left_cont_of_mem
import Theorems.hex_fe.hex_30.Thm_GlobalTheory_T_adelicUnitary_unimodular_exists_fundamentalDomain
import Theorems.hex_4e.hex_43.Thm_GlobalTheory_T_double_coset_sum_fundamental_domain
import Theorems.hex_d8.hex_a0.Thm_GlobalTheory_T_multiplicative_inner_product_model

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Bridge Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HeckeModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem solution {θ : InfFam D} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ} {μ : Measure (GA D V)}
    {𝓕 : Set (GA D V)} (hμ : μ.IsHaarMeasure) (hF : IsFundamentalDomain (GQ V) 𝓕 μ) {HM : HMod (MMap M)}
    {U : Submodule ℂ (MMap M)} (hM : HM.Is U (ipM M μ 𝓕)) (hU : U ≤ Mult θ M J χ) {K : Subgroup (GA D V)}
    (hinv : ∀ T ∈ U, ∀ v, ∀ k ∈ K, ∀ h, T v (h * k) = T v h) {x : GA D V} {A A' : Finset (GA D V)}
    (hA : IsDC K x A) (hA' : IsDC K x⁻¹ A') (hc : A.card = A'.card) {φ φ' : Module.End ℂ HM.H}
    (hφ : ∀ z, HM.e (φ z) = heckeOn M A (HM.e z)) (hφ' : ∀ z, HM.e (φ' z) = heckeOn M A' (HM.e z)) :
    LinearMap.adjoint φ = φ' := by
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig V.gram
  have : Countable (GQ V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma D.sp.cm.sig V.gram
  have := (GlobalTheory.T.adelicUnitary_unimodular_exists_fundamentalDomain D V μ hμ).1
  have hmem : ∀ z, HM.e z ∈ U := fun z => hM.2.1 ▸ LinearMap.mem_range_self _ z
  have hS := GlobalTheory.T.multiplicative_inner_product_model M μ 𝓕 HM U hM
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro y z
  rw [← inner_conj_symm, ← inner_conj_symm y]
  congr 1
  by_cases hsm : ∀ τ, M.sm τ ≠ ⊥
  · obtain ⟨v, hv⟩ := GlobalTheory.SchurConst.exists_vec M hsm
    apply mul_right_cancel₀ hv
    rw [← (hS z (φ' y) v v).2, ← (hS (φ z) y v v).2, hφ, hφ']
    have hz := GlobalTheory.SchurConst.left_cont_of_mem θ M J χ _ (hU (hmem z)) v
    have hy := GlobalTheory.SchurConst.left_cont_of_mem θ M J χ _ (hU (hmem y)) v
    refine (GlobalTheory.T.double_coset_sum_fundamental_domain μ (GQ V) K 𝓕 x A A' (HM.e z v) (HM.e y v) hF (fun a ha => ?_) (fun a ha => ?_) hc hz.1 hy.1 hz.2 hy.2
      (hinv _ (hmem z) v) (hinv _ (hmem y) v) (hS z z v v).1 (hS y y v v).1).symm
    · obtain ⟨k₁, k₂, h⟩ := hA.1 a ha
      exact ⟨k₁, k₁.2, k₂, k₂.2, h⟩
    · obtain ⟨k₁, k₂, h⟩ := hA'.1 a ha
      exact ⟨k₁, k₁.2, k₂, k₂.2, h⟩
  · push Not at hsm
    obtain ⟨τ, hτ⟩ := hsm
    have h0 : y = 0 := by
      apply hM.1
      rw [map_zero]
      ext v g
      have : v τ = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 hτ _ (v τ).2)
      rw [(HM.e y).map_coord_zero τ this]
      rfl
    simp [h0]
