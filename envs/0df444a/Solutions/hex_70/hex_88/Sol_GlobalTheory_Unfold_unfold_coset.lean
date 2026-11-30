-- Prove2me | solution 1 for GlobalTheory.Unfold.unfold_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:19:21.697644+00:00
-- url     : https://prove2.me/submissions/0624f31d-3171-4ae9-9192-006ed8f86a2d

import Mathlib
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
import Definitions.hex_93.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFundamentalDomainEqSumDoubleCosetUnfold
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_Unfold_tsum_indicator_coset_complex
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_Ker_isOpen_doubleCoset_of_isOpen
import Theorems.hex_7d.hex_61.Thm_GlobalTheory_Ker_tsum_indicator_coset
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Unfold
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]
namespace GlobalTheory.Unfold
theorem _root_.solution (ν : Measure G) [ν.IsMulLeftInvariant] (Γ K : Subgroup G)
    [Countable Γ] (𝓖 : Set G) (h𝓖 : IsFundamentalDomain Γ 𝓖 ν) (hK : IsOpen (K : Set G)) (a : G)
    (hfin : {γ : G | γ ∈ Γ ∧ a⁻¹ * γ * a ∈ K}.Finite) (f : G → ℂ)
    (hfl : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (hf : IntegrableOn f ((fun y => a⁻¹ * y) ⁻¹' (K : Set G)) ν) :
    IntegrableOn f {x : G | ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k} (ν.restrict 𝓖) ∧
    ({γ : G | γ ∈ Γ ∧ a⁻¹ * γ * a ∈ K}.ncard : ℂ) *
      ∫ x in {x : G | ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k}, f x ∂(ν.restrict 𝓖)
      = ∫ x in (fun y => a⁻¹ * y) ⁻¹' (K : Set G), f x ∂ν := by
  set A := (fun y => a⁻¹ * y) ⁻¹' (K : Set G) with hAdef
  set C := {x : G | ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k} with hCdef
  set n := {γ : G | γ ∈ Γ ∧ a⁻¹ * γ * a ∈ K}.ncard with hndef
  have hA : MeasurableSet A := (hK.preimage (continuous_const.mul continuous_id)).measurableSet
  have hC : MeasurableSet C := (GlobalTheory.Ker.isOpen_doubleCoset_of_isOpen Γ K hK a).measurableSet
  have hn : n ≠ 0 := ((Set.ncard_pos hfin).2 ⟨1, Γ.one_mem, by simpa using K.one_mem⟩).ne'
  have hcount : ∀ x, ∑' γ : Γ, A.indicator (1 : G → ENNReal) (γ • x) = (n : ENNReal) * C.indicator 1 x :=
    GlobalTheory.Ker.tsum_indicator_coset Γ K a hfin
  have hcountC : ∀ x, ∑' γ : Γ, A.indicator (1 : G → ℂ) (γ • x) = (n : ℂ) * C.indicator 1 x :=
    tsum_indicator_coset_complex Γ K a hfin
  have hφ : Integrable (A.indicator f) ν := hf.integrable_indicator hA
  have hpt : ∀ (γ : Γ) x, A.indicator f (γ • x) = A.indicator (1 : G → ℂ) (γ • x) * f x := by
    intro γ x
    have : f (γ • x) = f x := hfl γ γ.2 x
    by_cases hx : γ • x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul, this]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  have hptE : ∀ (γ : Γ) x,
      ‖A.indicator f (γ • x)‖ₑ = A.indicator (1 : G → ENNReal) (γ • x) * ‖f x‖ₑ := by
    intro γ x
    have : f (γ • x) = f x := hfl γ γ.2 x
    by_cases hx : γ • x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul, this]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, enorm_zero]
  have hmeasγ : ∀ γ : Γ, AEStronglyMeasurable (fun x => A.indicator f (γ • x)) (ν.restrict 𝓖) := by
    intro γ
    exact (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_smul γ ν).quasiMeasurePreserving).restrict
  have hlin : ∑' γ : Γ, ∫⁻ x in 𝓖, ‖A.indicator f (γ • x)‖ₑ ∂ν = ∫⁻ x, ‖A.indicator f x‖ₑ ∂ν :=
    (h𝓖.lintegral_eq_tsum'' (fun x => ‖A.indicator f x‖ₑ)).symm
  have hlin2 : ∑' γ : Γ, ∫⁻ x in 𝓖, ‖A.indicator f (γ • x)‖ₑ ∂ν
      = (n : ENNReal) * ∫⁻ x in C, ‖f x‖ₑ ∂(ν.restrict 𝓖) := by
    rw [← lintegral_tsum (fun γ => (hmeasγ γ).enorm)]
    simp_rw [hptE, ENNReal.tsum_mul_right, hcount]
    rw [← lintegral_indicator hC, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ C
    · simp [Set.indicator_of_mem hx, hndef]
    · simp [Set.indicator_of_notMem hx]
  have hCU : C = ⋃ γ : Γ, (fun x => (γ : G) * x) ⁻¹' A := by
    ext x
    simp only [hCdef, hAdef, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨γ, hγ, k, hk, rfl⟩
      refine ⟨⟨γ⁻¹, Γ.inv_mem hγ⟩, ?_⟩
      have : a⁻¹ * (γ⁻¹ * (γ * a * k)) = k := by group
      simpa [this] using hk
    · rintro ⟨γ, hγ⟩
      exact ⟨(γ : G)⁻¹, Γ.inv_mem γ.2, _, hγ, by group⟩
  have hintγ : ∀ γ : Γ, IntegrableOn f ((fun x => (γ : G) * x) ⁻¹' A) ν := by
    intro γ
    have := ((measurePreserving_mul_left ν (γ : G)).integrableOn_comp_preimage
      (measurableEmbedding_mulLeft (γ : G)) (f := f) (s := A)).2 hf
    have hfeq : f ∘ (fun x => (γ : G) * x) = f := funext fun x => hfl γ γ.2 x
    rwa [hfeq] at this
  have hmeasC : AEStronglyMeasurable f ((ν.restrict 𝓖).restrict C) := by
    have : AEStronglyMeasurable f (ν.restrict C) := by
      rw [hCU, aestronglyMeasurable_iUnion_iff]
      exact fun γ => (hintγ γ).aestronglyMeasurable
    exact this.mono_measure (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
  have hfinC : ∫⁻ x in C, ‖f x‖ₑ ∂(ν.restrict 𝓖) ≠ ⊤ := by
    intro htop
    have h1 := hlin2.symm.trans hlin
    rw [htop, ENNReal.mul_top (by exact_mod_cast hn)] at h1
    exact hφ.hasFiniteIntegral.ne h1.symm
  have hintC : IntegrableOn f C (ν.restrict 𝓖) := ⟨hmeasC, hfinC.lt_top⟩
  refine ⟨hintC, ?_⟩
  rw [← integral_indicator hA, h𝓖.integral_eq_tsum'' _ hφ,
    ← integral_tsum hmeasγ (by rw [hlin]; exact hφ.hasFiniteIntegral.ne)]
  simp_rw [hpt, tsum_mul_right, hcountC]
  rw [← integral_indicator hC, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ C
  · simp [Set.indicator_of_mem hx, hndef]
  · simp [Set.indicator_of_notMem hx]
end GlobalTheory.Unfold
