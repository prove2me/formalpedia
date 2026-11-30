-- Prove2me | solution 1 for GlobalTheory.lintegral_fundamentalDomain_eq_constantTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:08.339886+00:00
-- url     : https://prove2.me/submissions/b31df58f-9497-4249-8ea2-034151c8e838

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm
import Theorems.hex_7f.hex_87.Thm_GlobalTheory_CtAbs_tsum_setLIntegral_inv_mul
import Theorems.hex_8a.hex_73.Thm_GlobalTheory_ae_ae_subgroup_mul_of_ae
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_fundamentalDomain_count_ae_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory
open GlobalTheory.CtAbs
namespace GlobalTheory
theorem _root_.solution :
    ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (N Γ : Subgroup G) [Countable Γ] (ν : Measure N) [SFinite ν] [ν.IsMulLeftInvariant], MeasurePreserving (fun u : N => u⁻¹) ν ν →
    (∀ γ ∈ Γ, ∀ u ∈ N, γ * u * γ⁻¹ ∈ N) →
    (∀ γ ∈ Γ, ∀ f : G → ENNReal, Measurable f → ∫⁻ u, f (u.1 * γ) ∂ν = ∫⁻ u, f (γ * u.1) ∂ν) →
    ∀ 𝓕 : Set N, IsFundamentalDomain (Γ.subgroupOf N) 𝓕 ν → ν 𝓕 = 1 → ∀ 𝓓 : Set G, IsFundamentalDomain Γ 𝓓 μ →
    ∀ φ : G → ENNReal, Measurable φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
      ∫⁻ g in 𝓓, φ g ∂μ = ∫⁻ g in 𝓓, ∫⁻ u in 𝓕, φ (u.1 * g) ∂ν ∂μ := by
  intro G _ _ _ _ μ _ _ N Γ _ ν _ _ hinv hnorm hconj 𝓕 h𝓕 h1 𝓓 h𝓓 φ hφ hφinv
  classical
  obtain ⟨D, hDsub, hDm, hDae⟩ := h𝓓.nullMeasurableSet.exists_measurable_subset_ae_eq
  obtain ⟨F, -, hFm, hFae⟩ := h𝓕.nullMeasurableSet.exists_measurable_subset_ae_eq
  set β : G → ENNReal := D.indicator 1 with hβdef
  have hβ : Measurable β := measurable_one.indicator hDm
  have hFind : ∀ h : N → ENNReal, ∫⁻ u, F.indicator 1 u * h u ∂ν = ∫⁻ u in 𝓕, h u ∂ν := by
    intro h
    rw [Measure.restrict_congr_set hFae.symm, ← lintegral_indicator hFm]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ F <;> simp [hu]
  have hFi : Measurable (F.indicator (1 : N → ENNReal)) := measurable_one.indicator hFm

  have hcount : ∀ᵐ y ∂μ, ∑' γ : Γ, β ((γ : G) * y) = 1 :=
    fundamentalDomain_count_ae_eq_one μ Γ 𝓓 D inferInstance (fun a => measurable_const_mul a)
      inferInstance h𝓓 hDm hDsub (ae_eq_set.1 hDae).2
  have hS : ∀ᵐ g ∂μ, ∑' γ : Γ, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * ((γ : G) * g)) ∂ν = 1 := by
    filter_upwards [ae_ae_subgroup_mul_of_ae μ N ν hcount] with g hg
    rw [tsum_setLIntegral_inv_mul N Γ ν hinv hnorm hconj 𝓕 h𝓕 β hβ g]
    calc ∫⁻ u in 𝓕, ∑' γ : Γ, β ((γ : G) * u * g) ∂ν = ∫⁻ u in 𝓕, 1 ∂ν :=
          lintegral_congr_ae (ae_restrict_of_ae (hg.mono fun u hu => by simpa [mul_assoc] using hu))
      _ = 1 := by rw [setLIntegral_one, h1]
  haveI : MeasurableConstSMul Γ G := ⟨fun c => measurable_const_mul (c : G)⟩
  haveI : SMulInvariantMeasure Γ G μ := ⟨fun c s hs => by
    show μ (((c : G) * ·) ⁻¹' s) = μ s
    rw [← Measure.map_apply (measurable_const_mul _) hs, map_mul_left_eq_self]⟩
  set T : G → ENNReal := fun g => ∫⁻ u, F.indicator 1 u * β ((u : G)⁻¹ * g) ∂ν with hTdef
  have hTm : Measurable T := by
    have : Measurable (fun p : G × N => F.indicator (1 : N → ENNReal) p.2 * β ((p.2 : G)⁻¹ * p.1)) :=
      (hFi.comp measurable_snd).mul
        (hβ.comp ((measurable_subtype_coe.comp measurable_snd).inv.mul measurable_fst))
    exact this.lintegral_prod_right'
  have hJ1 : Measurable (Function.uncurry fun (g : G) (u : N) =>
      β g * (F.indicator 1 u * φ ((u : G) * g))) :=
    (hβ.comp measurable_fst).mul ((hFi.comp measurable_snd).mul
      (hφ.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)))
  have hJ2 : Measurable (Function.uncurry fun (u : N) (g : G) =>
      β ((u : G)⁻¹ * g) * (F.indicator 1 u * φ g)) :=
    (hβ.comp ((measurable_subtype_coe.comp measurable_fst).inv.mul measurable_snd)).mul
      ((hFi.comp measurable_fst).mul (hφ.comp measurable_snd))
  symm
  calc ∫⁻ g in 𝓓, ∫⁻ u in 𝓕, φ ((u : G) * g) ∂ν ∂μ
      = ∫⁻ g, ∫⁻ u, β g * (F.indicator 1 u * φ ((u : G) * g)) ∂ν ∂μ := by
        rw [Measure.restrict_congr_set hDae.symm, ← lintegral_indicator hDm]
        refine lintegral_congr fun g => ?_
        have hm : Measurable (fun u : N => F.indicator (1 : N → ENNReal) u * φ ((u : G) * g)) :=
          hFi.mul (hφ.comp (measurable_subtype_coe.mul_const g))
        rw [lintegral_const_mul _ hm, hFind]
        by_cases hg : g ∈ D <;> simp [β, hg]
    _ = ∫⁻ u, ∫⁻ g, β g * (F.indicator 1 u * φ ((u : G) * g)) ∂μ ∂ν :=
        lintegral_lintegral_swap hJ1.aemeasurable
    _ = ∫⁻ u, ∫⁻ g, β ((u : G)⁻¹ * g) * (F.indicator 1 u * φ g) ∂μ ∂ν := by
        refine lintegral_congr fun u => ?_
        rw [← lintegral_mul_left_eq_self (fun g => β ((u : G)⁻¹ * g) * (F.indicator 1 u * φ g)) (u : G)]
        simp only [inv_mul_cancel_left]
    _ = ∫⁻ g, ∫⁻ u, β ((u : G)⁻¹ * g) * (F.indicator 1 u * φ g) ∂ν ∂μ :=
        lintegral_lintegral_swap hJ2.aemeasurable
    _ = ∫⁻ g, φ g * T g ∂μ := by
        refine lintegral_congr fun g => ?_
        have hm : Measurable (fun u : N => F.indicator (1 : N → ENNReal) u * β ((u : G)⁻¹ * g)) :=
          hFi.mul (hβ.comp (measurable_subtype_coe.inv.mul_const g))
        rw [hTdef]
        dsimp only
        rw [← lintegral_const_mul _ hm]
        refine lintegral_congr fun u => ?_
        ring
    _ = ∑' γ : Γ, ∫⁻ g in 𝓓, φ (γ • g) * T (γ • g) ∂μ := h𝓓.lintegral_eq_tsum'' _
    _ = ∑' γ : Γ, ∫⁻ g in 𝓓, φ g * T ((γ : G) * g) ∂μ := by
        refine tsum_congr fun γ => lintegral_congr fun g => ?_
        rw [Subgroup.smul_def, smul_eq_mul, hφinv γ γ.2]
    _ = ∫⁻ g in 𝓓, ∑' γ : Γ, φ g * T ((γ : G) * g) ∂μ := by
        rw [lintegral_tsum]
        intro γ
        exact (hφ.mul (hTm.comp (measurable_const_mul _))).aemeasurable
    _ = ∫⁻ g in 𝓓, φ g * ∑' γ : Γ, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * ((γ : G) * g)) ∂ν ∂μ := by
        refine lintegral_congr fun g => ?_
        rw [ENNReal.tsum_mul_left]
        simp only [hTdef, hFind]
    _ = ∫⁻ g in 𝓓, φ g ∂μ := by
        refine lintegral_congr_ae (ae_restrict_of_ae (hS.mono fun g hg => ?_))
        dsimp only
        rw [hg, mul_one]
end GlobalTheory
