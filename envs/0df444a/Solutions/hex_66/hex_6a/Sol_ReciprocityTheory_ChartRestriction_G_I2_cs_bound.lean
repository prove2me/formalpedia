-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cs_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:08.996781+00:00
-- url     : https://prove2.me/submissions/56d807e3-0d1d-4e16-990b-d0310f908547

import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_79.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitVM
import Definitions.hex_bc.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitVA
import Definitions.hex_5c.hex_bc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitVB
import Theorems.hex_8e.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_I2_trace_sum_emb
import Theorems.hex_59.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_I2_pN_nonneg
import Theorems.hex_55.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_I2_nS_conj
import Theorems.hex_92.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_I2_nS_le
import Theorems.hex_d5.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_I2_emb_dual_zero
import Theorems.hex_2a.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_I2_act_eq_actT
import Theorems.hex_b5.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_I2_actT_sum
import Theorems.hex_bf.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_I2_norm_actT_sq
import Theorems.hex_7a.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_I2_real_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex Module
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable {dim : (E →+* ℂ) → ℕ}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsCMField E] (I : Submodule ℤ (Vsp dim))
    (hst : ∀ (α : 𝓞 E) x, x ∈ I → act α x ∈ I) {ξ : Vsp dim} (hξ : ξ ∈ I) (x u : Vsp dim)
    (hu : IsU I x u) (y : E)
    (hy : ∀ β : 𝓞 E, ((Algebra.trace ℚ E ((β : E) * y) : ℚ) : ℝ) = (Hf x (act β ξ)).im) :
    2 * ∑ σ : E →+* ℂ, ‖σ y‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖u‖ ^ 2 := by
  classical
  set t : (E →+* ℂ) → ℂ := fun σ =>
    if nS ξ σ = 0 then 0 else (starRingEnd ℂ) (σ y) / (nS ξ σ : ℂ) with htdef
  have ht : ConjSymm t := by
    intro σ
    simp only [htdef, nS_conj, ComplexEmbedding.conjugate_coe_eq]
    split_ifs
    · simp
    · rw [map_div₀, Complex.conj_ofReal]
  obtain ⟨c, hc⟩ := real_span t ht
  set β : Free.ChooseBasisIndex ℤ (𝓞 E) → 𝓞 E := fun k => RingOfIntegers.basis E k
  have hβ : ∀ k, canonicalEmbedding E (integralBasis E k) = canonicalEmbedding E ((β k : 𝓞 E) : E) :=
    fun k => by rw [integralBasis_apply]
  set b := actT t ξ with hbdef
  have hb : b = ∑ k, c k • act (β k) ξ := by
    rw [hbdef, hc, actT_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hβ, ← act_eq_actT]
  have hactI : ∀ k, act (β k) ξ ∈ IR I := fun k => Submodule.subset_span (hst _ _ hξ)
  set S : ℝ := ∑ σ, if nS ξ σ = 0 then 0 else ‖σ y‖ ^ 2 / nS ξ σ with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun σ _ => by
    split_ifs with h
    · exact le_refl _
    · exact div_nonneg (by positivity) (by
        have := pN_nonneg ξ σ; have := pN_nonneg ξ (ComplexEmbedding.conjugate σ); rw [nS]; linarith)
  have hub : inner ℝ u b = S := by
    have e1 : inner ℝ u b = ∑ k, c k * ((Algebra.trace ℚ E ((β k : E) * y) : ℚ) : ℝ) := by
      rw [hb, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, hu.2 _ (hactI k), hy]
    rw [e1]
    apply Complex.ofReal_injective
    push_cast
    simp only [trace_sum_emb, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm, hSdef]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    have htσ : t σ = ∑ k, (c k : ℂ) * σ ((β k : 𝓞 E) : E) := by
      have := congrFun hc σ
      rw [Finset.sum_apply] at this
      rw [this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, hβ, canonicalEmbedding.apply_at, Complex.real_smul]
    have e2 : ∑ k, (c k : ℂ) * (σ ((β k : 𝓞 E) : E) * σ y) = t σ * σ y := by
      rw [htσ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e2, htdef]
    simp only
    split_ifs with h
    · simp
    · rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.ofReal_div]
      push_cast
      ring
  have hbb : ‖b‖ ^ 2 = S / 2 := by
    rw [hbdef, norm_actT_sq]
    have hF : ∀ σ, ‖t σ‖ ^ 2 = if nS ξ σ = 0 then 0 else ‖σ y‖ ^ 2 / nS ξ σ ^ 2 := by
      intro σ
      simp only [htdef]
      split_ifs with h
      · simp
      · rw [norm_div, Complex.norm_conj, div_pow]
        congr 1
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsym : ∑ σ, ‖t σ‖ ^ 2 * pN ξ σ = ∑ σ, ‖t σ‖ ^ 2 * pN ξ (ComplexEmbedding.conjugate σ) := by
      refine Fintype.sum_equiv (ComplexEmbedding.involutive_conjugate (K := E)).toPerm _ _ (fun σ => ?_)
      simp only [Function.Involutive.coe_toPerm, ComplexEmbedding.involutive_conjugate (K := E) σ]
      rw [hF, hF, nS_conj, ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
    have h2 : 2 * ∑ σ, ‖t σ‖ ^ 2 * pN ξ σ = S := by
      rw [two_mul]
      nth_rewrite 2 [hsym]
      rw [← Finset.sum_add_distrib, hSdef]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_add, hF]
      split_ifs with h
      · simp
      · rw [show pN ξ σ + pN ξ (ComplexEmbedding.conjugate σ) = nS ξ σ from rfl]
        field_simp
    linarith
  have hS2 : 2 * S ≤ ‖u‖ ^ 2 := by
    have hcs : S ≤ ‖u‖ * ‖b‖ := hub ▸ real_inner_le_norm u b
    rcases hS0.lt_or_eq with hpos | hzero
    · have h3 : S ^ 2 ≤ ‖u‖ ^ 2 * ‖b‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hS0 hcs 2
      rw [hbb] at h3
      nlinarith
    · rw [← hzero]
      have := sq_nonneg ‖u‖
      linarith
  by_cases hξ0 : ‖ξ‖ = 0
  · have hz : ∀ σ : E →+* ℂ, σ y = 0 := by
      intro σ
      apply emb_dual_zero x ξ y hy σ
      have h1 := nS_le ξ σ
      rw [hξ0] at h1
      have h2 : 0 ≤ nS ξ σ := by
        have := pN_nonneg ξ σ; have := pN_nonneg ξ (ComplexEmbedding.conjugate σ); unfold nS; linarith
      have h3 : nS ξ σ ≤ 0 := by simpa using h1
      exact le_antisymm h3 h2
    simp [hz]
    positivity
  · have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
    have hlow : ∑ σ : E →+* ℂ, ‖σ y‖ ^ 2 / ‖ξ‖ ^ 2 ≤ S := by
      rw [hSdef]
      refine Finset.sum_le_sum fun σ _ => ?_
      split_ifs with h
      · rw [emb_dual_zero x ξ y hy σ h]
        simp
      · have hn : 0 < nS ξ σ := lt_of_le_of_ne (by
          have := pN_nonneg ξ σ; have := pN_nonneg ξ (ComplexEmbedding.conjugate σ); rw [nS]; linarith)
          (Ne.symm h)
        exact div_le_div_of_nonneg_left (by positivity) hn (nS_le ξ σ)
    rw [← Finset.sum_div] at hlow
    have := (div_le_iff₀ hpos).1 hlow
    nlinarith
end ReciprocityTheory.ChartRestriction.G.I2
