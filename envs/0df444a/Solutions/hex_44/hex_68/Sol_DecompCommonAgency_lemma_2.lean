-- Prove2me | solution 1 for DecompCommonAgency.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:16.4025+00:00
-- url     : https://prove2.me/submissions/f7984f6f-52e2-4c3b-a47e-bdaed76e2dca

import Mathlib
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem sides {g : ℝ → ℝ} {d t : ℝ} : HasDerivAt g d t ↔
    HasRightDerivAt g d t ∧ HasLeftDerivAt g d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  have hr : HasRightDerivAt g d t ↔ Tendsto (fun h : ℝ => h⁻¹ • (g (t + h) - g t))
      (𝓝[>] 0) (𝓝 d) := by simp [HasRightDerivAt, div_eq_mul_inv, mul_comm]
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h.neg
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_lt_zero.mpr (show 0 < h from hh)
  have hpos : Tendsto (fun h : ℝ => -h) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun h : ℝ => h) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h.neg
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_pos.mpr (show h < 0 from hh)
  rw [hr, and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro h
    unfold HasLeftDerivAt
    convert! h.comp hneg using 1
    ext x
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg, inv_neg, div_eq_mul_inv]
    ring
  · intro h
    unfold HasLeftDerivAt at h
    convert! h.comp hpos using 1
    ext x
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg, inv_neg, div_eq_mul_inv, neg_neg]
    ring

private theorem contact {a b t : ℝ} {f V : ℝ → ℝ} {p q r s : ℝ}
    (ht : t ∈ Ioo a b) (he : V t = f t) (hle : ∀ x ∈ Icc a b, f x ≤ V x)
    (fp : HasRightDerivAt f p t) (fq : HasLeftDerivAt f q t)
    (vr : HasRightDerivAt V r t) (vs : HasLeftDerivAt V s t) : p ≤ r ∧ s ≤ q := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add h0
  have hq : Tendsto (fun h : ℝ => t - h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub h0
  have hm := Icc_mem_nhds ht.1 ht.2
  constructor
  · apply le_of_tendsto_of_tendsto fp vr
    filter_upwards [self_mem_nhdsWithin, hp.eventually hm] with h hh hx
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_sub (hle _ hx) le_rfl) (le_of_lt hh)
  · apply le_of_tendsto_of_tendsto vs fq
    filter_upwards [self_mem_nhdsWithin, hq.eventually hm] with h hh hx
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hle _ hx) _) (le_of_lt hh)

theorem solution {X : Type uX} (a b : ℝ) (f : X → ℝ → ℝ)
    (xstar : ℝ → X) (V : ℝ → ℝ)
    (hab : a ≤ b)
    (henv : IsAttainedEnvelope f xstar V a b)
    (hone : ∀ x t, t ∈ Ioo a b → ∃ dplus dminus,
      HasRightDerivAt (f x) dplus t ∧ HasLeftDerivAt (f x) dminus t ∧ dminus ≤ dplus)
    (hV : AbsolutelyContinuousOnInterval V a b) :
    (∀ t ∈ Ioo a b, DifferentiableAt ℝ V t →
      DifferentiableAt ℝ (f (xstar t)) t ∧ deriv V t = deriv (f (xstar t)) t) ∧
    (IntervalIntegrable (fun s => deriv (f (xstar s)) s) volume a b ∧
      ∀ t ∈ Icc a b, V t = V a + ∫ s in a..t, deriv (f (xstar s)) s) ∧
    (∀ t ∈ Ioo a b, ∀ dplus dminus,
      HasRightDerivAt (f (xstar t)) dplus t →
      HasLeftDerivAt (f (xstar t)) dminus t →
      dminus < dplus → ¬ DifferentiableAt ℝ V t) := by
  have cmp (t : ℝ) (ht : t ∈ Ioo a b) (hd : DifferentiableAt ℝ V t)
      (p q : ℝ) (hp : HasRightDerivAt (f (xstar t)) p t)
      (hq : HasLeftDerivAt (f (xstar t)) q t) : p ≤ deriv V t ∧ deriv V t ≤ q := by
    obtain ⟨h₁, h₂⟩ := sides.mp hd.hasDerivAt
    exact contact ht (henv t (Ioo_subset_Icc_self ht)).1
      (fun s hs => (henv s hs).2 _) hp hq h₁ h₂
  have iden (t : ℝ) (ht : t ∈ Ioo a b) (hd : DifferentiableAt ℝ V t) :
      DifferentiableAt ℝ (f (xstar t)) t ∧ deriv V t = deriv (f (xstar t)) t := by
    obtain ⟨p, q, hp, hq, hqp⟩ := hone (xstar t) t ht
    obtain ⟨h₁, h₂⟩ := cmp t ht hd p q hp hq
    have hf : HasDerivAt (f (xstar t)) (deriv V t) t := sides.mpr
      ⟨(le_antisymm h₁ (h₂.trans hqp)) ▸ hp, (le_antisymm (hqp.trans h₁) h₂) ▸ hq⟩
    exact ⟨hf.differentiableAt, hf.deriv.symm⟩
  have ae : ∀ᵐ s ∂volume, s ∈ Ioc a b → deriv V s = deriv (f (xstar s)) s := by
    filter_upwards [hV.ae_differentiableAt, Measure.ae_ne volume b] with s hs hn hmem
    have h : s ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 hn⟩
    exact (iden s h (hs (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self h))).2
  refine ⟨iden, ⟨?_, ?_⟩, ?_⟩
  · apply hV.intervalIntegrable_deriv.congr_ae
    rw [uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).2 ae
  · intro t ht
    have hVt : AbsolutelyContinuousOnInterval V a t := by
      apply hV.mono
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have he : (∫ s in a..t, deriv V s) = ∫ s in a..t, deriv (f (xstar s)) s := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le ht.1]
      exact ae.mono fun _ hs h => hs ⟨h.1, h.2.trans ht.2⟩
    rw [← he, hVt.integral_deriv_eq_sub]
    ring
  · intro t ht p q hp hq hlt hd
    obtain ⟨h₁, h₂⟩ := cmp t ht hd p q hp hq
    exact hlt.not_ge (h₁.trans h₂)
