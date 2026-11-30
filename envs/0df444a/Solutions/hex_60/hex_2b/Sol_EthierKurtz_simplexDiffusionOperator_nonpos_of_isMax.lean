-- Prove2me | solution 1 for EthierKurtz.simplexDiffusionOperator_nonpos_of_isMax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:10:15.628625+00:00
-- url     : https://prove2.me/submissions/90f81dbc-8c3e-4cb9-9c1a-1c96fdb245a2

import Definitions.hex_42.hex_bb.Def_EthierKurtz_WFState
import Definitions.hex_2d.hex_22.Def_EthierKurtz_simplexDiffusionOperator
import Theorems.hex_18.hex_c6.Thm_EthierKurtz_second_deriv_nonneg_of_isLocalMin

open Filter
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.PMPAux

/-- The simplex as a set. -/
def Ssimp (d : ℕ) : Set (Fin d → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

theorem second_order_nonpos {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x0 w : Fin d → ℝ) (hmax : ∀ y ∈ Ssimp d, f y ≤ f x0)
    (hw : ∀ᶠ t in 𝓝 (0:ℝ), x0 + t • w ∈ Ssimp d) :
    fderiv ℝ (fderiv ℝ f) x0 w w ≤ 0 := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf1 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  set g : ℝ → ℝ := fun t => -f (x0 + t • w) with hg
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x0 + t • w) w t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const w).const_add x0
  have hgd : ∀ t, HasDerivAt g (-(fderiv ℝ f (x0 + t • w) w)) t := by
    intro t
    have := ((hdf (x0 + t • w)).hasFDerivAt.comp_hasDerivAt t (hline t))
    exact this.neg
  have hderiv : deriv g = fun t => -(fderiv ℝ f (x0 + t • w) w) := by
    funext t; exact (hgd t).deriv
  have hgd2 : HasDerivAt (deriv g) (-(fderiv ℝ (fderiv ℝ f) x0 w w)) 0 := by
    rw [hderiv]
    have h1 := ((hdf1 (x0 + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hline 0))
    simp only [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x0 + t • w) w)
        (fderiv ℝ (fderiv ℝ f) x0 w w) 0 := by
      have := h1.clm_apply (hasDerivAt_const (0:ℝ) w)
      simpa using this
    exact h2.neg
  have hmin : IsLocalMin g 0 := by
    filter_upwards [hw] with t ht
    simp only [hg, zero_smul, add_zero, neg_le_neg_iff]
    exact hmax _ ht
  have := second_deriv_nonneg_of_isLocalMin (fun t => (hgd t).differentiableAt)
    hgd2.differentiableAt hmin
  rw [hgd2.deriv] at this
  linarith

theorem first_order_nonpos {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (x0 v : Fin d → ℝ) (hmax : ∀ y ∈ Ssimp d, f y ≤ f x0)
    (hv : ∀ᶠ t in 𝓝[>] (0:ℝ), x0 + t • v ∈ Ssimp d) :
    fderiv ℝ f x0 v ≤ 0 := by
  have hloc : IsLocalMaxOn f (Ssimp d) x0 := by
    unfold IsLocalMaxOn IsMaxFilter
    filter_upwards [self_mem_nhdsWithin] with y hy using hmax y hy
  have hy : v ∈ posTangentConeAt (Ssimp d) x0 :=
    mem_posTangentConeAt_of_frequently_mem hv.frequently
  exact hloc.hasFDerivWithinAt_nonpos (hf x0).hasFDerivAt.hasFDerivWithinAt hy

theorem eventually_mem_Ssimp {d : ℕ} (l : Filter ℝ) (hl : l ≤ 𝓝 0) (x w : Fin d → ℝ)
    (hcoord : ∀ j, 0 < x j ∨ ∀ᶠ t in l, 0 ≤ t * w j)
    (hsum : (∑ i, x i) < 1 ∨ ∀ᶠ t in l, t * (∑ i, w i) ≤ 0)
    (hx : x ∈ Ssimp d) :
    ∀ᶠ t in l, x + t • w ∈ Ssimp d := by
  have hc : ∀ j, ∀ᶠ t in l, 0 ≤ (x + t • w) j := by
    intro j
    rcases hcoord j with h | h
    · have hT : Tendsto (fun t : ℝ => x j + t * w j) l (𝓝 (x j + 0 * w j)) :=
        (tendsto_const_nhds.add ((tendsto_id.mono_left hl).mul tendsto_const_nhds))
      rw [zero_mul, add_zero] at hT
      filter_upwards [hT.eventually (lt_mem_nhds h)] with t ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · filter_upwards [h] with t ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hx.1 j]
  have hs : ∀ᶠ t in l, ∑ i, (x + t • w) i ≤ 1 := by
    have hexp : ∀ t : ℝ, ∑ i, (x + t • w) i = (∑ i, x i) + t * ∑ i, w i := by
      intro t; simp [Finset.sum_add_distrib, Finset.mul_sum]
    rcases hsum with h | h
    · have hT : Tendsto (fun t : ℝ => (∑ i, x i) + t * ∑ i, w i) l
          (𝓝 ((∑ i, x i) + 0 * ∑ i, w i)) :=
        (tendsto_const_nhds.add ((tendsto_id.mono_left hl).mul tendsto_const_nhds))
      rw [zero_mul, add_zero] at hT
      filter_upwards [hT.eventually (gt_mem_nhds h)] with t ht
      rw [hexp]; linarith
    · filter_upwards [h] with t ht
      rw [hexp]; linarith [hx.2]
  filter_upwards [eventually_all.2 hc, hs] with t h1 h2 using ⟨h1, h2⟩

theorem fderiv_fderiv_apply_eq {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x v w : Fin d → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdf1 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  rw [fderiv_clm_apply (hdf1 x) (differentiableAt_const w)]
  simp

theorem coeff_mul_nonpos {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < c → h ≤ 0) : c * h ≤ 0 := by
  rcases hc.lt_or_eq with h1 | h1
  · exact mul_nonpos_of_nonneg_of_nonpos hc (hh h1)
  · rw [← h1, zero_mul]

end EthierKurtz.PMPAux

open EthierKurtz EthierKurtz.PMPAux

theorem solution {d : ℕ} (b : WFState d → Fin d → ℝ)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0)
    (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : WFState d)
    (hmax : ∀ y : WFState d, f y.val ≤ f x.val) :
    simplexDiffusionOperator b f x ≤ 0 := by
  have hxS : x.val ∈ Ssimp d := x.2
  have hmax' : ∀ y ∈ Ssimp d, f y ≤ f x.val := fun y hy => hmax ⟨y, hy⟩
  set e : Fin d → (Fin d → ℝ) := fun i => Pi.single i 1 with he
  set D2 := fderiv ℝ (fderiv ℝ f) x.val with hD2
  set H : Fin d → Fin d → ℝ := fun i j => D2 (e i) (e j) with hH
  set xs : Fin d → ℝ := x.val with hxs
  set S : ℝ := ∑ i, xs i with hS
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  -- first-order term
  have hfirst : ∑ i, b x i * fderiv ℝ f xs (e i) ≤ 0 := by
    have hsumv : ∑ i, b x i * fderiv ℝ f xs (e i) = fderiv ℝ f xs (fun i => b x i) := by
      conv_rhs => rw [← Finset.univ_sum_single (fun i => b x i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (b x i) : Fin d → ℝ) = b x i • e i := by
        rw [he]; ext j; simp [Pi.single_apply]
      rw [this, map_smul, smul_eq_mul]
    rw [hsumv]
    refine first_order_nonpos f hdf xs _ hmax' ?_
    refine eventually_mem_Ssimp _ nhdsWithin_le_nhds xs _ (fun j => ?_) ?_ hxS
    · rcases (hxS.1 j).lt_or_eq with h | h
      · exact Or.inl h
      · right
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg (le_of_lt ht) (hfaces x j h.symm)
    · rcases hxS.2.lt_or_eq with h | h
      · exact Or.inl h
      · right
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (htop x h)
  -- second-order term
  have hsecond : ∑ i, ∑ j, xs i * ((if i = j then 1 else 0) - xs j) * H i j ≤ 0 := by
    have ha : ∑ i, ∑ j, xs i * ((if i = j then 1 else 0) - xs j) * H i j
        = ∑ i, xs i * H i i - ∑ i, ∑ j, xs i * xs j * H i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∀ j, xs i * ((if i = j then 1 else 0) - xs j) * H i j
          = (if i = j then xs i * H i j else 0) - xs i * xs j * H i j := by
        intro j; split_ifs <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hb : ∑ i, ∑ j, xs i * xs j * (H i i - H i j - H j i + H j j)
        = 2 * S * ∑ i, xs i * H i i - 2 * ∑ i, ∑ j, xs i * xs j * H i j := by
      have e1 : ∑ i, ∑ j, xs i * xs j * (H i i - H i j - H j i + H j j)
          = ∑ i, ∑ j, xs i * xs j * H i i - ∑ i, ∑ j, xs i * xs j * H i j
            - ∑ i, ∑ j, xs i * xs j * H j i + ∑ i, ∑ j, xs i * xs j * H j j := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have e2 : ∑ i, ∑ j, xs i * xs j * H j i = ∑ i, ∑ j, xs i * xs j * H i j := by
        rw [Finset.sum_comm]; simp only [mul_comm (xs _) (xs _)]
      have e3 : ∑ i, ∑ j, xs i * xs j * H j j = ∑ i, ∑ j, xs i * xs j * H i i := by
        rw [Finset.sum_comm]; simp only [mul_comm (xs _) (xs _)]
      have e4 : ∑ i, ∑ j, xs i * xs j * H i i = S * ∑ i, xs i * H i i := by
        rw [hS, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [e1, e2, e3, e4]; ring
    have hid : ∑ i, ∑ j, xs i * ((if i = j then 1 else 0) - xs j) * H i j
        = ∑ i, ((1 - S) * xs i) * H i i
          + (1/2) * ∑ i, ∑ j, (xs i * xs j) * (H i i - H i j - H j i + H j j) := by
      rw [ha, hb]
      have : ∑ i, ((1 - S) * xs i) * H i i = ∑ i, xs i * H i i - S * ∑ i, xs i * H i i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [this]; ring
    rw [hid]
    have t1 : ∑ i, ((1 - S) * xs i) * H i i ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => coeff_mul_nonpos
        (mul_nonneg (by linarith [hxS.2]) (hxS.1 i)) fun hpos => ?_
      have h1S : 0 < 1 - S := by
        by_contra hc; push Not at hc
        have : (1 - S) * xs i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hxS.1 i)
        linarith
      have hxi : 0 < xs i := by
        by_contra hc; push Not at hc
        have : (1 - S) * xs i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1S.le hc
        linarith
      refine second_order_nonpos f hf xs (e i) hmax' ?_
      refine eventually_mem_Ssimp _ le_rfl xs _ (fun j => ?_) (Or.inl (by linarith)) hxS
      by_cases hij : j = i
      · subst hij; exact Or.inl hxi
      · right; refine Filter.Eventually.of_forall fun t => ?_
        simp [he, Pi.single_apply, hij]
    have t2 : ∑ i, ∑ j, (xs i * xs j) * (H i i - H i j - H j i + H j j) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
        coeff_mul_nonpos (mul_nonneg (hxS.1 i) (hxS.1 j)) fun hpos => ?_
      have hxi : 0 < xs i := by
        rcases (hxS.1 i).lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
      have hxj : 0 < xs j := by
        rcases (hxS.1 j).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
      have hexp : D2 (e i - e j) (e i - e j) = H i i - H i j - H j i + H j j := by
        simp only [hH, map_sub, ContinuousLinearMap.sub_apply]; ring
      rw [← hexp]
      refine second_order_nonpos f hf xs (e i - e j) hmax' ?_
      refine eventually_mem_Ssimp _ le_rfl xs _ (fun k => ?_) (Or.inr ?_) hxS
      · by_cases hki : k = i
        · subst hki; exact Or.inl hxi
        · by_cases hkj : k = j
          · subst hkj; exact Or.inl hxj
          · right; refine Filter.Eventually.of_forall fun t => ?_
            simp [he, Pi.single_apply, hki, hkj]
      · refine Filter.Eventually.of_forall fun t => ?_
        have : ∑ k, (e i - e j) k = 0 := by
          simp [he, Finset.sum_sub_distrib]
        rw [this, mul_zero]
    have h12 : (0:ℝ) ≤ 1/2 := by norm_num
    nlinarith
  unfold simplexDiffusionOperator
  have hrw : ∀ i j, fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x.val (Pi.single i 1)
      = H i j := fun i j => fderiv_fderiv_apply_eq f hf _ _ _
  simp only [hrw]
  have h12 : (0:ℝ) ≤ 1/2 := by norm_num
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h12 hsecond]


