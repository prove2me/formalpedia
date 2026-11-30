-- Prove2me | solution 1 for GlobalTheory.HalfPeriodProduct.wp_half_period_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:39.922028+00:00
-- url     : https://prove2.me/submissions/85b16705-3afb-4435-9238-c8a90a06d61b

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
import Theorems.hex_3a.hex_93.Thm_GlobalTheory_HalfPeriodProduct_ind_neg
import Theorems.hex_df.hex_4c.Thm_GlobalTheory_HalfPeriodProduct_ind_congr
import Theorems.hex_f3.hex_33.Thm_GlobalTheory_HalfPeriodProduct_order_sub
import Theorems.hex_6f.hex_42.Thm_GlobalTheory_HalfPeriodProduct_ind_count
import Theorems.hex_47.hex_e0.Thm_GlobalTheory_HalfPeriodProduct_tendsto_sq_mul
import Theorems.hex_94.hex_79.Thm_Formalism_L2_Th1_F_IsogenyPAux_eventually_notMem
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_95.hex_3a.Thm_Formalism_L2_Th1_F_OnePole_eventually_notMem
import Theorems.hex_7a.hex_83.Thm_Formalism_L2_Th1_F_PDeriv_eventually_notMem
import Theorems.hex_8c.hex_4d.Thm_Formalism_L2_Th1_F_ThreeTermRelation_eventually_notMem
import Theorems.hex_a3.hex_4b.Thm_Formalism_L2_Th1_F_ellipticNoPole
import Theorems.hex_49.hex_f5.Thm_Formalism_L2_Th1_F_pInjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.HalfPeriodProduct
theorem _root_.solution (L L' : PeriodPair) (T : Finset ℂ) (w : ℂ) (hLL : L.lattice ≤ L'.lattice)
    (hT1 : ∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ L.lattice)
    (hT2 : ∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L.lattice → t = t')
    (hT3 : ∀ x ∈ L'.lattice, x ∈ L.lattice ∨ ∃ t ∈ T, x - t ∈ L.lattice)
    (hw2 : 2 * w ∈ L.lattice) (hw : w ∉ L'.lattice) (z : ℂ) (hz : z ∉ L'.lattice) :
    (L'.weierstrassP z - L'.weierstrassP w) * ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP t) =
      (L.weierstrassP z - L.weierstrassP w) * ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP (w + t)) := by
  classical
  have hwL : w ∉ L.lattice := fun h => hw (hLL h)
  have htL : ∀ t ∈ T, t ∉ L.lattice := fun t ht => (hT1 t ht).2
  have hwt : ∀ t ∈ T, w + t ∉ L.lattice := fun t ht h => hw (by
    simpa using L'.lattice.sub_mem (hLL h) (hT1 t ht).1)
  set A : ℂ → ℂ := fun z => (L'.weierstrassP z - L'.weierstrassP w) *
    ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP t) with hA
  set B : ℂ → ℂ := fun z => (L.weierstrassP z - L.weierstrassP w) *
    ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP (w + t)) with hB

  have mprod : ∀ (f : ℂ → ℂ → ℂ) z₀, (∀ t ∈ T, MeromorphicAt (f t) z₀) →
      MeromorphicAt (fun z => ∏ t ∈ T, f t z) z₀ := fun f z₀ h => by
    have := MeromorphicAt.prod (s := T) h
    rwa [Finset.prod_fn] at this
  have mA : ∀ z₀, MeromorphicAt A z₀ := fun z₀ =>
    (order_sub L' hw z₀).1.mul (mprod _ z₀ fun t ht => (order_sub L (htL t ht) z₀).1)
  have mB : ∀ z₀, MeromorphicAt B z₀ := fun z₀ =>
    (order_sub L hwL z₀).1.mul (mprod _ z₀ fun t ht => (order_sub L (hwt t ht) z₀).1)
  have oA : ∀ z₀, meromorphicOrderAt A z₀ = ((ind L' (z₀ + w) + ind L' (z₀ + -w) - 2 * ind L' (z₀ + 0)
      + ∑ t ∈ T, (ind L (z₀ + t) + ind L (z₀ + -t) - 2 * ind L (z₀ + 0)) : ℤ) : WithTop ℤ) := by
    intro z₀
    rw [show A = (fun z => L'.weierstrassP z - L'.weierstrassP w) *
      (fun z => ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP t)) from rfl]
    rw [meromorphicOrderAt_mul (order_sub L' hw z₀).1 (mprod _ z₀ fun t ht => (order_sub L (htL t ht) z₀).1),
      meromorphicOrderAt_fun_prod (fun t ht => (order_sub L (htL t ht) z₀).1), (order_sub L' hw z₀).2,
      Finset.sum_congr rfl (fun t ht => (order_sub L (htL t ht) z₀).2), ← WithTop.coe_sum, ← WithTop.coe_add]
  have oB : ∀ z₀, meromorphicOrderAt B z₀ = ((ind L (z₀ + w) + ind L (z₀ + -w) - 2 * ind L (z₀ + 0)
      + ∑ t ∈ T, (ind L (z₀ + (w + t)) + ind L (z₀ + -(w + t)) - 2 * ind L (z₀ + 0)) : ℤ) : WithTop ℤ) := by
    intro z₀
    rw [show B = (fun z => L.weierstrassP z - L.weierstrassP w) *
      (fun z => ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP (w + t))) from rfl]
    rw [meromorphicOrderAt_mul (order_sub L hwL z₀).1 (mprod _ z₀ fun t ht => (order_sub L (hwt t ht) z₀).1),
      meromorphicOrderAt_fun_prod (fun t ht => (order_sub L (hwt t ht) z₀).1), (order_sub L hwL z₀).2,
      Finset.sum_congr rfl (fun t ht => (order_sub L (hwt t ht) z₀).2), ← WithTop.coe_sum, ← WithTop.coe_add]
  have cnt := ind_count L L' T hLL hT1 hT2 hT3
  have oAB : ∀ z₀, meromorphicOrderAt A z₀ = meromorphicOrderAt B z₀ := by
    intro z₀
    rw [oA, oB]
    congr 1
    have h1 := cnt (z₀ + w)
    have h2 : ind L' (z₀ + -w) = ind L (z₀ + -w) + ∑ t ∈ T, ind L (z₀ + -w + t) := by
      rw [← ind_neg L' (z₀ + -w), cnt (-(z₀ + -w)), ind_neg]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← ind_neg L (z₀ + -w + t)]; congr 1; ring
    have h3 := cnt (z₀ + 0)
    have h3' : ind L' (z₀ + 0) = ind L (z₀ + 0) + ∑ t ∈ T, ind L (z₀ + t) := by
      rw [← ind_neg L' (z₀ + 0), cnt (-(z₀ + 0)), ind_neg]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← ind_neg L (z₀ + t)]; congr 1; ring
    have h4 : ∑ t ∈ T, ind L (z₀ + w + -t) = ∑ t ∈ T, ind L (z₀ + -(w + t)) :=
      Finset.sum_congr rfl fun t _ => ind_congr L (by
        have e : z₀ + w + -t - (z₀ + -(w + t)) = 2 * w := by ring
        rw [e]; exact hw2)
    have h5 : ∑ t ∈ T, ind L (z₀ + -w + t) = ∑ t ∈ T, ind L (z₀ + (w + t)) :=
      Finset.sum_congr rfl fun t _ => ind_congr L (by
        have e : z₀ + -w + t - (z₀ + (w + t)) = -(2 * w) := by ring
        rw [e]; exact L.lattice.neg_mem hw2)
    have h6 : ∑ t ∈ T, ind L (z₀ + 0 + -t) = ∑ t ∈ T, ind L (z₀ + -t) :=
      Finset.sum_congr rfl fun t _ => by rw [add_zero]
    rw [h4] at h1
    rw [h5] at h2
    rw [h6] at h3
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination h1 + h2 - h3 - h3'

  set F : ℂ → ℂ := fun z => A z / B z with hF
  have hper : IsPeriodic L F := by
    intro ω hω x
    simp only [hF, hA, hB]
    rw [L.weierstrassP_add_coe x ⟨ω, hω⟩, L'.weierstrassP_add_coe x ⟨ω, hLL hω⟩]
  have mF : ∀ z₀, MeromorphicAt F z₀ := fun z₀ => (mA z₀).div (mB z₀)
  have oF : ∀ z₀, 0 ≤ meromorphicOrderAt F z₀ := by
    intro z₀
    rw [show F = A / B from rfl, meromorphicOrderAt_div (mA z₀) (mB z₀), oAB, oB, sub_eq_add_neg,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel]
    simp
  obtain ⟨c, hc⟩ := ellipticNoPole L F mF hper oF

  have cP : ∀ (M : PeriodPair) x, x ∉ M.lattice → ContinuousAt M.weierstrassP x :=
    fun M x hx => (M.analyticOnNhd_weierstrassP x hx).continuousAt
  have cont : ∀ x, x ∉ L'.lattice → B x ≠ 0 → ContinuousAt F x := by
    intro x hx hBx
    have hxL : x ∉ L.lattice := fun h => hx (hLL h)
    have cA : ContinuousAt A x := ((cP L' x hx).sub continuousAt_const).mul
      (tendsto_finsetProd T fun t _ => (cP L x hxL).sub continuousAt_const)
    have cB : ContinuousAt B x := ((cP L x hxL).sub continuousAt_const).mul
      (tendsto_finsetProd T fun t _ => (cP L x hxL).sub continuousAt_const)
    exact cA.div cB hBx

  set m : ℕ := 2 * (T.card + 1)
  have eA : ∀ x, x ^ m * A x = (x ^ 2 * (L'.weierstrassP x - L'.weierstrassP w)) *
      ∏ t ∈ T, (x ^ 2 * (L.weierstrassP x - L.weierstrassP t)) := by
    intro x; simp only [hA, m, Finset.prod_mul_distrib, Finset.prod_const]; ring
  have eB : ∀ x, x ^ m * B x = (x ^ 2 * (L.weierstrassP x - L.weierstrassP w)) *
      ∏ t ∈ T, (x ^ 2 * (L.weierstrassP x - L.weierstrassP (w + t))) := by
    intro x; simp only [hB, m, Finset.prod_mul_distrib, Finset.prod_const]; ring
  have tA : Tendsto (fun x => x ^ m * A x) (𝓝[≠] 0) (𝓝 1) := by
    have := (tendsto_sq_mul L' (L'.weierstrassP w)).mul
      (tendsto_finsetProd T fun t _ => tendsto_sq_mul L (L.weierstrassP t))
    simp only [Finset.prod_const_one, mul_one] at this
    exact this.congr fun x => (eA x).symm
  have tB : Tendsto (fun x => x ^ m * B x) (𝓝[≠] 0) (𝓝 1) := by
    have := (tendsto_sq_mul L (L.weierstrassP w)).mul
      (tendsto_finsetProd T fun t _ => tendsto_sq_mul L (L.weierstrassP (w + t)))
    simp only [Finset.prod_const_one, mul_one] at this
    exact this.congr fun x => (eB x).symm
  have evB : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ^ m * B x ≠ 0 := tB.eventually_ne one_ne_zero
  have tF : Tendsto F (𝓝[≠] 0) (𝓝 1) := by
    have := tA.div tB one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ^ m ≠ 0 := pow_ne_zero _ hx
    show x ^ m * A x / (x ^ m * B x) = A x / B x
    rw [mul_div_mul_left _ _ hx']
  have tF' : Tendsto F (𝓝[≠] 0) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [evB, IsogenyPAux.eventually_notMem L' 1 0 one_ne_zero] with x hx1 hx2
    rw [one_mul] at hx2
    exact (hc x (cont x hx2 (right_ne_zero_of_mul hx1))).symm
  have hc1 : c = 1 := tendsto_nhds_unique tF' tF

  by_cases hBz : B z = 0
  ·
    have hzL : z ∉ L.lattice := fun h => hz (hLL h)
    have key : ∀ a, a ∉ L.lattice → a - w ∈ L'.lattice → L.weierstrassP z = L.weierstrassP a →
        L'.weierstrassP z = L'.weierstrassP w := by
      intro a ha haw he
      rcases (pInjective L z a hzL ha).1 he with h | h
      · have h' : z - w ∈ L'.lattice := by
          have := L'.lattice.add_mem (hLL h) haw
          rwa [show z - a + (a - w) = z - w by ring] at this
        have := L'.weierstrassP_add_coe w ⟨z - w, h'⟩
        simp only at this
        rwa [add_sub_cancel] at this
      · have h' : z + w ∈ L'.lattice := by
          have := L'.lattice.sub_mem (hLL h) haw
          rwa [show z + a - (a - w) = z + w by ring] at this
        have := L'.weierstrassP_add_coe (-w) ⟨z + w, h'⟩
        simp only at this
        rw [show -w + (z + w) = z by ring, L'.weierstrassP_neg] at this
        exact this
    have hAz : A z = 0 := by
      simp only [hB, mul_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero] at hBz
      simp only [hA]
      rcases hBz with h | ⟨t, ht, h⟩
      · rw [key w hwL (by simp) h, sub_self, zero_mul]
      · rw [key (w + t) (hwt t ht) (by simpa using (hT1 t ht).1) h, sub_self, zero_mul]
    exact hAz.trans hBz.symm
  · have := hc z (cont z hz hBz)
    rw [hc1] at this
    exact (div_eq_one_iff_eq hBz).1 this
end GlobalTheory.HalfPeriodProduct
