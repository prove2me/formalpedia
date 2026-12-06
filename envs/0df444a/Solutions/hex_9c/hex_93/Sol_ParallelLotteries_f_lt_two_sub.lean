-- Prove2me | solution 1 for ParallelLotteries.f_lt_two_sub
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T21:05:55.545278+00:00
-- url     : https://prove2.me/submissions/10bab366-a31a-4fb9-a70c-d11416a95e36

import Mathlib
import Definitions.hex_09.hex_09.Def_ParallelLotteries_hf

open ParallelLotteries Filter Topology

lemma parlot_hfun_eq_geom (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    hfun k p = k / ∑ i ∈ Finset.range k, (1 - p) ^ i := by
  have hS : 0 < ∑ i ∈ Finset.range k, (1 - p) ^ i :=
    geom_sum_pos (by linarith [hp.2]) (by omega)
  have hmul : (∑ i ∈ Finset.range k, (1 - p) ^ i) * ((1 - p) - 1) = (1 - p) ^ k - 1 :=
    geom_sum_mul _ _
  unfold hfun
  split_ifs with h0
  · subst h0
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    simp [hk0]
  · have hden : 1 - (1 - p) ^ k = p * ∑ i ∈ Finset.range k, (1 - p) ^ i := by
      linear_combination hmul
    rw [hden]
    field_simp

lemma parlot_cont (k : ℕ) (hk : 1 ≤ k) : ContinuousOn (hfun k) (Set.Icc 0 1) := by
  have hc : ContinuousOn (fun p : ℝ => (k : ℝ) / ∑ i ∈ Finset.range k, (1 - p) ^ i)
      (Set.Icc 0 1) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro p hp
    exact (geom_sum_pos (by linarith [hp.2]) (by omega)).ne'
  exact hc.congr (fun p hp => parlot_hfun_eq_geom k hk p hp)

lemma parlot_key (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (1 - t) * ((n + 1 : ℝ)) * (1 - t ^ (n + 2))
      - 2 * t * ((1 - t ^ (n + 2)) - (1 - t) * ((n : ℝ) + 2) * t ^ (n + 1)) := by
  set G := ∑ i ∈ Finset.range (n + 1), t ^ (i + 1) with hGdef
  have hG : G * (1 - t) = t - t ^ (n + 2) := by
    have h := geom_sum_mul t (n + 1)
    have : G = t * ∑ i ∈ Finset.range (n + 1), t ^ i := by
      rw [hGdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; linear_combination -t * h
  have hlt : 2 * G < (n + 1 : ℝ) * (1 + t ^ (n + 2)) := by
    have hrefl : ∑ j ∈ Finset.range (n + 1), t ^ (n + 1 - 1 - j + 1) = G :=
      Finset.sum_range_reflect (fun j => t ^ (j + 1)) (n + 1)
    have h2G : 2 * G = ∑ j ∈ Finset.range (n + 1), (t ^ (j + 1) + t ^ (n - j + 1)) := by
      rw [Finset.sum_add_distrib, two_mul]
      congr 1
      rw [← hrefl]; simp
    rw [h2G]
    have hc : (n + 1 : ℝ) * (1 + t ^ (n + 2)) =
        ∑ j ∈ Finset.range (n + 1), (1 + t ^ (n + 2)) := by
      simp; ring
    rw [hc]
    apply Finset.sum_lt_sum_of_nonempty (by simp)
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hprod : t ^ (j + 1) * t ^ (n - j + 1) = t ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have ha : t ^ (j + 1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
    have hb : t ^ (n - j + 1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have hB : (1 - t) * ((n + 1 : ℝ)) * (1 - t ^ (n + 2))
      - 2 * t * ((1 - t ^ (n + 2)) - (1 - t) * ((n : ℝ) + 2) * t ^ (n + 1)) =
      (1 - t) * ((n + 1 : ℝ) * (1 + t ^ (n + 2)) - 2 * G) := by
    linear_combination 2 * hG
  rw [hB]
  exact mul_pos (by linarith) (by linarith)

lemma parlot_strict (n : ℕ) : StrictConvexOn ℝ (Set.Icc 0 1) (hfun (n + 2)) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1) (parlot_cont (n + 2) (by omega))
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx0, hx1⟩ := hx
  set F : ℝ → ℝ := fun p => p * ((n + 2 : ℕ) : ℝ) / (1 - (1 - p) ^ (n + 2)) with hF
  set F' : ℝ → ℝ := fun p => ((n : ℝ) + 2) * ((1 - (1 - p) ^ (n + 2)) -
      p * ((n : ℝ) + 2) * (1 - p) ^ (n + 1)) / (1 - (1 - p) ^ (n + 2)) ^ 2 with hF'
  have hD : ∀ p : ℝ, 0 < p → p < 1 → 0 < 1 - (1 - p) ^ (n + 2) := by
    intro p h0 h1
    have : (1 - p) ^ (n + 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have hEq : hfun (n + 2) =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_ne.mem_nhds hx0.ne'] with p hp
    simp only [hfun, if_neg hp, hF]
  have hderiv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' p) p := by
    intro p hp
    have hDp := hD p hp.1 hp.2
    have h1 : HasDerivAt (fun p : ℝ => 1 - (1 - p) ^ (n + 2))
        (((n : ℝ) + 2) * (1 - p) ^ (n + 1)) p := by
      have := (((hasDerivAt_id' p).const_sub 1).fun_pow (n + 2)).const_sub 1
      refine this.congr_deriv ?_
      rw [show n + 2 - 1 = n + 1 by omega]
      push_cast
      ring
    have := ((hasDerivAt_id' p).mul_const (((n + 2 : ℕ) : ℝ))).div h1 hDp.ne'
    refine this.congr_deriv ?_
    simp only [hF']
    push_cast
    ring
  have hEq' : deriv (hfun (n + 2)) =ᶠ[𝓝 x] F' := by
    filter_upwards [hEq.eventuallyEq_nhds, Ioo_mem_nhds hx0 hx1] with p hp hp'
    rw [hp.deriv_eq]; exact (hderiv p hp').deriv
  have h2 : deriv^[2] (hfun (n + 2)) x = deriv F' x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact hEq'.deriv_eq
  have hDx := hD x hx0 hx1
  have hV : HasDerivAt F' (((n : ℝ) + 2) ^ 2 * (1 - x) ^ n *
      ((1 - (1 - x)) * ((n + 1 : ℝ)) * (1 - (1 - x) ^ (n + 2))
        - 2 * (1 - x) * ((1 - (1 - x) ^ (n + 2)) - (1 - (1 - x)) * ((n : ℝ) + 2) * (1 - x) ^ (n + 1)))
      / (1 - (1 - x) ^ (n + 2)) ^ 3) x := by
    have hd1 : HasDerivAt (fun p : ℝ => 1 - (1 - p) ^ (n + 2))
        (((n : ℝ) + 2) * (1 - x) ^ (n + 1)) x := by
      have := (((hasDerivAt_id' x).const_sub 1).fun_pow (n + 2)).const_sub 1
      refine this.congr_deriv ?_
      rw [show n + 2 - 1 = n + 1 by omega]
      push_cast
      ring
    have hd2 : HasDerivAt (fun p : ℝ => (1 - p) ^ (n + 1))
        (-((n : ℝ) + 1) * (1 - x) ^ n) x := by
      have := ((hasDerivAt_id' x).const_sub 1).fun_pow (n + 1)
      refine this.congr_deriv ?_
      rw [show n + 1 - 1 = n by omega]
      push_cast
      ring
    have hnum := (hd1.sub ((((hasDerivAt_id' x).mul_const ((n : ℝ) + 2)).mul hd2))).const_mul
      ((n : ℝ) + 2)
    have := hnum.div (hd1.pow 2) (pow_pos hDx 2).ne'
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  rw [h2, hV.deriv]
  have hk := parlot_key n (1 - x) (by linarith) (by linarith)
  have ht : 0 < (1 - x) ^ n := pow_pos (by linarith) n
  exact div_pos (mul_pos (mul_pos (by positivity) ht) hk) (pow_pos hDx 3)

lemma parlot_f_eq_b (k : ℕ) (a b : ℝ) (hab : a < b) :
    fval k a b = hfun k b - (b - 1 / (k : ℝ)) * ((hfun k a - hfun k b) / (a - b)) := by
  have h1 : b - a ≠ 0 := by linarith
  have h2 : a - b ≠ 0 := by linarith
  unfold fval
  field_simp
  ring

lemma parlot_f_eq_a (k : ℕ) (a b : ℝ) (hab : a < b) :
    fval k a b = hfun k a + (1 / (k : ℝ) - a) * ((hfun k b - hfun k a) / (b - a)) := by
  have h1 : b - a ≠ 0 := by linarith
  unfold fval
  field_simp
  ring

lemma parlot_lemma7 (k : ℕ) (hk : 1 ≤ k) :
    (∀ pj : ℝ, 1 / (k : ℝ) < pj → pj ≤ 1 →
      StrictAntiOn (fun pi => ParallelLotteries.fval k pi pj) (Set.Ico 0 (1 / (k : ℝ)))) ∧
    (∀ pi : ℝ, 0 ≤ pi → pi < 1 / (k : ℝ) →
      StrictMonoOn (fun pj => ParallelLotteries.fval k pi pj) (Set.Ioc (1 / (k : ℝ)) 1)) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    refine ⟨fun pj h1 h2 => by norm_num at h1; linarith, fun pi _ _ a ha => ?_⟩
    norm_num at ha
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hc := parlot_strict n
  have hx0 : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
  have hx1 : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith
  set x := 1 / ((n + 2 : ℕ) : ℝ) with hxdef
  constructor
  · intro pj hxj hj1 a ha c hc' hac
    simp only
    rw [parlot_f_eq_b _ a pj (by linarith [ha.2]), parlot_f_eq_b _ c pj (by linarith [hc'.2])]
    have hs := hc.secant_strict_mono (a := pj) (x := a) (y := c) ⟨by linarith, hj1⟩
      ⟨ha.1, by linarith [ha.2]⟩ ⟨hc'.1, by linarith [hc'.2]⟩ (by linarith [ha.2])
      (by linarith [hc'.2]) hac
    have hpos : 0 < pj - x := by linarith
    nlinarith [mul_lt_mul_of_pos_left hs hpos]
  · intro pi hpi0 hpix a ha c hc' hac
    simp only
    rw [parlot_f_eq_a _ pi a (by linarith [ha.1]), parlot_f_eq_a _ pi c (by linarith [hc'.1])]
    have hs := hc.secant_strict_mono (a := pi) (x := a) (y := c) ⟨hpi0, by linarith⟩
      ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hc'.1], hc'.2⟩ (by linarith [ha.1])
      (by linarith [hc'.1]) hac
    have hpos : 0 < x - pi := by linarith
    nlinarith [mul_lt_mul_of_pos_left hs hpos]

lemma parlot_f01 (k : ℕ) (hk : 1 ≤ k) : fval k 0 1 = 2 - 1 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold fval hfun
  simp [hk0, zero_pow (show k ≠ 0 by omega)]
  field_simp
  ring

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    (∀ pi pj : ℝ, 0 < pi → pi < 1 / (k : ℝ) → 1 / (k : ℝ) < pj → pj ≤ 1 →
      ParallelLotteries.fval k pi pj < 2 - 1 / (k : ℝ)) ∧
    Tendsto (fun q : ℝ × ℝ => ParallelLotteries.fval k q.1 q.2)
      (𝓝[Set.Ioo 0 (1 / (k : ℝ)) ×ˢ Set.Ioc (1 / (k : ℝ)) 1] ((0 : ℝ), (1 : ℝ)))
      (𝓝 (2 - 1 / (k : ℝ))) := by
  have hk1 : 1 ≤ k := by omega
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : 1 / (k : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < k by omega)
  obtain ⟨hA, hM⟩ := parlot_lemma7 k hk1
  constructor
  · intro pi pj hpi hpik hpjk hpj
    have h1 : fval k pi pj < fval k 0 pj :=
      hA pj hpjk hpj ⟨le_refl 0, hx0⟩ ⟨hpi.le, hpik⟩ hpi
    have h2 : fval k 0 pj ≤ fval k 0 1 :=
      (hM 0 le_rfl hx0).monotoneOn ⟨hpjk, hpj⟩ ⟨hx1, le_rfl⟩ hpj
    rw [← parlot_f01 k hk1]
    linarith
  · set g : ℝ → ℝ := fun p => (k : ℝ) / ∑ i ∈ Finset.range k, (1 - p) ^ i with hg
    set F : ℝ × ℝ → ℝ := fun q => (q.2 - 1 / (k : ℝ)) / (q.2 - q.1) * g q.1 +
      (1 / (k : ℝ) - q.1) / (q.2 - q.1) * g q.2 with hF
    have hgc : ∀ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → ContinuousAt g p := by
      intro p hp
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      exact (geom_sum_pos (by linarith [hp.2]) (by omega)).ne'
    have hFc : ContinuousAt F ((0 : ℝ), (1 : ℝ)) := by
      have hg0 := hgc 0 ⟨le_rfl, zero_le_one⟩
      have hg1 := hgc 1 ⟨zero_le_one, le_rfl⟩
      have hden : ((1 : ℝ) - 0) ≠ 0 := by norm_num
      apply ContinuousAt.add
      · exact ((continuousAt_snd.sub continuousAt_const).div
          (continuousAt_snd.sub continuousAt_fst) hden).mul (ContinuousAt.comp (f := Prod.fst) (x := ((0:ℝ), (1:ℝ))) hg0 continuousAt_fst)
      · exact ((continuousAt_const.sub continuousAt_fst).div
          (continuousAt_snd.sub continuousAt_fst) hden).mul (ContinuousAt.comp (f := Prod.snd) (x := ((0:ℝ), (1:ℝ))) hg1 continuousAt_snd)
    have hFv : F ((0 : ℝ), (1 : ℝ)) = 2 - 1 / (k : ℝ) := by
      rw [← parlot_f01 k hk1]
      simp only [hF, fval]
      rw [parlot_hfun_eq_geom k hk1 0 ⟨le_rfl, zero_le_one⟩,
        parlot_hfun_eq_geom k hk1 1 ⟨zero_le_one, le_rfl⟩]
    rw [← hFv]
    refine (tendsto_nhdsWithin_of_tendsto_nhds hFc.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [hF, fval]
    rw [parlot_hfun_eq_geom k hk1 q.1 ⟨h1.le, by linarith⟩,
      parlot_hfun_eq_geom k hk1 q.2 ⟨by linarith, h4⟩]
