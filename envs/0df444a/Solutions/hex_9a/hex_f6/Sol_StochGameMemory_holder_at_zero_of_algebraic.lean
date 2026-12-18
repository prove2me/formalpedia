-- Prove2me | solution 1 for StochGameMemory.holder_at_zero_of_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:30:37.918094+00:00
-- url     : https://prove2.me/submissions/74d9be35-30f9-4321-b4f2-84fd53eff9a8

import Mathlib

open Polynomial
namespace StochGameMemory.NewtonPf
theorem coeff_bound (a : ℝ[X]) (ha : a ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ →
    |a.trailingCoeff| / 2 * x ^ a.natTrailingDegree ≤ |a.eval x| ∧
      |a.eval x| ≤ 2 * |a.trailingCoeff| * x ^ a.natTrailingDegree := by
  set d := a.natTrailingDegree
  set t := a.trailingCoeff
  have ht : t ≠ 0 := mt trailingCoeff_eq_zero.mp ha
  have htpos : 0 < |t| := abs_pos.mpr ht
  obtain ⟨b, hb⟩ : X ^ d ∣ a :=
    X_pow_dvd_iff.mpr (fun n hn => coeff_eq_zero_of_lt_natTrailingDegree hn)
  have hb0 : b.eval 0 = t := by
    rw [← coeff_zero_eq_eval_zero]
    have : a.coeff (0 + d) = b.coeff 0 := by rw [hb, coeff_X_pow_mul]
    rw [← this, zero_add]; rfl
  have hc := b.continuous.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (|t| / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have hd : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxδ
  have h1 := hδ' hd
  rw [Real.dist_eq, hb0] at h1
  have hev : a.eval x = x ^ d * b.eval x := by rw [hb, eval_mul, eval_pow, eval_X]
  have hxd : 0 < x ^ d := pow_pos hx d
  rw [hev, abs_mul, abs_of_pos hxd]
  have h2 : |t| / 2 ≤ |b.eval x| := by
    have := abs_sub_abs_le_abs_sub t (b.eval x)
    rw [abs_sub_comm] at h1; linarith
  have h3 : |b.eval x| ≤ 2 * |t| := by
    have := abs_sub_abs_le_abs_sub (b.eval x) t
    linarith
  constructor <;> nlinarith
theorem two_dominant (S : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ j ∈ S, α j ≠ 0) (y : ℝ) (hy : y ≠ 0)
    (hsum : ∑ j ∈ S, α j * y ^ j = 0) (hS : S.Nonempty) :
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ |α v| * |y| ^ (v - u) ≤ S.card * |α u| ∧
      |α u| ≤ S.card * (|α v| * |y| ^ (v - u)) := by
  set g : ℕ → ℝ := fun j => |α j| * |y| ^ j with hg
  have hgpos : ∀ j ∈ S, 0 < g j := fun j hj => by
    simp only [hg]; exact mul_pos (abs_pos.mpr (hα j hj)) (pow_pos (abs_pos.mpr hy) j)
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image g hS
  have hk : g k ≤ ∑ j ∈ S.erase k, g j := by
    have h1 : α k * y ^ k = -∑ j ∈ S.erase k, α j * y ^ j := by
      rw [← Finset.add_sum_erase S _ hkS] at hsum; linarith
    have h2 : |α k * y ^ k| ≤ ∑ j ∈ S.erase k, |α j * y ^ j| := by
      rw [h1, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
    simpa [hg, abs_mul, abs_pow] using h2
  have hne : (S.erase k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hk
    linarith [hgpos k hkS]
  obtain ⟨j, hjS, hjmax⟩ := (S.erase k).exists_max_image g hne
  have hjk : j ≠ k := Finset.ne_of_mem_erase hjS
  have hjS' : j ∈ S := Finset.mem_of_mem_erase hjS
  have hsumle : ∑ i ∈ S.erase k, g i ≤ (S.erase k).card * g j := by
    have := Finset.sum_le_card_nsmul (S.erase k) g (g j) hjmax
    simpa [nsmul_eq_mul] using this
  have hcard : ((S.erase k).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset k S)
  have hgk : g k ≤ S.card * g j := by
    have := mul_le_mul_of_nonneg_right hcard (le_of_lt (hgpos j hjS'))
    linarith
  have hgj : g j ≤ g k := hkmax j hjS'
  have hypos : 0 < |y| := abs_pos.mpr hy
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · 
    refine ⟨j, hjS', k, hkS, hlt, ?_, ?_⟩
    · have hpow : |y| ^ k = |y| ^ j * |y| ^ (k - j) := by rw [← pow_add]; congr 1; omega
      have : g k = |y| ^ j * (|α k| * |y| ^ (k - j)) := by simp only [hg]; rw [hpow]; ring
      have h' : g j = |y| ^ j * |α j| := by simp only [hg]; ring
      have hyj : 0 < |y| ^ j := pow_pos hypos j
      rw [this, h'] at hgk
      have : |y| ^ j * (|α k| * |y| ^ (k - j)) ≤ |y| ^ j * (S.card * |α j|) := by linarith
      exact le_of_mul_le_mul_left this hyj
    · have hpow : |y| ^ k = |y| ^ j * |y| ^ (k - j) := by rw [← pow_add]; congr 1; omega
      have : g k = |y| ^ j * (|α k| * |y| ^ (k - j)) := by simp only [hg]; rw [hpow]; ring
      have h' : g j = |y| ^ j * |α j| := by simp only [hg]; ring
      have hyj : 0 < |y| ^ j := pow_pos hypos j
      rw [this, h'] at hgj
      have h3 := le_of_mul_le_mul_left hgj hyj
      have hc1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
      have : 0 ≤ |α k| * |y| ^ (k - j) := by positivity
      nlinarith
  · 
    refine ⟨k, hkS, j, hjS', hlt, ?_, ?_⟩
    · have hpow : |y| ^ j = |y| ^ k * |y| ^ (j - k) := by rw [← pow_add]; congr 1; omega
      have : g j = |y| ^ k * (|α j| * |y| ^ (j - k)) := by simp only [hg]; rw [hpow]; ring
      have h' : g k = |y| ^ k * |α k| := by simp only [hg]; ring
      have hyk : 0 < |y| ^ k := pow_pos hypos k
      rw [this, h'] at hgj
      have h3 := le_of_mul_le_mul_left hgj hyk
      have hc1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
      have : 0 ≤ |α k| := abs_nonneg _
      nlinarith
    · have hpow : |y| ^ j = |y| ^ k * |y| ^ (j - k) := by rw [← pow_add]; congr 1; omega
      have : g j = |y| ^ k * (|α j| * |y| ^ (j - k)) := by simp only [hg]; rw [hpow]; ring
      have h' : g k = |y| ^ k * |α k| := by simp only [hg]; ring
      have hyk : 0 < |y| ^ k := pow_pos hypos k
      rw [this, h'] at hgk
      have : |y| ^ k * |α k| ≤ |y| ^ k * (S.card * (|α j| * |y| ^ (j - k))) := by linarith
      exact le_of_mul_le_mul_left this hyk
end StochGameMemory.NewtonPf


open Polynomial
namespace StochGameMemory.NewtonPf
theorem eval_map_evalRingHom (R : ℝ[X][X]) (x y : ℝ) :
    (R.map (evalRingHom x)).eval y = ∑ j ∈ R.support, (R.coeff j).eval x * y ^ j := by
  rw [eval_map, eval₂_eq_sum, Polynomial.sum_def]
  rfl
theorem newton (R : ℝ[X][X]) : ∃ C c β x0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < β ∧ 0 < x0 ∧ x0 ≤ 1 ∧
    ∀ x : ℝ, 0 < x → x < x0 → ∀ y : ℝ, R.map (evalRingHom x) ≠ 0 →
      (R.map (evalRingHom x)).eval y = 0 → |y| ≤ C * x ^ β ∨ c ≤ |y| := by
  by_cases hR : R = 0
  · refine ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, le_rfl, ?_⟩
    intro x _ _ y hne _
    exact absurd (by rw [hR, Polynomial.map_zero]) hne
  have hS : R.support.Nonempty := Polynomial.support_nonempty.mpr hR
  set S := R.support with hSdef
  have hδex : ∀ j, ∃ δ : ℝ, 0 < δ ∧ (R.coeff j ≠ 0 → ∀ x : ℝ, 0 < x → x < δ →
      |(R.coeff j).trailingCoeff| / 2 * x ^ (R.coeff j).natTrailingDegree ≤ |(R.coeff j).eval x| ∧
      |(R.coeff j).eval x| ≤ 2 * |(R.coeff j).trailingCoeff| * x ^ (R.coeff j).natTrailingDegree) := by
    intro j
    by_cases hj : R.coeff j = 0
    · exact ⟨1, one_pos, fun h => absurd hj h⟩
    · obtain ⟨δ, hδ, h⟩ := coeff_bound (R.coeff j) hj
      exact ⟨δ, hδ, fun _ => h⟩
  choose δ hδpos hδ using hδex
  set t : ℕ → ℝ := fun j => |(R.coeff j).trailingCoeff| with ht
  have htpos : ∀ j ∈ S, 0 < t j := fun j hj => by
    simp only [ht]
    exact abs_pos.mpr (mt trailingCoeff_eq_zero.mp (Polynomial.mem_support_iff.mp hj))
  set Tmin := S.inf' hS t
  set Tmax := S.sup' hS t
  have hTmin : 0 < Tmin := (Finset.lt_inf'_iff hS).mpr htpos
  have hTminle : ∀ j ∈ S, Tmin ≤ t j := fun j hj => Finset.inf'_le t hj
  have hTmaxge : ∀ j ∈ S, t j ≤ Tmax := fun j hj => Finset.le_sup' t hj
  obtain ⟨j0, hj0⟩ := hS
  have hTmax : 0 < Tmax := lt_of_lt_of_le (htpos j0 hj0) (hTmaxge j0 hj0)
  set N : ℝ := (S.card : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Finset.card_pos.mpr ⟨j0, hj0⟩
  set K : ℝ := 4 * N * Tmax / Tmin
  have hK : 0 < K := by positivity
  set k0 : ℝ := Tmin / (4 * N * Tmax)
  have hk0 : 0 < k0 := by positivity
  set D := R.natDegree
  set β : ℝ := ((D + 1 : ℕ) : ℝ)⁻¹
  have hβ : 0 < β := by positivity
  have hS' : S.Nonempty := ⟨j0, hj0⟩
  set x0 := min 1 (S.inf' hS' δ)
  have hx0 : 0 < x0 := lt_min one_pos ((Finset.lt_inf'_iff hS').mpr fun j _ => hδpos j)
  refine ⟨K ^ β, min k0 1, β, x0, Real.rpow_pos_of_pos hK β, lt_min hk0 one_pos, hβ, hx0,
    min_le_left _ _, ?_⟩
  intro x hx hxx0 y _ hy0
  have hx1 : x ≤ 1 := le_trans (le_of_lt hxx0) (min_le_left _ _)
  have hxδ : ∀ j ∈ S, x < δ j := fun j hj =>
    lt_of_lt_of_le hxx0 (le_trans (min_le_right _ _) (Finset.inf'_le δ hj))
  by_cases hy : y = 0
  · left; rw [hy, abs_zero]; positivity
  have hbd : ∀ j ∈ S, t j / 2 * x ^ (R.coeff j).natTrailingDegree ≤ |(R.coeff j).eval x| ∧
      |(R.coeff j).eval x| ≤ 2 * t j * x ^ (R.coeff j).natTrailingDegree := fun j hj =>
    hδ j (Polynomial.mem_support_iff.mp hj) x hx (hxδ j hj)
  have hαne : ∀ j ∈ S, (R.coeff j).eval x ≠ 0 := fun j hj => by
    have h1 := (hbd j hj).1
    have : 0 < t j / 2 * x ^ (R.coeff j).natTrailingDegree := by
      have := htpos j hj; positivity
    intro h0; rw [h0, abs_zero] at h1; linarith
  rw [eval_map_evalRingHom] at hy0
  obtain ⟨u, hu, v, hv, huv, hA, hB⟩ :=
    two_dominant S (fun j => (R.coeff j).eval x) hαne y hy hy0 hS'
  set m := v - u
  have hm1 : 1 ≤ m := by omega
  have hvD : v ≤ D := Polynomial.le_natDegree_of_mem_supp v hv
  have hmD : m ≤ D + 1 := by omega
  set du := (R.coeff u).natTrailingDegree
  set dv := (R.coeff v).natTrailingDegree
  set Y := |y| ^ m
  have hY : 0 ≤ Y := by positivity
  have hau := hbd u hu
  have hav := hbd v hv
  have htu1 := hTminle u hu; have htu2 := hTmaxge u hu
  have htv1 := hTminle v hv; have htv2 := hTmaxge v hv
  have hxdu : 0 < x ^ du := pow_pos hx du
  have hxdv : 0 < x ^ dv := pow_pos hx dv
  have hA' : Tmin / 2 * x ^ dv * Y ≤ 2 * N * Tmax * x ^ du := by
    have e1 : Tmin / 2 * x ^ dv ≤ |(R.coeff v).eval x| :=
      le_trans (by gcongr) hav.1
    have e2 : |(R.coeff u).eval x| ≤ 2 * Tmax * x ^ du := le_trans hau.2 (by gcongr)
    calc Tmin / 2 * x ^ dv * Y ≤ |(R.coeff v).eval x| * Y := mul_le_mul_of_nonneg_right e1 hY
      _ ≤ N * |(R.coeff u).eval x| := hA
      _ ≤ N * (2 * Tmax * x ^ du) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = 2 * N * Tmax * x ^ du := by ring
  have hB' : Tmin / 2 * x ^ du ≤ 2 * N * Tmax * x ^ dv * Y := by
    have e1 : Tmin / 2 * x ^ du ≤ |(R.coeff u).eval x| := le_trans (by gcongr) hau.1
    have e2 : |(R.coeff v).eval x| ≤ 2 * Tmax * x ^ dv := le_trans hav.2 (by gcongr)
    calc Tmin / 2 * x ^ du ≤ |(R.coeff u).eval x| := e1
      _ ≤ N * (|(R.coeff v).eval x| * Y) := hB
      _ ≤ N * (2 * Tmax * x ^ dv * Y) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right e2 hY
      _ = 2 * N * Tmax * x ^ dv * Y := by ring
  by_cases hy1 : 1 ≤ |y|
  · right; exact le_trans (min_le_right _ _) hy1
  push Not at hy1
  have hyabs : 0 ≤ |y| := abs_nonneg y
  rcases le_or_gt du dv with hd | hd
  · 
    right
    have hxp : x ^ dv ≤ x ^ du := pow_le_pow_of_le_one hx.le hx1 hd
    have h1 : Tmin / 2 * x ^ du ≤ 2 * N * Tmax * x ^ du * Y := by
      refine le_trans hB' ?_
      have : 0 ≤ 2 * N * Tmax := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxp this) hY
    have h2 : Tmin / 2 ≤ 2 * N * Tmax * Y := by
      have h3 : x ^ du * (Tmin / 2) ≤ x ^ du * (2 * N * Tmax * Y) := by linarith
      exact le_of_mul_le_mul_left h3 hxdu
    have h4 : k0 ≤ Y := by
      simp only [k0]; rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : Y ≤ |y| := by
      simp only [Y]
      calc |y| ^ m ≤ |y| ^ 1 := pow_le_pow_of_le_one hyabs hy1.le hm1
        _ = |y| := pow_one _
    exact le_trans (min_le_left _ _) (le_trans h4 h5)
  · 
    left
    have hxp : x ^ du ≤ x ^ dv * x := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one hx.le hx1 (by omega)
    have h1 : Tmin / 2 * x ^ dv * Y ≤ 2 * N * Tmax * (x ^ dv * x) := by
      refine le_trans hA' ?_
      have : 0 ≤ 2 * N * Tmax := by positivity
      exact mul_le_mul_of_nonneg_left hxp this
    have h2 : Tmin / 2 * Y ≤ 2 * N * Tmax * x := by
      have h3 : x ^ dv * (Tmin / 2 * Y) ≤ x ^ dv * (2 * N * Tmax * x) := by linarith
      exact le_of_mul_le_mul_left h3 hxdv
    have h4 : Y ≤ K * x := by
      simp only [K]; rw [div_mul_eq_mul_div, le_div_iff₀ hTmin]; linarith
    have h5 : |y| ^ (D + 1) ≤ K * x := le_trans (pow_le_pow_of_le_one hyabs hy1.le hmD) h4
    have h6 : |y| = (|y| ^ (D + 1)) ^ β := by
      simp only [β]; rw [Real.pow_rpow_inv_natCast hyabs (by omega)]
    rw [h6, ← Real.mul_rpow hK.le hx.le]
    exact Real.rpow_le_rpow (by positivity) h5 hβ.le
end StochGameMemory.NewtonPf


open Polynomial Filter Topology
namespace StochGameMemory.NewtonPf
theorem cluster_value (f : ℝ → ℝ) (B : ℝ) (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |f x| ≤ B) :
    ∃ L : ℝ, ∀ η : ℝ, 0 < η → ∀ x1 : ℝ, 0 < x1 → ∃ x, 0 < x ∧ x < x1 ∧ |f x - L| < η := by
  set u : ℕ → ℝ := fun k => f (1 / ((k : ℝ) + 2))
  have hu : ∀ k, u k ∈ Metric.closedBall (0 : ℝ) B := by
    intro k
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    apply hB
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hu
  refine ⟨L, fun η hη x1 hx1 => ?_⟩
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N1, hN1⟩ := hlim η hη
  set n := max N1 (⌈1 / x1⌉₊)
  have hn := hN1 n (le_max_left _ _)
  have hφn : n ≤ φ n := hφ.id_le n
  refine ⟨1 / ((φ n : ℝ) + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / x1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    have h2 : (n : ℝ) ≤ φ n := by exact_mod_cast hφn
    rw [div_le_iff₀ hx1] at h1
    nlinarith
  · rw [Real.dist_eq] at hn; exact hn
theorem shift_map (q : ℝ[X][X]) (L x : ℝ) :
    (q.comp (X + C (C L))).map (evalRingHom x) = (q.map (evalRingHom x)).comp (X + C L) := by
  rw [Polynomial.map_comp]; congr 1
  simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
theorem holder_main (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (B : ℝ) (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |f x| ≤ B)
    (Q : Finset (Polynomial (Polynomial ℝ)))
    (hQ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ Q, q.map (Polynomial.evalRingHom x) ≠ 0 ∧
      (q.map (Polynomial.evalRingHom x)).eval (f x) = 0) :
    ∃ L β C x₁ : ℝ, 0 < β ∧ 0 < C ∧ 0 < x₁ ∧
      ∀ x : ℝ, 0 < x → x < x₁ → |f x - L| ≤ C * x ^ β := by
  obtain ⟨L, hclust⟩ := cluster_value f B hB
  have hQne : Q.Nonempty := by
    obtain ⟨q, hq, -⟩ := hQ 1 ⟨one_pos, le_rfl⟩; exact ⟨q, hq⟩
  set R : ℝ[X][X] → ℝ[X][X] := fun q => q.comp (X + C (C L))
  choose Cf cf βf xf hCf hcf hβf hxf hxf1 hnew using newton
  set Cm := Q.sup' hQne (fun q => Cf (R q))
  set cm := Q.inf' hQne (fun q => cf (R q))
  set βm := Q.inf' hQne (fun q => βf (R q))
  set xm := Q.inf' hQne (fun q => xf (R q))
  obtain ⟨q0, hq0⟩ := hQne
  have hCm : 0 < Cm := lt_of_lt_of_le (hCf (R q0)) (Finset.le_sup' (fun q => Cf (R q)) hq0)
  have hcm : 0 < cm := (Finset.lt_inf'_iff _).mpr fun q _ => hcf (R q)
  have hβm : 0 < βm := (Finset.lt_inf'_iff _).mpr fun q _ => hβf (R q)
  have hxm : 0 < xm := (Finset.lt_inf'_iff _).mpr fun q _ => hxf (R q)
  have hxm1 : xm ≤ 1 := le_trans (Finset.inf'_le _ hq0) (hxf1 (R q0))
  have hdich : ∀ x, 0 < x → x < xm → |f x - L| ≤ Cm * x ^ βm ∨ cm ≤ |f x - L| := by
    intro x hx hxx
    have hx1 : x ≤ 1 := le_trans hxx.le hxm1
    obtain ⟨q, hq, hne, hroot⟩ := hQ x ⟨hx, hx1⟩
    have hxq : x < xf (R q) := lt_of_lt_of_le hxx (Finset.inf'_le _ hq)
    have hne' : (R q).map (evalRingHom x) ≠ 0 := by
      simp only [R]; rw [shift_map]
      intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact hne h0
      · have := congrArg Polynomial.natDegree h0
        rw [natDegree_C, natDegree_X_add_C] at this
        exact one_ne_zero this
    have hroot' : ((R q).map (evalRingHom x)).eval (f x - L) = 0 := by
      simp only [R]; rw [shift_map, eval_comp]; simpa using hroot
    rcases hnew (R q) x hx hxq (f x - L) hne' hroot' with h | h
    · left
      refine le_trans h ?_
      have h1 : Cf (R q) ≤ Cm := Finset.le_sup' (fun q => Cf (R q)) hq
      have h2 : x ^ βf (R q) ≤ x ^ βm :=
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (Finset.inf'_le _ hq)
      have h3 : 0 ≤ x ^ βf (R q) := Real.rpow_nonneg hx.le _
      nlinarith [Real.rpow_nonneg hx.le βm]
    · right; exact le_trans (Finset.inf'_le _ hq) h
  set a := cm / (2 * Cm)
  have ha : 0 < a := by positivity
  set x2 := min xm (a ^ βm⁻¹)
  have hx2 : 0 < x2 := lt_min hxm (Real.rpow_pos_of_pos ha _)
  have hsmall : ∀ x, 0 < x → x < x2 → Cm * x ^ βm < cm / 2 := by
    intro x hx hxx
    have h1 : x ^ βm < (a ^ βm⁻¹) ^ βm :=
      Real.rpow_lt_rpow hx.le (lt_of_lt_of_le hxx (min_le_right _ _)) hβm
    rw [Real.rpow_inv_rpow ha.le hβm.ne'] at h1
    have : Cm * x ^ βm < Cm * a := mul_lt_mul_of_pos_left h1 hCm
    have : Cm * a = cm / 2 := by simp only [a]; field_simp
    linarith
  refine ⟨L, βm, Cm, x2, hβm, hCm, hx2, ?_⟩
  intro xb hxb hxb2
  by_contra hcon
  have hxbm : xb < xm := lt_of_lt_of_le hxb2 (min_le_left _ _)
  have hbig : cm ≤ |f xb - L| := by
    rcases hdich xb hxb hxbm with h | h
    · exact absurd h hcon
    · exact h
  obtain ⟨xa, hxa, hxa2, hfa⟩ := hclust (cm / 2) (by positivity) x2 hx2
  have hsub : Set.uIcc xa xb ⊆ Set.Ioc 0 1 := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have hx21 : x2 ≤ 1 := le_trans (min_le_left _ _) hxm1
    constructor
    · rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    · rcases ht with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith
  have hcont : ContinuousOn (fun t => |f t - L|) (Set.uIcc xa xb) :=
    ((hf.mono hsub).sub continuousOn_const).abs
  have hmem : 3 * cm / 4 ∈ Set.uIcc (|f xa - L|) (|f xb - L|) := by
    rw [Set.mem_uIcc]; left; constructor <;> linarith
  obtain ⟨t, ht, hteq⟩ := intermediate_value_uIcc hcont hmem
  have ht' : 0 < t ∧ t < x2 := by
    rw [Set.mem_uIcc] at ht
    constructor
    · rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    · rcases ht with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith
  have htm : t < xm := lt_of_lt_of_le ht'.2 (min_le_left _ _)
  simp only at hteq
  rcases hdich t ht'.1 htm with h | h
  · have := hsmall t ht'.1 ht'.2; linarith
  · linarith
end StochGameMemory.NewtonPf


theorem solution (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (B : ℝ) (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |f x| ≤ B)
    (Q : Finset (Polynomial (Polynomial ℝ)))
    (hQ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ Q, q.map (Polynomial.evalRingHom x) ≠ 0 ∧
      (q.map (Polynomial.evalRingHom x)).eval (f x) = 0) :
    ∃ L β C x₁ : ℝ, 0 < β ∧ 0 < C ∧ 0 < x₁ ∧
      ∀ x : ℝ, 0 < x → x < x₁ → |f x - L| ≤ C * x ^ β :=
  StochGameMemory.NewtonPf.holder_main f hf B hB Q hQ
