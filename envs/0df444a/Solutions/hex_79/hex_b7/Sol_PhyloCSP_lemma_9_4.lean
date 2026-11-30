-- Prove2me | solution 1 for PhyloCSP.lemma_9_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:40:30.088425+00:00
-- url     : https://prove2.me/submissions/6163e10d-8c11-4265-bbf2-946834164cb1

import Mathlib
import Theorems.hex_cd.hex_e4.Thm_PhyloCSP_lemma_9_2
import Theorems.hex_77.hex_88.Thm_PhyloCSP_lemma_9_3

set_option autoImplicit false



open MeasureTheory Filter Topology

namespace PhyloCSP.L94Aux

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

lemma integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  (MemLp.of_bound (p := 1) hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))).integrable le_rfl

lemma sq_integral_le {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))
  have h := ProbabilityTheory.variance_nonneg f P
  rw [ProbabilityTheory.variance_eq_sub hL] at h
  simp only [Pi.pow_apply] at h
  linarith

variable (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (h01 : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1)
  (a b : ℝ) (hm : ∀ i j, ∫ ω, Y i ω * Y j ω ∂P = if i = j then a else b)
include hY h01

lemma integrable_YY (i j : ℕ) : Integrable (fun ω => Y i ω * Y j ω) P :=
  integrable_of_abs_le P ((hY i).mul (hY j)) 1 (fun ω => by
    rw [abs_of_nonneg (mul_nonneg (h01 i ω).1 (h01 j ω).1)]
    exact mul_le_one₀ (h01 i ω).2 (h01 j ω).1 (h01 j ω).2)

include hm in
lemma bilin (s : Finset ℕ) (c : ℕ → ℝ) :
    ∫ ω, (∑ i ∈ s, c i * Y i ω) ^ 2 ∂P = b * (∑ i ∈ s, c i) ^ 2 + (a - b) * ∑ i ∈ s, c i ^ 2 := by
  have hpt : ∀ ω, (∑ i ∈ s, c i * Y i ω) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (Y i ω * Y j ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => (integrable_YY P Y hY h01 i j).const_mul _))]
  have : ∀ i ∈ s, ∫ ω, ∑ j ∈ s, (c i * c j) * (Y i ω * Y j ω) ∂P =
      ∑ j ∈ s, (c i * c j) * (b + if i = j then a - b else 0) := by
    intro i _
    rw [integral_finset_sum _ (fun j _ => (integrable_YY P Y hY h01 i j).const_mul _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, hm]; split_ifs <;> ring
  rw [Finset.sum_congr rfl this]
  have e2 : ∀ i ∈ s, ∑ j ∈ s, (c i * c j) * (b + if i = j then a - b else 0) =
      b * (c i * ∑ j ∈ s, c j) + (a - b) * c i ^ 2 := by
    intro i hi
    have : ∀ j, (c i * c j) * (b + if i = j then a - b else 0) =
        b * (c i * c j) + (if i = j then (a - b) * (c i * c j) else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [hi, if_true]; ring
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]

omit hY h01 in
/-- running averages -/
noncomputable def S (n : ℕ) (ω : Ω) : ℝ := (∑ i ∈ Finset.range n, Y i ω) / n

include hm in
lemma sq_diff_S (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∫ ω, (S Y N ω - S Y M ω) ^ 2 ∂P ≤ 1 / N - 1 / M := by
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let c : ℕ → ℝ := fun i => (if i < N then 1 / (N : ℝ) else 0) - 1 / M
  have hrep : ∀ ω, S Y N ω - S Y M ω = ∑ i ∈ Finset.range M, c i * Y i ω := by
    intro ω
    simp only [S, c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hf : (Finset.range M).filter (fun i => i < N) = Finset.range N := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  simp_rw [hrep]
  rw [bilin P Y hY h01 a b hm]
  have hsum : ∑ i ∈ Finset.range M, c i = 0 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hf : (Finset.range M).filter (fun i => i < N) = Finset.range N := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, Finset.card_range]; field_simp; ring
  have hsq : ∑ i ∈ Finset.range M, c i ^ 2 = 1 / N - 1 / M := by
    rw [← Finset.sum_range_add_sum_Ico _ hNM]
    have h1 : ∀ i ∈ Finset.range N, c i ^ 2 = (1 / (N : ℝ) - 1 / M) ^ 2 := by
      intro i hi; simp only [c, if_pos (Finset.mem_range.mp hi)]
    have h2 : ∀ i ∈ Finset.Ico N M, c i ^ 2 = (1 / (M : ℝ)) ^ 2 := by
      intro i hi; simp only [c, if_neg (not_lt.mpr (Finset.mem_Ico.mp hi).1)]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub hNM]
    field_simp; ring
  rw [hsum, hsq]
  have ha : a ≤ 1 := by
    have : ∫ ω, Y 0 ω * Y 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
      integral_mono (integrable_YY P Y hY h01 0 0) (integrable_const 1)
        (fun ω => mul_le_one₀ (h01 0 ω).2 (h01 0 ω).1 (h01 0 ω).2)
    rw [hm] at this; simpa using this
  have hb : 0 ≤ b := by
    have : 0 ≤ ∫ ω, Y 0 ω * Y 1 ω ∂P := integral_nonneg (fun ω => mul_nonneg (h01 0 ω).1 (h01 1 ω).1)
    rw [hm] at this; simpa using this
  have hpos : 0 ≤ 1 / (N : ℝ) - 1 / M := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hNr (by exact_mod_cast hNM)
  have : (a - b) * (1 / (N : ℝ) - 1 / M) ≤ 1 * (1 / (N : ℝ) - 1 / M) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  linarith


omit hY in
lemma S_mem (n : ℕ) (ω : Ω) : 0 ≤ S Y n ω ∧ S Y n ω ≤ 1 := by
  unfold S
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have h1 : 0 ≤ ∑ i ∈ Finset.range n, Y i ω := Finset.sum_nonneg (fun i _ => (h01 i ω).1)
  have h2 : ∑ i ∈ Finset.range n, Y i ω ≤ n := by
    calc _ ≤ ∑ i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (h01 i ω).2)
      _ = n := by simp
  exact ⟨div_nonneg h1 hn.le, (div_le_one hn).mpr h2⟩

omit hY in
lemma S_abs_le (N n : ℕ) (hN : 0 < N) (hNn : N ≤ n) (ω : Ω) :
    |S Y n ω - S Y N ω| ≤ 2 * ((n - N : ℝ) / n) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le hNr (by exact_mod_cast hNn)
  set A := ∑ i ∈ Finset.range N, Y i ω
  set B := ∑ i ∈ Finset.Ico N n, Y i ω
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => (h01 i ω).1)
  have hA1 : A ≤ N := by
    calc A ≤ ∑ i ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (h01 i ω).2)
      _ = N := by simp
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => (h01 i ω).1)
  have hB1 : B ≤ n - N := by
    calc B ≤ ∑ i ∈ Finset.Ico N n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (h01 i ω).2)
      _ = n - N := by simp [Nat.cast_sub hNn]
  have hsplit : ∑ i ∈ Finset.range n, Y i ω = A + B := (Finset.sum_range_add_sum_Ico _ hNn).symm
  have hS : S Y n ω - S Y N ω = B / n - (A / N) * ((n - N) / n) := by
    unfold S; rw [hsplit]; field_simp; ring
  have hu0 : 0 ≤ A / N := div_nonneg hA0 hNr.le
  have hu1 : A / N ≤ 1 := (div_le_one hNr).mpr hA1
  have ht0 : 0 ≤ ((n : ℝ) - N) / n := div_nonneg (by linarith [show (N:ℝ) ≤ n by exact_mod_cast hNn]) hnr.le
  have hv1 : B / n ≤ ((n : ℝ) - N) / n := div_le_div_of_nonneg_right hB1 hnr.le
  have hv0 : 0 ≤ B / n := div_nonneg hB0 hnr.le
  rw [hS, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hu1 ht0, mul_nonneg hu0 ht0]

include hm in
theorem avg_conv : ∀ᵐ ω ∂P, ∃ L, Tendsto (fun n => S Y n ω) atTop (𝓝 L) := by
  let Nk : ℕ → ℕ := fun k => (k + 1) ^ 4
  have hNk0 : ∀ k, 0 < Nk k := fun k => by positivity
  have hNkmono : ∀ k, Nk k ≤ Nk (k + 1) := fun k => Nat.pow_le_pow_left (by omega) 4
  let D : ℕ → Ω → ℝ := fun k ω => S Y (Nk k) ω - S Y (Nk (k + 1)) ω
  have mS : ∀ n, Measurable (S Y n) := fun n =>
    (Finset.measurable_sum _ (fun i _ => hY i)).div_const _
  have mD : ∀ k, Measurable (D k) := fun k => (mS _).sub (mS _)
  have hDb : ∀ k ω, |D k ω| ≤ 1 := fun k ω => by
    have := S_mem Y h01 (Nk k) ω; have := S_mem Y h01 (Nk (k + 1)) ω
    rw [abs_le]; constructor <;> simp only [D] <;> linarith
  have hD2 : ∀ k, ∫ ω, D k ω ^ 2 ∂P ≤ 1 / ((k : ℝ) + 1) ^ 4 := by
    intro k
    have := sq_diff_S P Y hY h01 a b hm (Nk k) (Nk (k + 1)) (hNk0 k) (hNkmono k)
    have h2 : (0 : ℝ) ≤ 1 / (Nk (k + 1) : ℝ) := by positivity
    have : 1 / (Nk k : ℝ) = 1 / ((k : ℝ) + 1) ^ 4 := by simp [Nk]
    linarith
  have hD1 : ∀ k, ∫ ω, |D k ω| ∂P ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := sq_integral_le P (mD k).abs 1 (fun ω => by rw [abs_abs]; exact hDb k ω)
    simp only [sq_abs] at h
    have h' := le_trans h (hD2 k)
    have hx : 0 ≤ ∫ ω, |D k ω| ∂P := integral_nonneg (fun ω => abs_nonneg _)
    have hy : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    have : (1 / ((k : ℝ) + 1) ^ 2) ^ 2 = 1 / ((k : ℝ) + 1) ^ 4 := by
      rw [div_pow, one_pow, ← pow_mul]
    nlinarith
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  have hlin : ∫⁻ ω, ∑' k, ENNReal.ofReal |D k ω| ∂P ≠ ⊤ := by
    rw [lintegral_tsum (fun k => ((mD k).abs.ennreal_ofReal).aemeasurable)]
    have : ∀ k, ∫⁻ ω, ENNReal.ofReal |D k ω| ∂P = ENNReal.ofReal (∫ ω, |D k ω| ∂P) := fun k =>
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_of_abs_le P (mD k).abs 1 (fun ω => by rw [abs_abs]; exact hDb k ω))
        (Filter.Eventually.of_forall (fun ω => abs_nonneg _))).symm
    simp_rw [this]
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)) ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]; exact ENNReal.ofReal_ne_top
    · exact ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal (hD1 k))
  have hae := ae_lt_top (Measurable.ennreal_tsum (fun k => (mD k).abs.ennreal_ofReal)) hlin
  filter_upwards [hae] with ω hω
  have hsD : Summable (fun k => |D k ω|) := by
    have h1 : (∑' k, ((Real.toNNReal |D k ω| : NNReal) : ENNReal)) ≠ ⊤ := by
      simpa [ENNReal.ofReal] using hω.ne
    have h2 := ENNReal.tsum_coe_ne_top_iff_summable.mp h1
    have h3 := NNReal.summable_coe.mpr h2
    simpa [Real.coe_toNNReal _ (abs_nonneg _)] using h3
  obtain ⟨σ, hσ⟩ := hsD.of_abs
  have hpart : ∀ k, S Y (Nk k) ω = S Y (Nk 0) ω - ∑ j ∈ Finset.range k, D j ω := by
    intro k; rw [Finset.sum_range_sub' (fun j => S Y (Nk j) ω)]; ring
  have hlimk : Tendsto (fun k => S Y (Nk k) ω) atTop (𝓝 (S Y (Nk 0) ω - σ)) := by
    rw [show (fun k => S Y (Nk k) ω) = fun k => S Y (Nk 0) ω - ∑ j ∈ Finset.range k, D j ω from
      funext hpart]
    exact tendsto_const_nhds.sub hσ.tendsto_sum_nat
  refine ⟨S Y (Nk 0) ω - σ, ?_⟩
  -- interpolation
  let g : ℕ → ℝ := fun k => 2 * ((1 + 1 / ((k : ℝ) + 1)) ^ 4 - 1)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Continuous (fun t : ℝ => (2 : ℝ) * ((1 + t) ^ 4 - 1)) :=
      continuous_const.mul (((continuous_const.add continuous_id).pow 4).sub continuous_const)
    have := (hc.tendsto 0).comp h0
    simp only [add_zero, one_pow, sub_self, mul_zero] at this
    exact this
  let kk : ℕ → ℕ := fun n => Nat.findGreatest (fun k => Nk k ≤ n) n
  have hkk1 : ∀ n, 1 ≤ n → Nk (kk n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun k => Nk k ≤ n) (Nat.zero_le n) (by simp [Nk]; omega)
  have hkk2 : ∀ n, n < Nk (kk n + 1) := by
    intro n
    by_cases h : kk n + 1 ≤ n
    · have := Nat.findGreatest_is_greatest (P := fun k => Nk k ≤ n) (Nat.lt_succ_self (kk n)) h
      exact lt_of_not_ge this
    · push Not at h
      have : kk n + 2 ≤ Nk (kk n + 1) := by
        simp only [Nk]
        calc kk n + 2 = (kk n + 1 + 1) ^ 1 := by ring
          _ ≤ (kk n + 1 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  have hkk3 : ∀ K n, Nk K ≤ n → K ≤ kk n := fun K n h =>
    Nat.le_findGreatest (le_trans (by simp only [Nk]; calc K ≤ K + 1 := by omega
      _ = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)) h) h
  rw [Metric.tendsto_atTop] at hlimk ⊢
  intro ε hε
  obtain ⟨K1, hK1⟩ := hlimk (ε / 2) (by linarith)
  obtain ⟨K2, hK2⟩ := (Metric.tendsto_atTop.mp hg) (ε / 2) (by linarith)
  refine ⟨Nk (max K1 K2), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (hNk0 _) hn
  set k := kk n
  have hk : max K1 K2 ≤ k := hkk3 _ n hn
  have hlo := hkk1 n hn1
  have hhi := hkk2 n
  have e1 := hK1 k (le_trans (le_max_left _ _) hk)
  have e2 := hK2 k (le_trans (le_max_right _ _) hk)
  rw [Real.dist_eq] at e1 e2 ⊢
  have hb := S_abs_le Y h01 (Nk k) n (hNk0 k) hlo ω
  have hNr : (0 : ℝ) < Nk k := by exact_mod_cast hNk0 k
  have hnr : (Nk k : ℝ) ≤ n := by exact_mod_cast hlo
  have hMr : (n : ℝ) ≤ Nk (k + 1) := by exact_mod_cast hhi.le
  have hratio : ((n : ℝ) - Nk k) / n ≤ ((Nk (k + 1) : ℝ) - Nk k) / Nk k := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le hNr hnr) hNr]; nlinarith
  have hgk : 2 * (((Nk (k + 1) : ℝ) - Nk k) / Nk k) = g k := by
    simp only [g, Nk]; push_cast; field_simp
  have hg0 : 0 ≤ g k := by
    rw [← hgk]
    exact mul_nonneg zero_le_two (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hNkmono k)) hNr.le)
  rw [sub_zero, abs_of_nonneg hg0] at e2
  calc |S Y n ω - (S Y (Nk 0) ω - σ)| ≤ |S Y n ω - S Y (Nk k) ω| + |S Y (Nk k) ω - (S Y (Nk 0) ω - σ)| :=
        abs_sub_le _ _ _
    _ ≤ 2 * ((n - Nk k : ℝ) / n) + |S Y (Nk k) ω - (S Y (Nk 0) ω - σ)| := by gcongr
    _ ≤ g k + |S Y (Nk k) ω - (S Y (Nk 0) ω - σ)| := by rw [← hgk]; gcongr
    _ < ε / 2 + ε / 2 := add_lt_add e2 e1
    _ = ε := add_halves ε

end PhyloCSP.L94Aux



namespace PhyloCSP.L94Aux

open Classical

section Comb

variable {ι : Type} [Fintype ι] (s p : ι → ι → Prop)

/-- contribution of `t` to the (unnormalised) rank of `c` -/
noncomputable def val (t c : ι) : ℝ := (if p t c then 1 else 0) + (if s t c then 1 / 2 else 0)

/-- unnormalised empirical rank -/
noncomputable def rho (c : ι) : ℝ := ∑ t, val s p t c

structure PreorderAx : Prop where
  refl : ∀ u, s u u
  symm : ∀ u v, s u v → s v u
  trans : ∀ u v w, s u v → s v w → s u w
  ps : ∀ u v, p u v → ¬ s u v
  tri : ∀ u v, p u v ∨ s u v ∨ p v u
  F1 : ∀ u v w, p u v → p v w → p u w
  F2 : ∀ u v w, s u v → p v w → p u w
  F3 : ∀ u v w, p u v → s v w → p u w

variable {s p}

lemma val_nonneg (t c : ι) : 0 ≤ val s p t c := by
  unfold val; split_ifs <;> norm_num

lemma val_mono (H : PreorderAx s p) {u v : ι} (huv : p u v) (t : ι) :
    val s p t u ≤ val s p t v := by
  unfold val
  by_cases h1 : p t u
  · have h2 := H.F1 _ _ _ h1 huv
    rw [if_pos h1, if_neg (H.ps _ _ h1), if_pos h2, if_neg (H.ps _ _ h2)]
  · by_cases h3 : s t u
    · have h2 := H.F2 _ _ _ h3 huv
      rw [if_neg h1, if_pos h3, if_pos h2, if_neg (H.ps _ _ h2)]; norm_num
    · rw [if_neg h1, if_neg h3]; have := val_nonneg (s := s) (p := p) t v; unfold val at this
      simpa using this

lemma rho_lt (H : PreorderAx s p) {u v : ι} (huv : p u v) : rho s p u < rho s p v := by
  unfold rho
  apply Finset.sum_lt_sum (fun t _ => val_mono H huv t)
  refine ⟨u, Finset.mem_univ _, ?_⟩
  have hnp : ¬ p u u := fun h => H.ps _ _ h (H.refl u)
  unfold val
  rw [if_neg hnp, if_pos (H.refl u), if_pos huv, if_neg (H.ps _ _ huv)]; norm_num

lemma val_sim (H : PreorderAx s p) {u v : ι} (huv : s u v) (t : ι) :
    val s p t u = val s p t v := by
  unfold val
  have e1 : p t u ↔ p t v := ⟨fun h => H.F3 _ _ _ h huv, fun h => H.F3 _ _ _ h (H.symm _ _ huv)⟩
  have e2 : s t u ↔ s t v := ⟨fun h => H.trans _ _ _ h huv, fun h => H.trans _ _ _ h (H.symm _ _ huv)⟩
  simp only [e1, e2]

lemma rho_sim (H : PreorderAx s p) {u v : ι} (huv : s u v) : rho s p u = rho s p v := by
  unfold rho; exact Finset.sum_congr rfl (fun t _ => val_sim H huv t)

lemma card_between_le (H : PreorderAx s p) {a b : ι} (hab : p a b) :
    ((Finset.univ.filter (fun t => rho s p a < rho s p t ∧ rho s p t ≤ rho s p b)).card : ℝ) ≤
      2 * (rho s p b - rho s p a) := by
  set U := Finset.univ.filter (fun t => rho s p a < rho s p t ∧ rho s p t ≤ rho s p b)
  have hU : ∀ t ∈ U, 1 / 2 ≤ val s p t b - val s p t a := by
    intro t ht
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hta0 : val s p t a = 0 := by
      have h1 : ¬ p t a := fun h => absurd (rho_lt H h) (not_lt.mpr ht.1.le)
      have h2 : ¬ s t a := fun h => by have := rho_sim H h; linarith [ht.1]
      unfold val; rw [if_neg h1, if_neg h2]; norm_num
    have htb : 1 / 2 ≤ val s p t b := by
      rcases H.tri t b with h | h | h
      · unfold val; rw [if_pos h, if_neg (H.ps _ _ h)]; norm_num
      · unfold val; rw [if_pos h]; split_ifs <;> norm_num
      · exact absurd (rho_lt H h) (not_lt.mpr ht.2)
    linarith
  have hsum : ∑ t ∈ U, (1 / 2 : ℝ) ≤ ∑ t ∈ U, (val s p t b - val s p t a) :=
    Finset.sum_le_sum hU
  have hsub : ∑ t ∈ U, (val s p t b - val s p t a) ≤ ∑ t, (val s p t b - val s p t a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun t _ _ => sub_nonneg.mpr (val_mono H hab t))
  have hall : ∑ t, (val s p t b - val s p t a) = rho s p b - rho s p a := by
    unfold rho; rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

lemma card_bad_le (H : PreorderAx s p) (K : ℝ) (hK : 0 ≤ K) (a : ι) :
    ((Finset.univ.filter (fun b => p a b ∧ rho s p b - rho s p a ≤ K)).card : ℝ) ≤ 2 * K := by
  set T := Finset.univ.filter (fun b => p a b ∧ rho s p b - rho s p a ≤ K)
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  obtain ⟨bs, hbs, hmax⟩ := T.exists_max_image (rho s p) h
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hbs
  have hsub : T ⊆ Finset.univ.filter (fun t => rho s p a < rho s p t ∧ rho s p t ≤ rho s p bs) := by
    intro b hb
    have hb' := hb
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rho_lt H hb'.1, hmax b hb⟩
  have h1 := Finset.card_le_card hsub
  have h2 := card_between_le H hbs.1
  have h1' : (T.card : ℝ) ≤
      ((Finset.univ.filter (fun t => rho s p a < rho s p t ∧ rho s p t ≤ rho s p bs)).card : ℝ) := by
    exact_mod_cast h1
  linarith [hbs.2]

lemma sum_bad_le (H : PreorderAx s p) (K : ℝ) (hK : 0 ≤ K) :
    ∑ a, ∑ b, (if p a b ∧ rho s p b - rho s p a ≤ K then (1 : ℝ) else 0) ≤
      Fintype.card ι * (2 * K) := by
  calc ∑ a, ∑ b, (if p a b ∧ rho s p b - rho s p a ≤ K then (1 : ℝ) else 0)
      = ∑ a, ((Finset.univ.filter (fun b => p a b ∧ rho s p b - rho s p a ≤ K)).card : ℝ) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_boole]
    _ ≤ ∑ _a : ι, 2 * K := Finset.sum_le_sum (fun a _ => card_bad_le H K hK a)
    _ = Fintype.card ι * (2 * K) := by simp

end Comb

end PhyloCSP.L94Aux

namespace PhyloCSP.L94Aux

open MeasureTheory Filter Topology Classical

lemma preorderAx_of {ι : Type} [Fintype ι] (o : Z → Z → Bool)
    (ho : IsStrictTotalOrder Z (fun a b => o a b = true)) (heq : Equivalence (simRel o))
    (hint : ∀ x y z : Z, simRel o x y → o x z = true → o z y = true → simRel o x z)
    (k : ι → Z) (hk : Function.Injective k) :
    PreorderAx (fun u v => simRel o (k u) (k v)) (fun u v => precRel o (k u) (k v)) := by
  have tri : ∀ a b : Z, o a b = true ∨ a = b ∨ o b a = true :=
    fun a b => trichotomous_of (fun a b => o a b = true) a b
  have trn : ∀ a b c : Z, o a b = true → o b c = true → o a c = true :=
    fun a b c => trans_of (fun a b => o a b = true)
  have prec_trans : ∀ x y z : Z, precRel o x y → precRel o y z → precRel o x z := by
    intro x y z h1 h2
    refine ⟨trn _ _ _ h1.1 h2.1, fun hs => h1.2 (hint x z y hs h1.1 h2.1)⟩
  have sim_prec : ∀ x y z : Z, simRel o x y → precRel o y z → precRel o x z := by
    intro x y z h1 h2
    refine ⟨?_, fun hs => h2.2 (heq.trans (heq.symm h1) hs)⟩
    rcases tri x z with h | h | h
    · exact h
    · subst h; exact absurd (heq.symm h1) h2.2
    · exact absurd (hint y x z (heq.symm h1) h2.1 h) (h2.2)
  have prec_sim : ∀ x y z : Z, precRel o x y → simRel o y z → precRel o x z := by
    intro x y z h1 h2
    refine ⟨?_, fun hs => h1.2 (heq.trans hs (heq.symm h2))⟩
    rcases tri x z with h | h | h
    · exact h
    · subst h; exact absurd (heq.symm h2) h1.2
    · exact absurd (heq.trans (heq.symm (hint z y x (heq.symm h2) h h1.1)) (heq.symm h2)) h1.2
  refine
    { refl := fun u => heq.refl _
      symm := fun u v h => heq.symm h
      trans := fun u v w h1 h2 => heq.trans h1 h2
      ps := fun u v h => h.2
      tri := fun u v => ?_
      F1 := fun u v w => prec_trans _ _ _
      F2 := fun u v w => sim_prec _ _ _
      F3 := fun u v w => prec_sim _ _ _ }
  by_cases hs : simRel o (k u) (k v)
  · exact Or.inr (Or.inl hs)
  rcases tri (k u) (k v) with h | h | h
  · exact Or.inl ⟨h, hs⟩
  · exact absurd (h ▸ heq.refl _) hs
  · exact Or.inr (Or.inr ⟨h, fun h' => hs (heq.symm h')⟩)

section Setup

variable {Ω : Type} [MeasurableSpace Ω] (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
include hmeas

lemma meas_lt (a x : Z) : Measurable (fun ω => lt ω a x = true) := by
  have : Measurable (fun ω => lt ω a x) :=
    (measurable_pi_apply x).comp ((measurable_pi_apply a).comp hmeas)
  exact measurableSet_setOf.mp (this (measurableSet_singleton true))

lemma meas_sim (x y : Z) : Measurable (fun ω => simRel (lt ω) x y) := by
  unfold simRel
  exact measurable_const.or (Measurable.forall fun a =>
    measurable_const.imp ((meas_lt lt hmeas a x).iff (meas_lt lt hmeas a y)))

lemma meas_prec (x y : Z) : Measurable (fun ω => precRel (lt ω) x y) := by
  unfold precRel
  exact (meas_lt lt hmeas x y).and (meas_sim lt hmeas x y).not

omit hmeas in
lemma meas_decide {Q : Ω → Prop} (hQ : Measurable Q) : Measurable (fun ω => decide (Q ω)) := by
  apply measurable_to_bool
  have : (fun ω => decide (Q ω)) ⁻¹' {true} = {ω | Q ω} := by ext; simp
  rw [this]; exact measurableSet_setOf.mpr hQ

/-- the comparison pair of two leaves -/
noncomputable def cmp (o : Z → Z → Bool) (u v : Z) : Bool × Bool :=
  (decide (simRel o u v), decide (precRel o u v))

lemma meas_patt {n : ℕ} (k : Fin n → Z) :
    Measurable (fun ω (a b : Fin n) => cmp (lt ω) (k a) (k b)) :=
  measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun b =>
    (meas_decide (meas_sim lt hmeas _ _)).prodMk (meas_decide (meas_prec lt hmeas _ _))))

lemma pat_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
    {n : ℕ} (k k' : Fin n → Z) (hk : Function.Injective k) (hk' : Function.Injective k')
    (E : Set (Fin n → Fin n → Bool × Bool)) :
    P {ω | (fun a b => cmp (lt ω) (k a) (k b)) ∈ E} =
      P {ω | (fun a b => cmp (lt ω) (k' a) (k' b)) ∈ E} := by
  have h := lemma_9_3 P lt hmeas horder hinv n k k' hk hk'
  have hE : MeasurableSet E := E.to_countable.measurableSet
  have e1 : {ω | (fun a b => cmp (lt ω) (k a) (k b)) ∈ E} =
      (fun ω (a b : Fin n) => cmp (lt ω) (k a) (k b)) ⁻¹' E := rfl
  have e2 : {ω | (fun a b => cmp (lt ω) (k' a) (k' b)) ∈ E} =
      (fun ω (a b : Fin n) => cmp (lt ω) (k' a) (k' b)) ⁻¹' E := rfl
  rw [e1, e2, ← Measure.map_apply (meas_patt lt hmeas k) hE,
    ← Measure.map_apply (meas_patt lt hmeas k') hE]
  simp only [cmp]
  rw [h]

end Setup

end PhyloCSP.L94Aux

namespace PhyloCSP.L94Aux

open MeasureTheory Filter Topology Classical

lemma inj2 {u v : Z} (h : u ≠ v) : Function.Injective ![u, v] := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

lemma inj3 {u v w : Z} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) : Function.Injective ![u, v, w] := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- the index map skipping `i0` -/
def skip (i0 i : ℕ) : ℕ := if i < i0 then i else i + 1

lemma skip_inj (i0 : ℕ) : Function.Injective (skip i0) := by
  intro a b h; unfold skip at h; split_ifs at h <;> omega

lemma skip_ne (i0 i : ℕ) : skip i0 i ≠ i0 := by unfold skip; split_ifs <;> omega

lemma sum_skip (f : ℕ → ℝ) (i0 n : ℕ) :
    |∑ i ∈ Finset.range n, f i - ∑ i ∈ Finset.range n, f (skip i0 i)| ≤ |f n - f i0| := by
  by_cases hn : n ≤ i0
  · have : ∑ i ∈ Finset.range n, f (skip i0 i) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl (fun i hi => by
        have := Finset.mem_range.mp hi; unfold skip; rw [if_pos (by omega)])
    rw [this, sub_self, abs_zero]; exact abs_nonneg _
  · push Not at hn
    have h1 : ∑ i ∈ Finset.range n, f (skip i0 i) =
        ∑ i ∈ Finset.range i0, f i + ∑ i ∈ Finset.Ico i0 n, f (i + 1) := by
      rw [← Finset.sum_range_add_sum_Ico _ hn.le]
      congr 1
      · exact Finset.sum_congr rfl (fun i hi => by
          have := Finset.mem_range.mp hi; unfold skip; rw [if_pos this])
      · exact Finset.sum_congr rfl (fun i hi => by
          have := (Finset.mem_Ico.mp hi).1; unfold skip; rw [if_neg (by omega)])
    have h2 : ∑ i ∈ Finset.Ico i0 n, f (i + 1) = ∑ i ∈ Finset.Ico (i0 + 1) (n + 1), f i :=
      Finset.sum_Ico_add' f i0 n 1
    have h3 : ∑ i ∈ Finset.range (n + 1), f i =
        ∑ i ∈ Finset.range i0, f i + f i0 + ∑ i ∈ Finset.Ico (i0 + 1) (n + 1), f i := by
      rw [← Finset.sum_range_add_sum_Ico _ (show i0 + 1 ≤ n + 1 by omega), Finset.sum_range_succ]
    rw [Finset.sum_range_succ] at h3
    rw [h1, h2]
    have : ∑ i ∈ Finset.range n, f i -
        (∑ i ∈ Finset.range i0, f i + ∑ i ∈ Finset.Ico (i0 + 1) (n + 1), f i) = f i0 - f n := by
      linarith
    rw [this, abs_sub_comm]

lemma int_ite {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Q : Ω → Prop) [DecidablePred Q] (hQ : MeasurableSet {ω | Q ω}) :
    ∫ ω, (if Q ω then (1 : ℝ) else 0) ∂P = P.real {ω | Q ω} := by
  rw [← integral_indicator_one hQ]
  congr 1 <;> (funext ω; simp [Set.indicator])

section Conv

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
include hmeas horder hinv

omit horder hinv in
lemma meas_sel (sel : Bool × Bool → Bool) (u x : Z) :
    MeasurableSet {ω | sel (cmp (lt ω) u x) = true} := by
  have hm : Measurable (fun ω => cmp (lt ω) u x) :=
    (meas_decide (meas_sim lt hmeas _ _)).prodMk (meas_decide (meas_prec lt hmeas _ _))
  exact hm (measurableSet_singleton _ |>.preimage (measurable_of_countable sel)) |> fun h => by
    simpa [Set.preimage] using h

theorem conv_x (sel : Bool × Bool → Bool) (e : ℕ ≃ Z) (x : Z) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, (if sel (cmp (lt ω) (e i) x) = true then (1 : ℝ) else 0)) / n)
      atTop (𝓝 L) := by
  set i0 := e.symm x
  have hne : ∀ i, e (skip i0 i) ≠ x := fun i h => skip_ne i0 i (e.injective (by rw [h]; simp [i0]))
  let Y : ℕ → Ω → ℝ := fun i ω => if sel (cmp (lt ω) (e (skip i0 i)) x) = true then 1 else 0
  have hY : ∀ i, Measurable (Y i) := fun i =>
    Measurable.ite (meas_sel lt hmeas sel _ x) measurable_const measurable_const
  have h01 : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1 := fun i ω => by
    simp only [Y]; split_ifs <;> norm_num
  set a := P.real {ω | sel (cmp (lt ω) (e (skip i0 0)) x) = true}
  set b := P.real {ω | sel (cmp (lt ω) (e (skip i0 0)) x) = true ∧
    sel (cmp (lt ω) (e (skip i0 1)) x) = true}
  have hm : ∀ i j, ∫ ω, Y i ω * Y j ω ∂P = if i = j then a else b := by
    intro i j
    have hprod : ∀ ω, Y i ω * Y j ω = if (sel (cmp (lt ω) (e (skip i0 i)) x) = true ∧
        sel (cmp (lt ω) (e (skip i0 j)) x) = true) then 1 else 0 := by
      intro ω; simp only [Y]; split_ifs <;> simp_all
    simp_rw [hprod]
    rw [int_ite P (fun ω => sel (cmp (lt ω) (e (skip i0 i)) x) = true ∧
        sel (cmp (lt ω) (e (skip i0 j)) x) = true)
      ((meas_sel lt hmeas sel _ x).inter (meas_sel lt hmeas sel _ x))]
    split_ifs with hij
    · subst hij
      simp only [and_self]
      have := pat_eq lt hmeas P horder hinv ![e (skip i0 i), x] ![e (skip i0 0), x]
        (inj2 (hne i)) (inj2 (hne 0)) {pat | sel (pat 0 1) = true}
      simp only [Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      simp only [Measure.real, a, this]
    · have hij' : e (skip i0 i) ≠ e (skip i0 j) := fun h => hij (skip_inj i0 (e.injective h))
      by_cases h01 : (0 : ℕ) = 1
      · exact absurd h01 (by norm_num)
      have h01' : e (skip i0 0) ≠ e (skip i0 1) := fun h => by
        have := skip_inj i0 (e.injective h); omega
      have := pat_eq lt hmeas P horder hinv ![e (skip i0 i), e (skip i0 j), x]
        ![e (skip i0 0), e (skip i0 1), x]
        (inj3 hij' (hne i) (hne j)) (inj3 h01' (hne 0) (hne 1))
        {pat | sel (pat 0 2) = true ∧ sel (pat 1 2) = true}
      simp only [Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at this
      simp only [Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      simp only [Measure.real, b, this]
  filter_upwards [avg_conv P Y hY h01 a b hm] with ω ⟨L, hL⟩
  refine ⟨L, ?_⟩
  let f : ℕ → ℝ := fun m => if sel (cmp (lt ω) (e m) x) = true then 1 else 0
  have hdiff : ∀ n : ℕ, |(∑ i ∈ Finset.range n, f i) / n - S Y n ω| ≤ 1 / n := by
    intro n
    unfold S
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div, abs_div, abs_of_pos hnr]
    apply div_le_div_of_nonneg_right _ hnr.le
    have := sum_skip f i0 n
    have hf : ∀ m, 0 ≤ f m ∧ f m ≤ 1 := fun m => by simp only [f]; split_ifs <;> norm_num
    have : |f n - f i0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hf n, hf i0]
    calc _ = |∑ i ∈ Finset.range n, f i - ∑ i ∈ Finset.range n, f (skip i0 i)| := rfl
      _ ≤ 1 := le_trans (sum_skip f i0 n) this
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / n - S Y n ω) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hdiff n) h1n
  have := this.add hL
  simp only [sub_add_cancel, zero_add] at this
  exact this

end Conv

end PhyloCSP.L94Aux

namespace PhyloCSP.L94Aux

open MeasureTheory Filter Topology Classical

noncomputable def valB (c : Bool × Bool) : ℝ :=
  (if c.2 = true then 1 else 0) + (if c.1 = true then 1 / 2 else 0)

lemma valB_nonneg (c : Bool × Bool) : 0 ≤ valB c := by unfold valB; split_ifs <;> norm_num

lemma val_eq (o : Z → Z → Bool) {ι : Type} [Fintype ι] (k : ι → Z) (t c : ι) :
    val (fun u v => simRel o (k u) (k v)) (fun u v => precRel o (k u) (k v)) t c =
      valB (cmp o (k t) (k c)) := by
  unfold val valB cmp
  split_ifs <;> simp_all

def Epat {n : ℕ} (a b : Fin n) (K : ℝ) : Set (Fin n → Fin n → Bool × Bool) :=
  {pat | (pat a b).2 = true ∧ ∑ t, valB (pat t b) - ∑ t, valB (pat t a) ≤ K}

lemma ev_perm (o : Z → Z → Bool) {n : ℕ} (k : Fin n → Z) (σ : Equiv.Perm (Fin n))
    (a b : Fin n) (K : ℝ) :
    ((fun u v => cmp o (k (σ u)) (k (σ v))) ∈ Epat a b K) ↔
      ((fun u v => cmp o (k u) (k v)) ∈ Epat (σ a) (σ b) K) := by
  simp only [Epat, Set.mem_setOf_eq]
  rw [Equiv.sum_comp σ (fun t => valB (cmp o (k t) (k (σ b)))),
    Equiv.sum_comp σ (fun t => valB (cmp o (k t) (k (σ a))))]

lemma exists_perm {m : ℕ} (a b : Fin (m + 2)) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = a ∧ σ 1 = b := by
  set b' := Equiv.swap 0 a b with hb'def
  have h01 : (0 : Fin (m + 2)) ≠ 1 := fun h => by simp [Fin.ext_iff] at h
  have hb' : b' ≠ 0 := by
    intro h
    rw [hb'def, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact hab h.symm
  refine ⟨(Equiv.swap 1 b').trans (Equiv.swap 0 a), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h01 hb'.symm, Equiv.swap_apply_left]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left, hb'def, Equiv.swap_apply_self]

lemma int_ite_integrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Q : Ω → Prop) [DecidablePred Q] (hQ : MeasurableSet {ω | Q ω}) :
    Integrable (fun ω => if Q ω then (1 : ℝ) else 0) P := by
  have := (integrable_const (1 : ℝ) (μ := P)).indicator hQ
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp [Set.indicator]

/-- rank numerator: `∑_{i<n} ([z_i ≺ x] + ½ [z_i ∼ x])` -/
noncomputable def rk (o : Z → Z → Bool) (e : ℕ ≃ Z) (n : ℕ) (x : Z) : ℝ :=
  ∑ i ∈ Finset.range n, valB (cmp o (e i) x)

section S3

theorem prob_pair_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
    (hG : ∀ᵐ ω ∂P, Equivalence (simRel (lt ω)) ∧ (∀ x y z : Z, simRel (lt ω) x y →
      lt ω x z = true → lt ω z y = true → simRel (lt ω) x z))
    (e : ℕ ≃ Z) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (a0 b0 : Fin (m + 2)) (hab0 : a0 ≠ b0) :
    P.real {ω | (fun u v => cmp (lt ω) (e (u : Fin (m + 2)).val) (e (v : Fin (m + 2)).val)) ∈
      Epat a0 b0 (ε * (m + 2))} ≤ 4 * ε := by
  set k : Fin (m + 2) → Z := fun t => e t.val with hkdef
  have hk : Function.Injective k := fun u v h => Fin.ext (e.injective h)
  set K : ℝ := ε * (m + 2) with hKdef
  have hK : 0 ≤ K := by positivity
  let S : Fin (m + 2) → Fin (m + 2) → Set Ω := fun a b =>
    {ω | (fun u v => cmp (lt ω) (k u) (k v)) ∈ Epat a b K}
  have hS : ∀ a b, MeasurableSet (S a b) := fun a b =>
    (meas_patt lt hmeas k) (Epat a b K).to_countable.measurableSet
  -- all ordered pairs of distinct indices have the same probability
  have heqp : ∀ a b : Fin (m + 2), a ≠ b → P (S a b) = P (S 0 1) := by
    intro a b hab
    obtain ⟨σ, h0, h1⟩ := exists_perm a b hab
    have hkσ : Function.Injective (fun t => k (σ t)) := hk.comp σ.injective
    have := pat_eq lt hmeas P horder hinv (fun t => k (σ t)) k hkσ hk (Epat 0 1 K)
    have hset : {ω | (fun u v => cmp (lt ω) (k (σ u)) (k (σ v))) ∈ Epat 0 1 K} = S a b := by
      ext ω; simp only [Set.mem_setOf_eq, S]; rw [ev_perm, h0, h1]
    rw [← hset, this]
  -- expected number of bad pairs
  have hbound : ∀ᵐ ω ∂P, (∑ a, ∑ b, (if ω ∈ S a b then (1 : ℝ) else 0)) ≤ ((m + 2 : ℕ) : ℝ) * (2 * K) := by
    filter_upwards [hG] with ω ⟨heq, hint⟩
    have H := preorderAx_of (lt ω) (horder ω) heq hint k hk
    have := sum_bad_le H K hK
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hiff : ω ∈ S a b ↔ (precRel (lt ω) (k a) (k b) ∧
        rho (fun u v => simRel (lt ω) (k u) (k v)) (fun u v => precRel (lt ω) (k u) (k v)) b -
        rho (fun u v => simRel (lt ω) (k u) (k v)) (fun u v => precRel (lt ω) (k u) (k v)) a
          ≤ K) := by
      simp only [S, Epat, Set.mem_setOf_eq, rho, val_eq]
      simp only [cmp, decide_eq_true_eq]
    by_cases h1 : ω ∈ S a b
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
  have hint_i : ∀ a b, Integrable (fun ω => if ω ∈ S a b then (1 : ℝ) else 0) P :=
    fun a b => int_ite_integrable P (fun ω => ω ∈ S a b) (hS a b)
  have hI : ∫ ω, (∑ a, ∑ b, (if ω ∈ S a b then (1 : ℝ) else 0)) ∂P =
      ∑ a, ∑ b, P.real (S a b) := by
    rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hint_i a b))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finset_sum _ (fun b _ => hint_i a b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact int_ite P (fun ω => ω ∈ S a b) (hS a b)
  have hle : ∑ a, ∑ b, P.real (S a b) ≤ ((m + 2 : ℕ) : ℝ) * (2 * K) := by
    rw [← hI]
    calc ∫ ω, (∑ a, ∑ b, (if ω ∈ S a b then (1 : ℝ) else 0)) ∂P
        ≤ ∫ _ω, (((m + 2 : ℕ) : ℝ) * (2 * K) : ℝ) ∂P :=
          integral_mono_ae (integrable_finset_sum _ (fun a _ =>
            integrable_finset_sum _ (fun b _ => hint_i a b))) (integrable_const _) hbound
      _ = ((m + 2 : ℕ) : ℝ) * (2 * K) := by simp
  set q := P.real (S 0 1)
  have hq : ∀ a b : Fin (m + 2), a ≠ b → P.real (S a b) = q := fun a b h => by
    simp only [Measure.real, q, heqp a b h]
  have hge : ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P.real (S a b) ≥ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * q := by
    have h1 : ∀ a : Fin (m + 2), ∑ b : Fin (m + 2), P.real (S a b) ≥ (((m + 2 : ℕ) : ℝ) - 1) * q := by
      intro a
      have : ∀ b, P.real (S a b) ≥ q - (if a = b then q else 0) := by
        intro b; split_ifs with h
        · simp only [sub_self]; exact measureReal_nonneg
        · rw [hq a b h]; simp
      calc ∑ b : Fin (m + 2), P.real (S a b) ≥ ∑ b : Fin (m + 2), (q - (if a = b then q else 0)) :=
            Finset.sum_le_sum (fun b _ => this b)
        _ = (((m + 2 : ℕ) : ℝ) - 1) * q := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]; simp; ring
    calc ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P.real (S a b) ≥ ∑ _a : Fin (m + 2), (((m + 2 : ℕ) : ℝ) - 1) * q :=
          Finset.sum_le_sum (fun a _ => h1 a)
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * q := by simp; ring
  have hab' : P.real (S a0 b0) = q := hq a0 b0 hab0
  show P.real (S a0 b0) ≤ 4 * ε
  rw [hab']
  have hn : ((m + 2 : ℕ) : ℝ) = m + 2 := by push_cast; ring
  rw [hn] at hge hle
  have hq0 : 0 ≤ q := measureReal_nonneg
  have h3 : ((m : ℝ) + 2) * (((m : ℝ) + 1) * q - 2 * ε * ((m : ℝ) + 2)) ≤ 0 := by
    nlinarith
  have h4 : ((m : ℝ) + 1) * q - 2 * ε * ((m : ℝ) + 2) ≤ 0 := by
    by_contra hc; push Not at hc
    have : 0 < ((m : ℝ) + 2) * (((m : ℝ) + 1) * q - 2 * ε * ((m : ℝ) + 2)) := by positivity
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_contra hc; push Not at hc
  nlinarith

end S3

end PhyloCSP.L94Aux

namespace PhyloCSP.L94Aux

open MeasureTheory Filter Topology Classical

lemma zfacts (o : Z → Z → Bool)
    (ho : IsStrictTotalOrder Z (fun a b => o a b = true)) (heq : Equivalence (simRel o))
    (hint : ∀ x y z : Z, simRel o x y → o x z = true → o z y = true → simRel o x z) :
    (∀ x y z, precRel o x y → precRel o y z → precRel o x z) ∧
    (∀ x y z, simRel o x y → precRel o y z → precRel o x z) ∧
    (∀ x y z, precRel o x y → simRel o y z → precRel o x z) ∧
    (∀ x y, precRel o x y ∨ simRel o x y ∨ precRel o y x) := by
  have tri : ∀ a b : Z, o a b = true ∨ a = b ∨ o b a = true :=
    fun a b => trichotomous_of (fun a b => o a b = true) a b
  have trn : ∀ a b c : Z, o a b = true → o b c = true → o a c = true :=
    fun a b c => trans_of (fun a b => o a b = true)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h1 h2
    exact ⟨trn _ _ _ h1.1 h2.1, fun hs => h1.2 (hint x z y hs h1.1 h2.1)⟩
  · intro x y z h1 h2
    refine ⟨?_, fun hs => h2.2 (heq.trans (heq.symm h1) hs)⟩
    rcases tri x z with h | h | h
    · exact h
    · subst h; exact absurd (heq.symm h1) h2.2
    · exact absurd (hint y x z (heq.symm h1) h2.1 h) (h2.2)
  · intro x y z h1 h2
    refine ⟨?_, fun hs => h1.2 (heq.trans hs (heq.symm h2))⟩
    rcases tri x z with h | h | h
    · exact h
    · subst h; exact absurd (heq.symm h2) h1.2
    · exact absurd (heq.trans (heq.symm (hint z y x (heq.symm h2) h h1.1)) (heq.symm h2)) h1.2
  · intro u v
    by_cases hs : simRel o u v
    · exact Or.inr (Or.inl hs)
    rcases tri u v with h | h | h
    · exact Or.inl ⟨h, hs⟩
    · exact absurd (h ▸ heq.refl _) hs
    · exact Or.inr (Or.inr ⟨h, fun h' => hs (heq.symm h')⟩)

lemma valB_mono (o : Z → Z → Bool) {x y : Z}
    (a1 : ∀ u, precRel o u x → precRel o u y) (a2 : ∀ u, simRel o u x → precRel o u y)
    (a3 : ∀ u, precRel o u y → ¬ simRel o u y) (a4 : ∀ u, precRel o u x → ¬ simRel o u x) (u : Z) :
    valB (cmp o u x) ≤ valB (cmp o u y) := by
  have b1 := a1 u; have b2 := a2 u; have b3 := a3 u; have b4 := a4 u
  unfold valB cmp
  simp only [decide_eq_true_eq]
  split_ifs <;> first | (exfalso; tauto) | norm_num

lemma rk_split (o : Z → Z → Bool) (e : ℕ ≃ Z) (n : ℕ) (x : Z) :
    rk o e n x = (∑ i ∈ Finset.range n, (if (cmp o (e i) x).2 = true then (1 : ℝ) else 0)) +
      (∑ i ∈ Finset.range n, (if (cmp o (e i) x).1 = true then (1 : ℝ) else 0)) / 2 := by
  unfold rk valB
  rw [Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> norm_num

theorem strict_xy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
    (hG : ∀ᵐ ω ∂P, Equivalence (simRel (lt ω)) ∧ (∀ x y z : Z, simRel (lt ω) x y →
      lt ω x z = true → lt ω z y = true → simRel (lt ω) x z))
    (e : ℕ ≃ Z) (x y : Z) :
    P {ω | precRel (lt ω) x y ∧
      Tendsto (fun n : ℕ => (rk (lt ω) e n y - rk (lt ω) e n x) / n) atTop (𝓝 0)} = 0 := by
  set B := {ω | precRel (lt ω) x y ∧
      Tendsto (fun n : ℕ => (rk (lt ω) e n y - rk (lt ω) e n x) / n) atTop (𝓝 0)} with hBdef
  by_cases hxy : x = y
  · subst hxy
    have : B = ∅ := by
      ext ω
      simp only [B, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩
      haveI := horder ω
      exact irrefl_of (fun a b => lt ω a b = true) x h.1
    rw [this, measure_empty]
  set ix := e.symm x with hix
  set iy := e.symm y with hiy
  have hixy : ix ≠ iy := fun h => hxy (by simpa [ix, iy] using congrArg e h)
  set M0 := ix + iy with hM0
  have key : ∀ ε : ℝ, 0 < ε → P B ≤ ENNReal.ofReal (4 * ε) := by
    intro ε hε
    let G : ℕ → Set Ω := fun m => {ω | precRel (lt ω) x y ∧
      rk (lt ω) e (m + M0 + 2) y - rk (lt ω) e (m + M0 + 2) x ≤ ε * (((m + M0 : ℕ) : ℝ) + 2)}
    have hGm : ∀ m, P.real (G m) ≤ 4 * ε := by
      intro m
      have hx' : ix < m + M0 + 2 := by omega
      have hy' : iy < m + M0 + 2 := by omega
      have hne : (⟨ix, hx'⟩ : Fin (m + M0 + 2)) ≠ ⟨iy, hy'⟩ := fun h => hixy (Fin.mk.inj_iff.mp h)
      have := prob_pair_le P lt hmeas horder hinv hG e (m + M0) ε hε.le ⟨ix, hx'⟩ ⟨iy, hy'⟩ hne
      refine le_trans (le_of_eq ?_) this
      congr 1
      ext ω
      simp only [G, Epat, Set.mem_setOf_eq, rk]
      rw [← Fin.sum_univ_eq_sum_range (fun i => valB (cmp (lt ω) (e i) y)),
        ← Fin.sum_univ_eq_sum_range (fun i => valB (cmp (lt ω) (e i) x))]
      have ex : e ix = x := by simp [ix]
      have ey : e iy = y := by simp [iy]
      simp only [ex, ey, cmp, decide_eq_true_eq]
    let T : ℕ → Set Ω := fun N => {ω | ∀ m, N ≤ m → ω ∈ G m}
    have hsub : B ⊆ ⋃ N, T N := by
      rintro ω ⟨hp, ht⟩
      have hev := (tendsto_order.1 ht).2 ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine Set.mem_iUnion.2 ⟨N, fun m hm => ⟨hp, ?_⟩⟩
      have h1 := hN (m + M0 + 2) (by omega)
      have hpos : (0 : ℝ) < ((m + M0 + 2 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos] at h1
      push_cast at h1 ⊢
      linarith
    have hmono : Monotone T := fun N N' h ω hω m hm => hω m (le_trans h hm)
    calc P B ≤ P (⋃ N, T N) := measure_mono hsub
      _ = ⨆ N, P (T N) := hmono.measure_iUnion
      _ ≤ _ := iSup_le fun N => (measure_mono (fun ω hω => by simp only [T, Set.mem_setOf_eq] at hω; exact hω N le_rfl)).trans
          (by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hGm N))
  have hr : ∀ ε : ℝ, 0 < ε → P.real B ≤ 4 * ε := fun ε hε =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (key ε hε)
  have h0 : P.real B = 0 := by
    by_contra hc
    have hpos : 0 < P.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hc)
    have := hr (P.real B / 8) (by positivity)
    linarith
  exact (measureReal_eq_zero_iff).mp h0

end PhyloCSP.L94Aux

open MeasureTheory Filter Topology PhyloCSP PhyloCSP.L94Aux in
open Classical in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt) (e : ℕ ≃ Z) :
    ∀ᵐ ω ∂P, ∃ A B : Z → ℝ,
      (∀ x, Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun i => precRel (lt ω) (e i) x)).card : ℝ) / n)
        atTop (𝓝 (A x))) ∧
      (∀ x, Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun i => simRel (lt ω) (e i) x)).card : ℝ) / n)
        atTop (𝓝 (B x))) ∧
      ∀ x y : Z, (A x + B x / 2 = A y + B y / 2 ↔ simRel (lt ω) x y) ∧
        (A x + B x / 2 < A y + B y / 2 ↔ precRel (lt ω) x y) := by
  have : Countable Z := Function.Injective.countable e.symm.injective
  have h92 := lemma_9_2 P lt hmeas horder hinv
  have hG : ∀ᵐ ω ∂P, Equivalence (simRel (lt ω)) ∧ (∀ x y z : Z, simRel (lt ω) x y →
      lt ω x z = true → lt ω z y = true → simRel (lt ω) x z) :=
    h92.mono fun ω h => ⟨h.1, h.2.1⟩
  have hcP := ae_all_iff.2 fun x => conv_x P lt hmeas horder hinv Prod.snd e x
  have hcS := ae_all_iff.2 fun x => conv_x P lt hmeas horder hinv Prod.fst e x
  have hst : ∀ᵐ ω ∂P, ∀ x y, ¬ (precRel (lt ω) x y ∧
      Tendsto (fun n : ℕ => (rk (lt ω) e n y - rk (lt ω) e n x) / n) atTop (𝓝 0)) :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      ae_iff.2 (by simpa only [not_not] using strict_xy P lt hmeas horder hinv hG e x y)
  filter_upwards [hG, hcP, hcS, hst] with ω ⟨heq, hint⟩ hP hS hbad
  choose A hA using hP
  choose B hB using hS
  obtain ⟨ptrans, simprec, precsim, tri⟩ := zfacts (lt ω) (horder ω) heq hint
  have cardP : ∀ x n, ((((Finset.range n).filter (fun i => precRel (lt ω) (e i) x)).card : ℕ) : ℝ) =
      ∑ i ∈ Finset.range n, (if (L94Aux.cmp (lt ω) (e i) x).2 = true then (1 : ℝ) else 0) := by
    intro x n
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold L94Aux.cmp; split_ifs <;> simp_all
  have cardS : ∀ x n, ((((Finset.range n).filter (fun i => simRel (lt ω) (e i) x)).card : ℕ) : ℝ) =
      ∑ i ∈ Finset.range n, (if (L94Aux.cmp (lt ω) (e i) x).1 = true then (1 : ℝ) else 0) := by
    intro x n
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold L94Aux.cmp; split_ifs <;> simp_all
  have hr : ∀ x, Tendsto (fun n : ℕ => rk (lt ω) e n x / n) atTop (𝓝 (A x + B x / 2)) := by
    intro x
    refine ((hA x).add ((hB x).div_const 2)).congr (fun n => ?_)
    rw [rk_split]; ring
  have req : ∀ x y, simRel (lt ω) x y → A x + B x / 2 = A y + B y / 2 := by
    intro x y hxy
    have hc : ∀ u, L94Aux.cmp (lt ω) u x = L94Aux.cmp (lt ω) u y := by
      intro u
      have s1 : simRel (lt ω) u x ↔ simRel (lt ω) u y :=
        ⟨fun h => heq.trans h hxy, fun h => heq.trans h (heq.symm hxy)⟩
      have s2 : precRel (lt ω) u x ↔ precRel (lt ω) u y :=
        ⟨fun h => precsim _ _ _ h hxy, fun h => precsim _ _ _ h (heq.symm hxy)⟩
      unfold L94Aux.cmp
      rw [Prod.mk.injEq]
      exact ⟨decide_eq_decide.mpr s1, decide_eq_decide.mpr s2⟩
    have : (fun n : ℕ => rk (lt ω) e n x / n) = (fun n : ℕ => rk (lt ω) e n y / n) := by
      funext n; unfold rk; simp only [hc]
    exact tendsto_nhds_unique (hr x) (this ▸ hr y)
  have rlt : ∀ x y, precRel (lt ω) x y → A x + B x / 2 < A y + B y / 2 := by
    intro x y hxy
    have hmono : ∀ n : ℕ, rk (lt ω) e n x / n ≤ rk (lt ω) e n y / n := by
      intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      unfold rk
      exact Finset.sum_le_sum (fun i _ => valB_mono (lt ω)
        (fun u h => ptrans _ _ _ h hxy) (fun u h => simprec _ _ _ h hxy)
        (fun u h => h.2) (fun u h => h.2) (e i))
    have hle := le_of_tendsto_of_tendsto' (hr x) (hr y) hmono
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hbad x y
      refine ⟨hxy, ?_⟩
      have := (hr y).sub (hr x)
      rw [← h, sub_self] at this
      exact this.congr (fun n => by rw [sub_div])
  refine ⟨A, B, fun x => (hA x).congr (fun n => by rw [cardP]),
    fun x => (hB x).congr (fun n => by rw [cardS]), fun x y => ⟨⟨fun h => ?_, req x y⟩, ⟨fun h => ?_, rlt x y⟩⟩⟩
  · rcases tri x y with hp | hs | hp
    · exact absurd h (ne_of_lt (rlt x y hp))
    · exact hs
    · exact absurd h (ne_of_gt (rlt y x hp))
  · rcases tri x y with hp | hs | hp
    · exact hp
    · exact absurd (req x y hs) (ne_of_lt h)
    · exact absurd (rlt y x hp) (not_lt.2 h.le)

