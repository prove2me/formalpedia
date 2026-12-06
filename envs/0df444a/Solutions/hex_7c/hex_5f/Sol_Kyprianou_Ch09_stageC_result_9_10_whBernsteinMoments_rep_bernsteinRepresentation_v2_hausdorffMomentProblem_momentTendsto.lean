-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T21:39:51.024667+00:00
-- url     : https://prove2.me/submissions/d43ef11d-0b97-442d-bb87-64ad6da00c76

import Mathlib
import Theorems.hex_46.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- Hausdorff difference sums `((−Δ)^j a)(k)`. -/
noncomputable def hausD (a : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)

/-- Hausdorff weights `w n k = C(n,k) ((−Δ)^{n−k} a)(k)`. -/
noncomputable def hausW (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * hausD a (n - k) k

/-- The Hausdorff approximant measures. -/
noncomputable def hausMu (a : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (n + 1), (hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)

/-- Power sums of the weights. -/
noncomputable def hausS (a : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), hausW a n k * (k : ℝ) ^ m

theorem hausW_nonneg {a : ℕ → ℝ}
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i))
    (n k : ℕ) (hk : k ≤ n) : 0 ≤ hausW a n k :=
  (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights a ha n).1 k hk

theorem hausW_mass {a : ℕ → ℝ}
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i))
    (n : ℕ) : ∑ k ∈ Finset.range (n + 1), hausW a n k = a 0 :=
  (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights a ha n).2

theorem hausD_shift (a : ℕ → ℝ) (j k : ℕ) :
    hausD (fun t => a (t + 1)) j k = hausD a j (k + 1) := by
  apply Finset.sum_congr rfl
  intro i _
  show (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i + 1)
      = (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + 1 + i)
  rw [show k + i + 1 = k + 1 + i by omega]

theorem node_mem {n k : ℕ} (hk : k ≤ n) : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Set.mem_Icc.2 ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hk0 : k = 0 := by omega
    simp [hn, hk0]
  · rw [div_le_one (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
    exact_mod_cast hk

theorem muw_support {a : ℕ → ℝ} (n : ℕ) : hausMu a n (Set.Icc 0 1)ᶜ = 0 := by
  show (∑ k ∈ Finset.range (n + 1), (hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)) (Set.Icc 0 1)ᶜ = 0
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 (node_mem hkn)), smul_zero]

theorem muw_mass {a : ℕ → ℝ}
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i))
    (n : ℕ) : hausMu a n Set.univ = (a 0).toNNReal := by
  show (∑ k ∈ Finset.range (n + 1), (hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)) Set.univ = (a 0).toNNReal
  rw [Measure.finsetSum_apply]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)) Set.univ
        = ((hausW a n k).toNNReal : ℝ≥0∞) := by
    intro k _
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.smul_one]
  rw [Finset.sum_congr rfl hterm]
  have hcoe : ∀ x : ℝ, ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := fun x => rfl
  simp only [hcoe]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun k hk => hausW_nonneg ha n k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))), hausW_mass ha n]

theorem muw_integral {a : ℕ → ℝ}
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i))
    (n j : ℕ) :
    ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(hausMu a n)
      = ∑ k ∈ Finset.range (n + 1), hausW a n k * ((k : ℝ) / n) ^ j := by
  have hrestr : (hausMu a n).restrict (Set.Icc 0 1) = hausMu a n :=
    Measure.restrict_eq_self_of_ae_mem (μ := hausMu a n) (s := Set.Icc 0 1) (by
      rw [MeasureTheory.ae_iff]
      exact muw_support n)
  have hint : ∀ k ∈ Finset.range (n + 1), Integrable (fun u : ℝ => u ^ j)
      ((hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)) := by
    intro k _
    exact (integrable_dirac (f := fun u : ℝ => u ^ j) (a := (k : ℝ) / n) (by simp)).smul_measure_nnreal
  show ∫ u, u ^ j ∂((hausMu a n).restrict (Set.Icc 0 1)) = _
  rw [hrestr]
  show ∫ u, u ^ j ∂(∑ k ∈ Finset.range (n + 1), (hausW a n k).toNNReal • Measure.dirac ((k : ℝ) / n)) = _
  rw [integral_finsetSum_measure hint]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [← Measure.coe_nnreal_smul, integral_smul_measure, integral_dirac,
    ENNReal.coe_toReal, Real.coe_toNNReal (hausW a n k) (hausW_nonneg ha n k hkn), smul_eq_mul]

theorem hausS_succ {a : ℕ → ℝ}
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i))
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    hausS a n (j + 1) = (n : ℝ) * ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) *
      hausS (fun t => a (t + 1)) (n - 1) m := by
  have hterm : ∀ k' ∈ Finset.range n,
      hausW a n (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ (j + 1)
        = (n : ℝ) * (hausW (fun t => a (t + 1)) (n - 1) k' * ((k' + 1 : ℕ) : ℝ) ^ j) := by
    intro k' hk'
    have hk'n : k' + 1 ≤ n := Finset.mem_range.1 hk'
    have hch : (n.choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ)
        = (n : ℝ) * ((n - 1).choose k' : ℝ) := by
      have h := Nat.choose_mul (n := n) (k := k' + 1) (s := 1) (by omega)
      rw [Nat.choose_one_right, Nat.choose_one_right, Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hshift : hausD (fun t => a (t + 1)) (n - 1 - k') k' = hausD a (n - (k' + 1)) (k' + 1) := by
      rw [hausD_shift, show n - 1 - k' = n - (k' + 1) by omega]
    show (n.choose (k' + 1) : ℝ) * hausD a (n - (k' + 1)) (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ (j + 1)
        = (n : ℝ) * (((n - 1).choose k' : ℝ) * hausD (fun t => a (t + 1)) (n - 1 - k') k'
          * ((k' + 1 : ℕ) : ℝ) ^ j)
    rw [hshift, pow_succ]
    calc (n.choose (k' + 1) : ℝ) * hausD a (n - (k' + 1)) (k' + 1)
          * (((k' + 1 : ℕ) : ℝ) ^ j * ((k' + 1 : ℕ) : ℝ))
        = ((n.choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ))
          * (hausD a (n - (k' + 1)) (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ j) := by ring
      _ = ((n : ℝ) * ((n - 1).choose k' : ℝ))
          * (hausD a (n - (k' + 1)) (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ j) := by rw [hch]
      _ = (n : ℝ) * (((n - 1).choose k' : ℝ) * hausD a (n - (k' + 1)) (k' + 1)
          * ((k' + 1 : ℕ) : ℝ) ^ j) := by ring
  have hS1 : hausS a n (j + 1)
      = ∑ k' ∈ Finset.range n, hausW a n (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ (j + 1) := by
    show (∑ k ∈ Finset.range (n + 1), hausW a n k * (k : ℝ) ^ (j + 1)) = _
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (show j + 1 ≠ 0 by omega), mul_zero, add_zero]
  have hinner : (∑ k' ∈ Finset.range n, hausW (fun t => a (t + 1)) (n - 1) k' * ((k' + 1 : ℕ) : ℝ) ^ j)
      = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * hausS (fun t => a (t + 1)) (n - 1) m := by
    have hexp : ∀ k' : ℕ, ((k' + 1 : ℕ) : ℝ) ^ j
        = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * (k' : ℝ) ^ m := by
      intro k'
      rw [Nat.cast_add, Nat.cast_one, add_pow]
      apply Finset.sum_congr rfl
      intro m _
      rw [one_pow, mul_one]
      exact mul_comm _ _
    calc (∑ k' ∈ Finset.range n, hausW (fun t => a (t + 1)) (n - 1) k' * ((k' + 1 : ℕ) : ℝ) ^ j)
        = ∑ k' ∈ Finset.range n, ∑ m ∈ Finset.range (j + 1),
            hausW (fun t => a (t + 1)) (n - 1) k' * ((j.choose m : ℝ) * (k' : ℝ) ^ m) := by
          apply Finset.sum_congr rfl
          intro k' _
          rw [hexp k', Finset.mul_sum]
      _ = ∑ m ∈ Finset.range (j + 1), ∑ k' ∈ Finset.range n,
            hausW (fun t => a (t + 1)) (n - 1) k' * ((j.choose m : ℝ) * (k' : ℝ) ^ m) :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * hausS (fun t => a (t + 1)) (n - 1) m := by
          apply Finset.sum_congr rfl
          intro m _
          have hrange : Finset.range (n - 1 + 1) = Finset.range n := by rw [Nat.sub_add_cancel hn]
          show (∑ k' ∈ Finset.range n, hausW (fun t => a (t + 1)) (n - 1) k' * ((j.choose m : ℝ) * (k' : ℝ) ^ m))
              = (j.choose m : ℝ) * (∑ k' ∈ Finset.range (n - 1 + 1),
                  hausW (fun t => a (t + 1)) (n - 1) k' * (k' : ℝ) ^ m)
          rw [hrange, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k' _
          ring
  calc hausS a n (j + 1)
      = ∑ k' ∈ Finset.range n, hausW a n (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ (j + 1) := hS1
    _ = ∑ k' ∈ Finset.range n, (n : ℝ) * (hausW (fun t => a (t + 1)) (n - 1) k'
          * ((k' + 1 : ℕ) : ℝ) ^ j) := Finset.sum_congr rfl hterm
    _ = (n : ℝ) * ∑ k' ∈ Finset.range n, hausW (fun t => a (t + 1)) (n - 1) k'
          * ((k' + 1 : ℕ) : ℝ) ^ j := by rw [Finset.mul_sum]
    _ = (n : ℝ) * ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) *
          hausS (fun t => a (t + 1)) (n - 1) m := by rw [hinner]

theorem hausT_aux : ∀ J : ℕ, ∀ m : ℕ, m ≤ J → ∀ a : ℕ → ℝ,
    (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
    Tendsto (fun n : ℕ => hausS a n m / (n : ℝ) ^ m) atTop (𝓝 (a m)) := by
  intro J
  induction J with
  | zero =>
      intro m hm a ha
      have hm0 : m = 0 := by omega
      subst hm0
      have hconst : ∀ n : ℕ, hausS a n 0 / (n : ℝ) ^ 0 = a 0 := by
        intro n
        show (∑ k ∈ Finset.range (n + 1), hausW a n k * (k : ℝ) ^ 0) / (n : ℝ) ^ 0 = a 0
        simp only [pow_zero, mul_one, div_one]
        exact hausW_mass ha n
      simpa only [hconst] using tendsto_const_nhds (x := a 0)
  | succ J ih =>
      intro m hm a ha
      rcases (by omega : m ≤ J ∨ m = J + 1) with hle | heq
      · exact ih m hle a ha
      · subst heq
        -- shifted sequence and its hypothesis
        have ha' : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
            (fun t => a (t + 1)) (k + i) := by
          intro j k
          have hsum : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
              (fun t => a (t + 1)) (k + i))
              = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + 1 + i) := by
            apply Finset.sum_congr rfl
            intro i _
            show (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i + 1)
                = (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + 1 + i)
            rw [show k + i + 1 = k + 1 + i by omega]
          rw [hsum]
          exact ha j (k + 1)
        -- the ratio (n-1)/n tends to 1
        have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [sub_zero] at h1
          refine Filter.Tendsto.congr' ?_ h1
          filter_upwards [eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          rw [Nat.cast_sub hn, Nat.cast_one]
          field_simp
        -- per-term limits
        have hterm : ∀ m ∈ Finset.range (J + 1), Tendsto
            (fun n : ℕ => (J.choose m : ℝ) * (hausS (fun t => a (t + 1)) (n - 1) m
              / ((n - 1 : ℕ) : ℝ) ^ m) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m * (1 / (n : ℝ)) ^ (J - m))
            atTop (𝓝 ((J.choose m : ℝ) * (fun t => a (t + 1)) m * 1 ^ m * 0 ^ (J - m))) := by
          intro m hm
          have hmJ : m ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          have h2 : Tendsto (fun n : ℕ => hausS (fun t => a (t + 1)) (n - 1) m
              / ((n - 1 : ℕ) : ℝ) ^ m) atTop (𝓝 ((fun t => a (t + 1)) m)) :=
            (ih m hmJ (fun t => a (t + 1)) ha').comp
              (tendsto_atTop_atTop.2 (fun b => ⟨b + 1, fun n hn => by omega⟩))
          have h3 : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m) atTop (𝓝 (1 ^ m)) :=
            hratio.pow m
          have h4 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ (J - m)) atTop (𝓝 (0 ^ (J - m))) :=
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (J - m)
          exact ((tendsto_const_nhds.mul h2).mul h3).mul h4
        have hsumlim : (∑ m ∈ Finset.range (J + 1), (J.choose m : ℝ) * (fun t => a (t + 1)) m
            * 1 ^ m * 0 ^ (J - m)) = a (J + 1) := by
          refine (Finset.sum_eq_single J ?_ ?_).trans ?_
          · intro m hm hmJ
            have hmJ' : m ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
            rw [zero_pow (by omega : J - m ≠ 0)]
            ring
          · intro h
            exact absurd (Finset.mem_range.2 (Nat.lt_succ_self J)) h
          · show (J.choose J : ℝ) * a (J + 1) * 1 ^ J * 0 ^ (J - J) = a (J + 1)
            simp [Nat.choose_self]
        have hlim := tendsto_finsetSum (Finset.range (J + 1)) hterm
        rw [hsumlim] at hlim
        -- the algebraic identity, valid for n ≥ 2
        have hT_id : ∀ n : ℕ, 2 ≤ n → hausS a n (J + 1) / (n : ℝ) ^ (J + 1)
            = ∑ m ∈ Finset.range (J + 1), (J.choose m : ℝ) * (hausS (fun t => a (t + 1)) (n - 1) m
              / ((n - 1 : ℕ) : ℝ) ^ m) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m * (1 / (n : ℝ)) ^ (J - m) := by
          intro n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hnm1 : (n : ℝ) - 1 ≠ 0 := by
            have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h3 : (1 : ℝ) < (n : ℝ) := by linarith
            exact sub_ne_zero_of_ne (ne_of_gt h3)
          rw [hausS_succ ha (by omega : 1 ≤ n) J, pow_succ', mul_div_mul_left _ _ hn0, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro m hm
          have hmJ : m ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          have hJ : (n : ℝ) ^ J = (n : ℝ) ^ m * (n : ℝ) ^ (J - m) := by
            rw [← pow_add, Nat.add_sub_cancel' hmJ]
          rw [hcast, hJ, div_pow, div_pow, one_pow (J - m),
            mul_assoc ((J.choose m : ℝ)) (hausS (fun t => a (t + 1)) (n - 1) m
              / ((n : ℝ) - 1) ^ m) (((n : ℝ) - 1) ^ m / (n : ℝ) ^ m),
            div_mul_div_cancel₀ (pow_ne_zero m hnm1),
            ← mul_div_assoc ((J.choose m : ℝ)) (hausS (fun t => a (t + 1)) (n - 1) m)
              ((n : ℝ) ^ m),
            div_mul_div_comm ((J.choose m : ℝ) * hausS (fun t => a (t + 1)) (n - 1) m)
              ((n : ℝ) ^ m) 1 ((n : ℝ) ^ (J - m)),
            mul_one ((J.choose m : ℝ) * hausS (fun t => a (t + 1)) (n - 1) m)]
        exact Filter.Tendsto.congr' (eventually_atTop.2 ⟨2, fun n hn => (hT_id n hn).symm⟩) hlim

theorem hausT_tendsto (j : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) :
    Tendsto (fun n : ℕ => hausS a n j / (n : ℝ) ^ j) atTop (𝓝 (a j)) :=
  hausT_aux j j (le_refl j) a ha

theorem muw_moment_tendsto {a : ℕ → ℝ}
    (ha : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i))
    (j : ℕ) :
    Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(hausMu a n)) atTop (𝓝 (a j)) := by
  apply Filter.Tendsto.congr' _ (hausT_tendsto j a ha)
  filter_upwards [eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n _
  rw [muw_integral ha n j]
  show (∑ k ∈ Finset.range (n + 1), hausW a n k * (k : ℝ) ^ j) / (n : ℝ) ^ j
      = ∑ k ∈ Finset.range (n + 1), hausW a n k * ((k : ℝ) / n) ^ j
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow, mul_div_assoc]

theorem solution :
  ∀ a : ℕ → ℝ,
    (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
    (∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))).toNNReal •
        Measure.dirac ((k : ℝ) / n)) (Set.Icc 0 1)ᶜ = 0) ∧
    (∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))).toNNReal •
        Measure.dirac ((k : ℝ) / n)) Set.univ = (a 0).toNNReal) ∧
    ∀ j : ℕ, Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂
        (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))).toNNReal •
        Measure.dirac ((k : ℝ) / n))) atTop (𝓝 (a j)) := by
  intro a ha
  refine ⟨fun n => ?_, fun n => ?_, fun j => ?_⟩
  · show hausMu a n (Set.Icc 0 1)ᶜ = 0
    exact muw_support n
  · show hausMu a n Set.univ = (a 0).toNNReal
    exact muw_mass ha n
  · show Tendsto (fun n : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(hausMu a n)) atTop (𝓝 (a j))
    exact muw_moment_tendsto ha j
