-- Prove2me | solution 1 for BOLDSelect.Balance.root_increment_lil_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:26:26.303706+00:00
-- url     : https://prove2.me/submissions/12444c90-148f-4a5b-98a1-c0594fd51a06

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_e5.hex_ed.Thm_BOLDSelect_Balance_root_stability_gaussian
import Theorems.hex_69.hex_d6.Thm_BOLDSelect_Balance_sampleMean_lil_gaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma l2_exp2 : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma l2_loglog (n : ℕ) (hn : 8 ≤ n) :
    Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log (2 * n)) ≤ 2 * Real.log (Real.log n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact l2_exp2.trans hn'
  have h1 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn
  refine ⟨h1, ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h3 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc Real.log (Real.log (2 * n)) ≤ Real.log (2 * Real.log n) := Real.log_le_log h3 h2
    _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 2 * Real.log (Real.log n) := by linarith

lemma l2_cmp (sv c : ℝ) (hsv : 0 ≤ sv) (hc : 0 < c) (n N : ℕ) (hn : 8 ≤ n)
    (h1 : c * n ≤ N) (h2 : N ≤ 2 * n) :
    Real.sqrt (2 * sv * Real.log (Real.log N) / N) ≤
      Real.sqrt (4 * sv / c) * Real.sqrt (Real.log (Real.log n) / n) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hn' : (0 : ℝ) < n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hL0, hL2⟩ := l2_loglog n hn
  have hLn : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
  rcases le_or_gt (Real.log (Real.log N)) 0 with hLN | hLN
  · have : 2 * sv * Real.log (Real.log N) / N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hLN) hN.le
    exact this.trans (by positivity)
  · have hlogN : 0 < Real.log N := by
      rcases (Real.log_natCast_nonneg N).lt_or_eq with h | h
      · exact h
      · rw [← h, Real.log_zero] at hLN; exact absurd hLN (lt_irrefl 0)
    have hmono : Real.log (Real.log N) ≤ Real.log (Real.log (2 * n)) := by
      apply Real.log_le_log hlogN
      exact Real.log_le_log hN (by exact_mod_cast h2)
    have hLN2 : Real.log (Real.log N) ≤ 2 * Real.log (Real.log n) := hmono.trans hL2
    rw [div_le_iff₀ hN]
    calc 2 * sv * Real.log (Real.log N) ≤ 2 * sv * (2 * Real.log (Real.log n)) := by
          apply mul_le_mul_of_nonneg_left hLN2; positivity
      _ = 4 * sv / c * (Real.log (Real.log n) / n) * (c * n) := by field_simp; ring
      _ ≤ 4 * sv / c * (Real.log (Real.log n) / n) * N := by
          apply mul_le_mul_of_nonneg_left h1; positivity

lemma l2_count_le_add {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t n : ℕ) (h : t ≤ n) :
    sampleCount xs n z ≤ sampleCount xs t z + (n - t) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsucc : sampleCount xs (n + 1) z = sampleCount xs n z + if xs n = z then 1 else 0 := by
      unfold sampleCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hsucc]
    split_ifs <;> omega

lemma l2_count_mono {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma l2_count_le_self {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (n : ℕ) :
    sampleCount xs n z ≤ n := by
  unfold sampleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma l2_frac (a1 a2 b1 b2 px py m cn : ℝ) (hpx : 0 < px) (hpy : 0 < py) (hcn : 0 < cn)
    (ha1 : a1 ≤ m) (ha2 : a2 ≤ m) (hb1 : cn ≤ b1) (hb2 : cn ≤ b2) (hm : 0 ≤ m) :
    (a1 / px + a2 / py) / (b1 / px + b2 / py) ≤ m / cn := by
  have hden : 0 < b1 / px + b2 / py := by
    have : 0 < b1 := lt_of_lt_of_le hcn hb1
    have : 0 < b2 := lt_of_lt_of_le hcn hb2
    positivity
  rw [div_le_div_iff₀ hden hcn]
  have ux : 0 < 1 / px := by positivity
  have uy : 0 < 1 / py := by positivity
  have e1 : a1 / px = a1 * (1 / px) := by ring
  have e2 : a2 / py = a2 * (1 / py) := by ring
  have e3 : b1 / px = b1 * (1 / px) := by ring
  have e4 : b2 / py = b2 * (1 / py) := by ring
  rw [e1, e2, e3, e4]
  have f1 : a1 * (1 / px) * cn ≤ m * (1 / px) * cn :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha1 ux.le) hcn.le
  have f2 : a2 * (1 / py) * cn ≤ m * (1 / py) * cn :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 uy.le) hcn.le
  have f3 : m * (cn * (1 / px)) ≤ m * (b1 * (1 / px)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb1 ux.le) hm
  have f4 : m * (cn * (1 / py)) ≤ m * (b2 * (1 / py)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb2 uy.le) hm
  nlinarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Fin M → ℝ) (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (x y : Fin M) (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) →
      c * n ≤ sampleCount xs n x → c * n ≤ sampleCount xs n y →
      |root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y -
        root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by
  classical
  set S : ℝ := (s x : ℝ) + s y with hS
  set A : ℝ := 2 * Real.sqrt (4 * S / c) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * A + K / c * (|μ x - μ y| + 2 * A), ?_⟩
  have hlil : ∀ᵐ ω ∂P, ∀ z, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, W z j ω) / k - μ z|
        ≤ (1 + 1) * Real.sqrt (2 * s z * Real.log (Real.log k) / k) := by
    rw [ae_all_iff]; intro z
    have hinj : Function.Injective (fun k : ℕ => (z, k)) := fun a b h => by simpa using h
    exact sampleMean_lil_gaussian P (μ z) (s z) (pos_iff_ne_zero.2 (hs z)) (W z) (hW.meas z)
      (iIndepFun.precomp (f := fun p : Fin M × ℕ => W p.1 p.2) (g := fun k : ℕ => (z, k)) hinj hW.indep) (fun k => (hW.law z k).trans (hFam z (μ z))) 1 one_pos
  have hB1 : ∀ᶠ n : ℕ in atTop, K * Real.sqrt (n * Real.log (Real.log n)) ≤ n := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / (K ^ 2 + 1)) (by positivity)
    have h' := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [h', eventually_ge_atTop 8] with n hn hn8
    have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_pos hlogpos, abs_of_pos (by linarith : (0 : ℝ) < n)] at hn
    have hL0 := (l2_loglog n hn8).1
    have hL : 0 ≤ Real.log (Real.log n) := le_trans (Real.log_nonneg (by norm_num)) hL0
    have hLlog : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlogpos; linarith
    have hK2 : K ^ 2 * Real.log (Real.log n) ≤ n := by
      have h1 : K ^ 2 * Real.log (Real.log n) ≤ K ^ 2 * (1 / (K ^ 2 + 1) * n) :=
        mul_le_mul_of_nonneg_left (hLlog.trans hn) (sq_nonneg K)
      have h2 : K ^ 2 * (1 / (K ^ 2 + 1) * n) ≤ n := by
        rw [show K ^ 2 * (1 / (K ^ 2 + 1) * n) = (K ^ 2 / (K ^ 2 + 1)) * n by ring]
        apply mul_le_of_le_one_left (by linarith)
        rw [div_le_one (by positivity)]; linarith
      linarith
    calc K * Real.sqrt (n * Real.log (Real.log n))
        = Real.sqrt (K ^ 2 * (n * Real.log (Real.log n))) := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
      _ ≤ Real.sqrt ((n : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : 0 ≤ (n : ℝ) := by linarith
          nlinarith
      _ = n := Real.sqrt_sq (by linarith)
  filter_upwards [hlil] with ω hω xs
  obtain ⟨kx, hkx⟩ := eventually_atTop.1 (hω x)
  obtain ⟨ky, hky⟩ := eventually_atTop.1 (hω y)
  have hcn : ∀ᶠ n : ℕ in atTop, ((max kx ky : ℕ) : ℝ) ≤ c * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop _
  filter_upwards [hB1, hcn, eventually_ge_atTop 8] with n hB hcn hn8 m hm hNx hNy
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith
  have hcnpos : 0 < c * n := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn : m ≤ n := by exact_mod_cast hm.trans hB
  set L := Real.log (Real.log n) with hLdef
  set R := Real.sqrt (L / n) with hRdef
  have hL0 : 0 ≤ L := le_trans (Real.log_nonneg (by norm_num)) (l2_loglog n hn8).1
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : R ≤ 1 := by
    rw [hRdef, Real.sqrt_le_one]
    rw [div_le_one hnpos]
    have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hlogpos
    have h2 := Real.log_le_sub_one_of_pos hnpos
    linarith
  -- LIL bound for the sample mean of `z ∈ {x, y}` at any time `t ∈ [n, n + m]`
  have key : ∀ z, (z = x ∨ z = y) → ∀ t, n ≤ t → t ≤ n + m →
      |sampleMean θ0 (fun z k => W z k ω) xs t z - μ z| ≤ A * R := by
    intro z hz t ht1 ht2
    have hcz : c * n ≤ sampleCount xs t z := by
      have hmono : (sampleCount xs n z : ℝ) ≤ sampleCount xs t z := by
        exact_mod_cast l2_count_mono xs z ht1
      rcases hz with rfl | rfl
      · exact hNx.trans hmono
      · exact hNy.trans hmono
    have hN2 : sampleCount xs t z ≤ 2 * n := (l2_count_le_self xs z t).trans (by omega)
    have hNpos : (0 : ℝ) < sampleCount xs t z := lt_of_lt_of_le hcnpos hcz
    have hN0 : sampleCount xs t z ≠ 0 := by
      intro h; rw [h] at hNpos; simp at hNpos
    have hbound : |(∑ j ∈ Finset.range (sampleCount xs t z), W z j ω) / (sampleCount xs t z : ℝ)
        - μ z| ≤ (1 + 1) * Real.sqrt (2 * s z * Real.log (Real.log (sampleCount xs t z))
          / (sampleCount xs t z : ℝ)) := by
      have hge : ((max kx ky : ℕ) : ℝ) ≤ sampleCount xs t z := hcn.trans hcz
      have hge' : max kx ky ≤ sampleCount xs t z := by exact_mod_cast hge
      rcases hz with rfl | rfl
      · exact hkx _ ((le_max_left _ _).trans hge')
      · exact hky _ ((le_max_right _ _).trans hge')
    have hsz : (s z : ℝ) ≤ S := by
      rcases hz with rfl | rfl
      · have := (s y).coe_nonneg; linarith
      · have := (s x).coe_nonneg; linarith
    rw [sampleMean, if_neg hN0]
    refine hbound.trans ?_
    have h1 := l2_cmp (s z) c (s z).coe_nonneg hc n (sampleCount xs t z) hn8 hcz hN2
    have h2 : Real.sqrt (4 * (s z : ℝ) / c) ≤ Real.sqrt (4 * S / c) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    rw [hA]
    calc (1 + 1) * Real.sqrt (2 * s z * Real.log (Real.log (sampleCount xs t z))
          / (sampleCount xs t z : ℝ))
        ≤ 2 * (Real.sqrt (4 * (s z : ℝ) / c) * R) := by
          rw [one_add_one_eq_two]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (Real.sqrt (4 * S / c) * R) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hR0) (by norm_num)
      _ = 2 * Real.sqrt (4 * S / c) * R := by ring
  have hxn : 0 < sampleCount xs n x := by
    have : (0 : ℝ) < sampleCount xs n x := lt_of_lt_of_le hcnpos hNx
    exact_mod_cast this
  have hyn : 0 < sampleCount xs n y := by
    have : (0 : ℝ) < sampleCount xs n y := lt_of_lt_of_le hcnpos hNy
    exact_mod_cast this
  have hstab := root_stability_gaussian Fam s hs hFam (sampleCount xs n) (sampleCount xs (n + m))
    (sampleMean θ0 (fun z k => W z k ω) xs n) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y
    hxn hyn (l2_count_mono xs x (by omega)) (l2_count_mono xs y (by omega))
  set θ := sampleMean θ0 (fun z k => W z k ω) xs n with hθ
  set θ' := sampleMean θ0 (fun z k => W z k ω) xs (n + m) with hθ'
  have kxn := key x (Or.inl rfl) n le_rfl (by omega)
  have kyn := key y (Or.inr rfl) n le_rfl (by omega)
  have kxm := key x (Or.inl rfl) (n + m) (by omega) le_rfl
  have kym := key y (Or.inr rfl) (n + m) (by omega) le_rfl
  have hmax : max |θ' x - θ x| |θ' y - θ y| ≤ 2 * A * R := by
    apply max_le
    · calc |θ' x - θ x| ≤ |θ' x - μ x| + |θ x - μ x| := by
            have := abs_sub_le (θ' x) (μ x) (θ x); rw [abs_sub_comm (μ x)] at this; exact this
        _ ≤ 2 * A * R := by linarith
    · calc |θ' y - θ y| ≤ |θ' y - μ y| + |θ y - μ y| := by
            have := abs_sub_le (θ' y) (μ y) (θ y); rw [abs_sub_comm (μ y)] at this; exact this
        _ ≤ 2 * A * R := by linarith
  have hsx : (0 : ℝ) < s x := by
    have := pos_iff_ne_zero.2 (hs x); exact_mod_cast this
  have hsy : (0 : ℝ) < s y := by
    have := pos_iff_ne_zero.2 (hs y); exact_mod_cast this
  have hdx : ((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) ≤ m := by
    have := l2_count_le_add xs x n (n + m) (by omega)
    have h' : (sampleCount xs (n + m) x : ℝ) ≤ sampleCount xs n x + m := by
      exact_mod_cast (show sampleCount xs (n + m) x ≤ sampleCount xs n x + m by omega)
    linarith
  have hdy : ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y) ≤ m := by
    have h' : (sampleCount xs (n + m) y : ℝ) ≤ sampleCount xs n y + m := by
      have := l2_count_le_add xs y n (n + m) (by omega)
      exact_mod_cast (show sampleCount xs (n + m) y ≤ sampleCount xs n y + m by omega)
    linarith
  have hdx0 : 0 ≤ ((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) := by
    have : (sampleCount xs n x : ℝ) ≤ sampleCount xs (n + m) x := by
      exact_mod_cast l2_count_mono xs x (by omega)
    linarith
  have hdy0 : 0 ≤ ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y) := by
    have : (sampleCount xs n y : ℝ) ≤ sampleCount xs (n + m) y := by
      exact_mod_cast l2_count_mono xs y (by omega)
    linarith
  set F := (((sampleCount xs (n + m) x : ℝ) - sampleCount xs n x) / s x +
      ((sampleCount xs (n + m) y : ℝ) - sampleCount xs n y) / s y) /
      ((sampleCount xs n x : ℝ) / s x + (sampleCount xs n y : ℝ) / s y) with hF
  have hF0 : 0 ≤ F := by
    rw [hF]
    have : (0 : ℝ) < sampleCount xs n x := by exact_mod_cast hxn
    positivity
  have hFle : F ≤ K / c * R := by
    have h1 : F ≤ m / (c * n) := l2_frac _ _ _ _ _ _ _ _ hsx hsy hcnpos hdx hdy hNx hNy hm0
    have h2 : (m : ℝ) / (c * n) ≤ K * Real.sqrt (n * L) / (c * n) :=
      div_le_div_of_nonneg_right hm hcnpos.le
    have h3 : Real.sqrt (n * L) = n * R := by
      rw [hRdef, show (n : ℝ) * L = (n : ℝ) ^ 2 * (L / n) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
    rw [h3] at h2
    have h4 : K * (n * R) / (c * n) = K / c * R := by field_simp
    linarith
  have hθxy : |θ x - θ y| ≤ |μ x - μ y| + 2 * A := by
    have e : θ x - θ y = (θ x - μ x) + (μ x - μ y) - (θ y - μ y) := by ring
    rw [e]
    have := abs_sub (θ x - μ x + (μ x - μ y)) (θ y - μ y)
    have := abs_add_le (θ x - μ x) (μ x - μ y)
    have hAR : A * R ≤ A := mul_le_of_le_one_right hA0 hR1
    linarith
  calc |root Fam (sampleCount xs (n + m)) θ' x y - root Fam (sampleCount xs n) θ x y|
      ≤ max |θ' x - θ x| |θ' y - θ y| + F * |θ x - θ y| := hstab
    _ ≤ 2 * A * R + K / c * R * (|μ x - μ y| + 2 * A) := by
        apply add_le_add hmax
        exact mul_le_mul hFle hθxy (abs_nonneg _) (by positivity)
    _ = (2 * A + K / c * (|μ x - μ y| + 2 * A)) * R := by ring


