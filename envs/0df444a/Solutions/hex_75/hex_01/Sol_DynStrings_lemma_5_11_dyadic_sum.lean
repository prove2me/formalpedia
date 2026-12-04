-- Prove2me | solution 1 for DynStrings.lemma_5_11_dyadic_sum
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:19:23.10832+00:00
-- url     : https://prove2.me/submissions/64db285e-7c11-41c7-b581-797cb6bf3c8f

import Definitions.hex_b3.hex_15.Def_DynStrings_Novelty

open DynStrings

private theorem member_subs {α : Type} [DecidableEq α] {m : ℕ}
    {S W : List α} (h : W ∈ subs m S) :
    ∃ i, i + m ≤ S.length ∧ W = (S.drop i).take m := by
  simp only [subs, List.mem_toFinset, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, by simp [frag]⟩

private theorem sigma_eq_card {α : Type} [DecidableEq α] (S : List α) :
    sigma S = S.toFinset.card := by
  have hset : subs 1 S = S.toFinset.image (fun a => [a]) := by
    ext W
    constructor
    · intro hW
      obtain ⟨i, hi, rfl⟩ := member_subs hW
      have hi' : i < S.length := by omega
      rw [List.take_one_drop_eq_of_lt_length hi']
      exact Finset.mem_image.mpr ⟨S[i], List.mem_toFinset.mpr (List.getElem_mem hi'), rfl⟩
    · intro hW
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      simp only [subs, List.mem_toFinset, List.mem_map, List.mem_range]
      refine ⟨i, by omega, ?_⟩
      simpa [frag, List.take_one_drop_eq_of_lt_length hi] using congrArg (fun a => [a]) heq
  rw [sigma, dsub, hset]
  exact Finset.card_image_of_injective _ (by intro a b h; simpa using h)

private theorem dsub_le_alphabet_pow {α : Type} [DecidableEq α] (S : List α) (m : ℕ) :
    dsub m S ≤ sigma S ^ m := by
  classical
  have hlength (W : ↥(subs m S)) : W.val.length = m := by
    obtain ⟨i, hi, heq⟩ := member_subs W.property
    rw [heq, List.length_take_of_le]
    simpa using (show m ≤ S.length - i by omega)
  let encode (W : ↥(subs m S)) (j : Fin m) : ↥S.toFinset :=
    ⟨W.val[j.val]'(by rw [hlength]; exact j.isLt), by
      have hmem : W.val[j.val]'(by rw [hlength]; exact j.isLt) ∈ W.val :=
        List.getElem_mem _
      have hsubset (a : α) (ha : a ∈ W.val) : a ∈ S := by
        obtain ⟨i, _, heq⟩ := member_subs W.property
        rw [heq] at ha
        exact List.mem_of_mem_drop (List.mem_of_mem_take ha)
      exact List.mem_toFinset.mpr (hsubset _ hmem)⟩
  have hinj : Function.Injective encode := by
    intro U V h
    apply Subtype.ext
    apply List.ext_getElem ((hlength U).trans (hlength V).symm)
    intro j hj _
    let k : Fin m := ⟨j, (hlength U) ▸ hj⟩
    exact congrArg Subtype.val (congrFun h k)
  simpa only [dsub, sigma_eq_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective encode hinj

private theorem dsub_le_length {α : Type} [DecidableEq α] (S : List α) {m : ℕ}
    (hm : 0 < m) : dsub m S ≤ S.length := by
  have h := List.toFinset_card_le ((List.range (S.length + 1 - m)).map
    fun i => frag S i (i + m))
  simp only [List.length_map, List.length_range] at h
  exact h.trans (by omega)

private theorem dsub_eq_zero {α : Type} [DecidableEq α] {S : List α} {m : ℕ}
    (hm : S.length < m) : dsub m S = 0 := by
  have h : S.length + 1 - m = 0 := by omega
  simp [dsub, subs, h]

private theorem sigma_le_delta {α : Type} [DecidableEq α] (S : List α) :
    (sigma S : ℝ) ≤ delta S := by
  have h := Finset.le_sup' (s := Finset.Icc 1 (max 1 S.length))
    (fun m => (dsub m S : ℝ) / m)
    (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  simpa [sigma, delta, maxRatio] using h

private theorem ratio_le_delta {α : Type} [DecidableEq α] (S : List α) {m : ℕ}
    (hm : 0 < m) : (dsub m S : ℝ) / m ≤ delta S := by
  by_cases h : m ≤ S.length
  · exact Finset.le_sup' (fun i => (dsub i S : ℝ) / i)
      (Finset.mem_Icc.mpr ⟨hm, h.trans (le_max_right _ _)⟩)
  · rw [dsub_eq_zero (Nat.lt_of_not_ge h), Nat.cast_zero, zero_div]
    exact (Nat.cast_nonneg _).trans (sigma_le_delta S)

private noncomputable def logTwo (x : ℝ) : ℝ := Real.logb 2 x

private theorem logTwo_le_logTwo {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logTwo x ≤ logTwo y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

private theorem logTwo_le {x : ℝ} (hx : 0 < x) : logTwo x ≤ 2 * x := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply (div_le_iff₀ (show 0 < Real.log 2 by linarith)).2
  calc
    Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
    _ ≤ x := by linarith
    _ = 2 * x * (1 / 2) := by ring
    _ ≤ 2 * x * Real.log 2 := by gcongr

private theorem one_le_lg (x : ℝ) : 1 ≤ lg x := by
  have h := logTwo_le_logTwo (by norm_num : (0 : ℝ) < 2) (le_max_left 2 x)
  simpa [logTwo, lg, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

private theorem one_le_logTwo {x : ℝ} (h : 2 ≤ x) : 1 ≤ logTwo x := by
  simpa [logTwo, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
    logTwo_le_logTwo (by norm_num : (0 : ℝ) < 2) h

private theorem le_pow_ceil_logTwo {x : ℝ} (hx : 0 < x) :
    x ≤ (2 : ℝ) ^ ⌈logTwo x⌉₊ := by
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow (by norm_num) hx).1 (Nat.le_ceil _)

private theorem pow_lt_of_lt_ceil_logTwo {x : ℝ} (hx : 0 < x) {p : ℕ}
    (hp : p < ⌈logTwo x⌉₊) : (2 : ℝ) ^ p < x := by
  rw [← Real.rpow_natCast]
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) hx).1 (Nat.lt_ceil.1 hp)

private theorem dyadic_geom (n : ℕ) : (∑ p ∈ Finset.range n, (1 : ℝ) / 2 ^ p) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have heq : (∑ p ∈ Finset.range n, (1 : ℝ) / 2 ^ (p + 1)) =
        (1 / 2 : ℝ) * ∑ p ∈ Finset.range n, (1 : ℝ) / 2 ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_succ]
      ring
    rw [heq, pow_zero, div_one]
    linarith

private theorem dyadic_geomFrom (v : ℝ) (hv : 0 ≤ v) (cut count : ℕ) :
    (∑ p ∈ Finset.range count, v / (2 : ℝ) ^ (cut + p)) ≤ 2 * (v / 2 ^ cut) := by
  calc
    _ = (v / 2 ^ cut) * ∑ p ∈ Finset.range count, (1 : ℝ) / 2 ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_add]
      ring
    _ ≤ (v / 2 ^ cut) * 2 := mul_le_mul_of_nonneg_left (dyadic_geom count) (by positivity)
    _ = _ := mul_comm _ _

private theorem lam_decompose {α : Type} [DecidableEq α] (S : List α)
    (hn : 2 ≤ S.length) :
    Lam S 0 = (⌈logTwo S.length⌉₊ : ℝ) + 1 +
      ∑ p ∈ Finset.range (S.length + 1), (dsub (2 ^ p) S : ℝ) / 2 ^ p := by
  have hn' : (2 : ℝ) ≤ S.length := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < S.length := by linarith
  have hlg : lg S.length = logTwo S.length := by
    simp [lg, logTwo, max_eq_right hn']
  unfold Lam
  rw [hlg, Finset.sum_add_distrib]
  simp only [enov, subsColl, Multiset.toFinset_zero, Finset.biUnion_empty, Finset.sdiff_empty,
    dsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  congr 1
  -- The added scales have lengths greater than the entire string.
  apply Finset.sum_subset
  · apply Finset.range_subset_range.mpr
    apply Nat.add_le_add_right
    apply Nat.ceil_le.mpr
    apply (Real.logb_le_iff_le_rpow (by norm_num) hnpos).2
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self.le
  · intro p _ hp
    simp only [Finset.mem_range, not_lt] at hp
    have hp' : logTwo S.length < (p : ℝ) := by
      have hcast : (⌈logTwo S.length⌉₊ : ℝ) < p := by exact_mod_cast (show ⌈logTwo S.length⌉₊ < p by omega)
      exact (Nat.le_ceil _).trans_lt hcast
    have hpow : (S.length : ℝ) < (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num) hnpos).1 hp'
    have hm : S.length < 2 ^ p := by exact_mod_cast hpow
    change (dsub (2 ^ p) S : ℝ) / 2 ^ p = 0
    rw [dsub_eq_zero hm, Nat.cast_zero, zero_div]

private theorem logTwo_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo (x * y) = logTwo x + logTwo y :=
  Real.logb_mul hx.ne' hy.ne'

private theorem logTwo_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo (x / y) = logTwo x - logTwo y :=
  Real.logb_div hx.ne' hy.ne'

private theorem logTwo_eight : logTwo 8 = 3 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num]
  simp [logTwo, Real.logb_pow]

private theorem cutoff_width {A R x : ℝ} (hA : 0 < A) (hR : 0 < R) (hx : 0 < x)
    (hquot : R / A = 2 * x) :
    (↑(max ⌈logTwo A⌉₊ ⌈logTwo R⌉₊ - ⌈logTwo A⌉₊) : ℝ) ≤ 3 * lg x := by
  let a := ⌈logTwo A⌉₊
  let b := ⌈logTwo R⌉₊
  change ((max a b - a : ℕ) : ℝ) ≤ _
  by_cases hba : b ≤ a
  · rw [max_eq_left hba, Nat.sub_self, Nat.cast_zero]
    linarith [one_le_lg x]
  · have hab : a < b := Nat.lt_of_not_ge hba
    have hb : 0 < logTwo R := by
      simpa [b] using (Nat.lt_ceil.mp (show 0 < b by omega))
    have hlog : logTwo R - logTwo A ≤ 1 + lg x := calc
      _ = logTwo (R / A) := (logTwo_div hR hA).symm
      _ = logTwo (2 * x) := by rw [hquot]
      _ ≤ logTwo (2 * max 2 x) :=
        logTwo_le_logTwo (by positivity) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      _ = 1 + lg x := by
        rw [logTwo_mul (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))]
        simp [lg, logTwo]
    rw [max_eq_right hab.le, Nat.cast_sub hab.le]
    change (⌈logTwo R⌉₊ : ℝ) - (⌈logTwo A⌉₊ : ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one hb.le, Nat.le_ceil (logTwo A), one_le_lg x]

private theorem dyadic_large_complexity {α : Type} [DecidableEq α] (S : List α)
    (hn : 2 ≤ S.length) (hσ : 2 ≤ sigma S) (hlarge : (S.length : ℝ) ≤ (delta S) ^ 2)
    (N : ℕ) :
    (∑ p ∈ Finset.range N, (dsub (2 ^ p) S : ℝ) / 2 ^ p) ≤ 7 * Dspace S := by
  let n : ℝ := S.length
  let δ := delta S
  let σ : ℝ := sigma S
  let A := logTwo n / (2 * logTwo σ)
  let R := n / δ
  let x := n * logTwo σ / (δ * logTwo n)
  let a := ⌈logTwo A⌉₊
  let b := max a ⌈logTwo R⌉₊
  let M := max N b
  let f (p : ℕ) := (dsub (2 ^ p) S : ℝ) / (2 : ℝ) ^ p
  have hn₂ : 2 ≤ n := by
    change (2 : ℝ) ≤ (S.length : ℝ)
    exact_mod_cast hn
  have hσ₂ : 2 ≤ σ := by
    change (2 : ℝ) ≤ (sigma S : ℝ)
    exact_mod_cast hσ
  have hnpos : 0 < n := by linarith
  have hσpos : 0 < σ := by linarith
  have hLn := one_le_logTwo hn₂
  have hLσ := one_le_logTwo hσ₂
  have hLnpos : 0 < logTwo n := by linarith
  have hLσpos : 0 < logTwo σ := by linarith
  have hδpos : 0 < δ := hσpos.trans_le (sigma_le_delta S)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hab : a ≤ b := le_max_left _ _
  have hbM : b ≤ M := le_max_right _ _
  -- Below the first cutoff, the alphabet bound keeps every count at most δ.
  have hhead (p : ℕ) (hp : p < a) : f p ≤ δ / 2 ^ p := by
    have hpA : (2 : ℝ) ^ p < A := pow_lt_of_lt_ceil_logTwo hA hp
    have hlog := (lt_div_iff₀ (show 0 < 2 * logTwo σ by positivity)).mp hpA
    have hbound : (σ ^ (2 ^ p : ℕ)) ^ (2 : ℕ) ≤ n := by
      apply (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) hnpos).1
      simp only [Real.logb_pow, Nat.cast_ofNat, Nat.cast_pow]
      change 2 * (2 ^ p * logTwo σ) ≤ logTwo n
      nlinarith only [hlog]
    have hpow : σ ^ (2 ^ p : ℕ) ≤ δ :=
      (sq_le_sq₀ (by positivity) hδpos.le).1 (hbound.trans hlarge)
    exact div_le_div_of_nonneg_right
      ((show (dsub (2 ^ p) S : ℝ) ≤ σ ^ (2 ^ p : ℕ) by
        change (dsub (2 ^ p) S : ℝ) ≤ (sigma S : ℝ) ^ (2 ^ p : ℕ)
        exact_mod_cast dsub_le_alphabet_pow S (2 ^ p)).trans hpow) (by positivity)
  have hheadSum : (∑ p ∈ Finset.range a, f p) ≤ 2 * δ := calc
    _ ≤ ∑ p ∈ Finset.range a, δ / (2 : ℝ) ^ p :=
      Finset.sum_le_sum fun p hp => hhead p (Finset.mem_range.mp hp)
    _ ≤ _ := by simpa using dyadic_geomFrom δ hδpos.le 0 a
  have hratio (p : ℕ) : f p ≤ δ := by
    simpa only [f, Nat.cast_pow, Nat.cast_ofNat] using
      ratio_le_delta S (m := 2 ^ p) (by positivity)
  have hquot : R / A = 2 * x := by
    dsimp [R, A, x]
    field_simp
  have hwidth : ((b - a : ℕ) : ℝ) ≤ 3 * lg x := cutoff_width hA hR hx hquot
  have hmidSum : (∑ p ∈ Finset.range (b - a), f (a + p)) ≤ (3 * lg x) * δ := calc
    _ ≤ ∑ _p ∈ Finset.range (b - a), δ := Finset.sum_le_sum fun p _ => hratio (a + p)
    _ = ((b - a : ℕ) : ℝ) * δ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hwidth hδpos.le
  have htailSum : (∑ p ∈ Finset.range (M - b), f (b + p)) ≤ 2 * δ := calc
    _ ≤ ∑ p ∈ Finset.range (M - b), n / (2 : ℝ) ^ (b + p) := by
      apply Finset.sum_le_sum
      intro p _
      apply div_le_div_of_nonneg_right _ (by positivity)
      change (dsub (2 ^ (b + p)) S : ℝ) ≤ (S.length : ℝ)
      exact_mod_cast dsub_le_length S (m := 2 ^ (b + p)) (by positivity)
    _ ≤ 2 * (n / 2 ^ b) := dyadic_geomFrom n hnpos.le b _
    _ ≤ 2 * δ := by
      have hpow : R ≤ (2 : ℝ) ^ b :=
        (le_pow_ceil_logTwo hR).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
      have hdiv : n / (2 : ℝ) ^ b ≤ δ := by
        apply (div_le_iff₀ (by positivity)).2
        rw [mul_comm]
        exact (div_le_iff₀ hδpos).1 hpow
      gcongr
  -- Extend the nonnegative sum past both cutoffs before splitting its range.
  change (∑ p ∈ Finset.range N, f p) ≤ 7 * (δ * lg x)
  calc
    _ ≤ ∑ p ∈ Finset.range M, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left _ _))
        (fun p _ _ => by dsimp [f]; positivity)
    _ = (∑ p ∈ Finset.range a, f p) + (∑ p ∈ Finset.range (b - a), f (a + p)) +
        (∑ p ∈ Finset.range (M - b), f (b + p)) := by
      calc
        _ = (∑ p ∈ Finset.range b, f p) + (∑ p ∈ Finset.range (M - b), f (b + p)) := by
          conv_lhs => rw [show M = b + (M - b) by omega]
          exact Finset.sum_range_add f b (M - b)
        _ = _ := by
          congr 1
          conv_lhs => rw [show b = a + (b - a) by omega]
          exact Finset.sum_range_add f a (b - a)
    _ ≤ 2 * δ + (3 * lg x) * δ + 2 * δ :=
      add_le_add (add_le_add hheadSum hmidSum) htailSum
    _ ≤ _ := by nlinarith only [mul_nonneg hδpos.le (sub_nonneg.mpr (one_le_lg x))]

private theorem log_length_small_complexity {n δ σ : ℝ}
    (hn : 2 ≤ n) (hδpos : 0 < δ) (hσ : 2 ≤ σ) (hsmall : δ ^ 2 ≤ n) :
    logTwo n ≤ 16 * lg (n * logTwo σ / (δ * logTwo n)) := by
  let L := logTwo n
  let x := n * logTwo σ / (δ * L)
  let y := (2 : ℝ) ^ (L / 4)
  have hnpos : 0 < n := by linarith
  have hLpos : 0 < L := zero_lt_one.trans_le (one_le_logTwo hn)
  have hy : 0 < y := by dsimp [y]; positivity
  have hylog : logTwo y = L / 4 := Real.logb_rpow (by norm_num) (by norm_num)
  have hy_pow : y ^ 4 = n := calc
    _ = (2 : ℝ) ^ ((L / 4) * (4 : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact (Real.rpow_natCast y 4).symm
    _ = n := by
      rw [show (L / 4) * (4 : ℝ) = L by ring]
      exact Real.rpow_logb (by norm_num) (by norm_num) hnpos
  have hδy : δ ≤ y ^ 2 := by
    apply (sq_le_sq₀ hδpos.le (by positivity)).1
    calc
      δ ^ 2 ≤ n := hsmall
      _ = y ^ 4 := hy_pow.symm
      _ = (y ^ 2) ^ 2 := by ring
  have hLy : L ≤ 8 * y := by linarith [logTwo_le hy]
  have hyx : y ≤ 8 * x := by
    unfold x
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < δ * L by positivity)).2
    calc
      y * (δ * L) ≤ y * (y ^ 2 * (8 * y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hδy hLy hLpos.le (by positivity)) hy.le
      _ = 8 * n := by rw [← hy_pow]; ring
      _ ≤ 8 * (n * logTwo σ) := by
        have h := mul_le_mul_of_nonneg_left (one_le_logTwo hσ) hnpos.le
        linarith only [h]
  have hlog : L / 4 ≤ 3 + lg x := calc
    _ = logTwo y := hylog.symm
    _ ≤ logTwo (8 * max 2 x) :=
      logTwo_le_logTwo hy (hyx.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    _ = _ := by
      rw [logTwo_mul (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left _ _)), logTwo_eight]
      rfl
  change L ≤ 16 * lg x
  linarith [one_le_lg x]

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α : Type) [DecidableEq α] (S : List α), 2 ≤ S.length → 2 ≤ sigma S →
      |Lam S 0 - Real.logb 2 S.length -
          ∑ p ∈ Finset.range (S.length + 1), (dsub (2 ^ p) S : ℝ) / 2 ^ p| ≤ C₀ ∧
      Lam S 0 ≤ C₀ * Dspace S := by
  refine ⟨40, by norm_num, ?_⟩
  intro α _ S hn hσ
  let n : ℝ := S.length
  let σ : ℝ := sigma S
  let δ := delta S
  let L := logTwo n
  let x := n * logTwo σ / (δ * L)
  have hn₂ : 2 ≤ n := by
    change (2 : ℝ) ≤ (S.length : ℝ)
    exact_mod_cast hn
  have hσ₂ : 2 ≤ σ := by
    change (2 : ℝ) ≤ (sigma S : ℝ)
    exact_mod_cast hσ
  have hδ₂ : 2 ≤ δ := hσ₂.trans (sigma_le_delta S)
  have hδpos : 0 < δ := by linarith
  have hL : 1 ≤ L := one_le_logTwo hn₂
  have hceil_lower : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hceil_upper : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hcount : (⌈L⌉₊ : ℝ) + 1 ≤ L + 2 := by linarith
  have hfloor_lg : 1 ≤ lg x := one_le_lg x
  have hD : δ ≤ Dspace S := by
    change δ ≤ δ * lg x
    simpa using mul_le_mul_of_nonneg_left hfloor_lg hδpos.le
  constructor
  · change |Lam S 0 - L -
        ∑ p ∈ Finset.range (S.length + 1), (dsub (2 ^ p) S : ℝ) / 2 ^ p| ≤ 40
    rw [lam_decompose S hn, abs_le]
    constructor <;> linarith
  · by_cases hlarge : n ≤ δ ^ 2
    · have hlog : L ≤ 4 * δ := calc
        _ ≤ logTwo (δ ^ (2 : ℕ)) := logTwo_le_logTwo (by linarith) hlarge
        _ = 2 * logTwo δ := by simp [logTwo, Real.logb_pow]
        _ ≤ _ := by linarith [logTwo_le hδpos]
      have hsum := dyadic_large_complexity S hn hσ hlarge (S.length + 1)
      rw [lam_decompose S hn]
      change (⌈L⌉₊ : ℝ) + 1 + _ ≤ _
      linarith only [hcount, hlog, hsum, hδ₂, hD]
    · have hlog : L ≤ 16 * lg x :=
        log_length_small_complexity hn₂ hδpos hσ₂ (le_of_lt (lt_of_not_ge hlarge))
      have hlg : lg S.length = L := by simp [lg, logTwo, L, n, max_eq_right hn₂]
      have hncount : (⌈L⌉₊ : ℝ) + 1 ≤ 18 * lg x := by linarith
      have hsum : Lam S 0 ≤ ((⌈L⌉₊ : ℝ) + 1) * (1 + δ) := by
        unfold Lam
        rw [hlg]
        calc
          _ ≤ ∑ _p ∈ Finset.range (⌈L⌉₊ + 1), (1 + δ) := by
            apply Finset.sum_le_sum
            intro p _
            have hr := ratio_le_delta S (m := 2 ^ p) (by positivity)
            simp only [enov, subsColl, Multiset.toFinset_zero, Finset.biUnion_empty,
              Finset.sdiff_empty]
            apply add_le_add_right
            simpa only [dsub, Nat.cast_pow, Nat.cast_ofNat] using hr
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      calc
        Lam S 0 ≤ ((⌈L⌉₊ : ℝ) + 1) * (1 + δ) := hsum
        _ ≤ (18 * lg x) * (2 * δ) :=
          mul_le_mul hncount (by linarith) (by positivity) (by positivity)
        _ ≤ 40 * Dspace S := by
          change _ ≤ 40 * (δ * lg x)
          nlinarith only [mul_nonneg hδpos.le (zero_le_one.trans hfloor_lg)]
