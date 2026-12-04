-- Prove2me | solution 1 for DynStrings.claim_5_9_level_sums
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T19:39:27.650633+00:00
-- url     : https://prove2.me/submissions/19666943-915e-4b16-bd5b-87d939671a9d

import Definitions.hex_b3.hex_15.Def_DynStrings_Novelty

open DynStrings

private theorem lg_at_least_one (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem kappa_le_twenty (n : ℕ) : (kappa n : ℝ) ≤ 20 * lg n := by
  let b : ℝ := 4 / 3
  let x : ℝ := 4 * max 2 (n : ℝ)
  have hb : 1 < b := by norm_num [b]
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : (2 : ℝ) ≤ max 2 (n : ℝ) := le_max_left _ _
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hcubed : (2 : ℝ) ≤ b ^ (3 : ℕ) := by norm_num [b]
  have hlogs : Real.log 2 ≤ 3 * Real.log b := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hcubed
    simpa [Real.log_pow] using h
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.logb 2 x = 2 + lg n := by
    dsimp [x, lg, Real.logb]
    rw [Real.log_mul (by norm_num) (zero_lt_two.trans_le hmax).ne', hlog4]
    field_simp
  have he : Real.logb b x ≤ 3 * (2 + lg n) := calc
    _ = (Real.log 2 / Real.log b) * Real.logb 2 x := by
      unfold Real.logb
      field_simp
    _ ≤ 3 * (2 + lg n) := by
      rw [hlog2]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlb).2 hlogs)
        (by linarith [lg_at_least_one (n : ℝ)])
  have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg hb hx)
  change ((2 * ⌈Real.logb b x⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  linarith [lg_at_least_one (n : ℝ)]

private theorem ell_next (k : ℕ) : ell (k + 1) = (4 / 3 : ℝ) ^ (k / 2) := by
  unfold ell
  have he : ((((k + 1 + 1) / 2 : ℕ) : ℤ) - 1) = ((k / 2 : ℕ) : ℤ) := by omega
  rw [he, zpow_natCast]

private noncomputable def scaleExponent (m k : ℕ) : ℕ :=
  ⌈Real.logb 2 (50 * (m : ℝ) * ell (k + 1))⌉₊

-- Three steps between odd levels more than double the underlying scale.
private theorem scale_separated {m k l : ℕ} (hm : 1 ≤ m) (hkl : k + 6 ≤ l) :
    scaleExponent m k < scaleExponent m l := by
  let b : ℝ := 4 / 3
  let c : ℝ := 50 * (m : ℝ)
  have hc : 1 ≤ c := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [c]
    linarith
  have hc₀ : 0 ≤ c := by linarith
  have hb : 1 ≤ b := by norm_num [b]
  have hk : (1 : ℝ) ≤ ell (k + 1) := by
    rw [ell_next]
    exact one_le_pow₀ hb
  have hkl' : k / 2 + 3 ≤ l / 2 := by omega
  have hell : 2 * ell (k + 1) ≤ ell (l + 1) := calc
    _ = 2 * b ^ (k / 2) := by rw [ell_next]
    _ ≤ b ^ (3 : ℕ) * b ^ (k / 2) :=
      mul_le_mul_of_nonneg_right (by norm_num [b]) (by positivity)
    _ = b ^ (k / 2 + 3) := by rw [pow_add, mul_comm]
    _ ≤ ell (l + 1) := by rw [ell_next]; exact pow_le_pow_right₀ hb hkl'
  have hx : 1 ≤ c * ell (k + 1) := (by linarith : (1 : ℝ) ≤ c).trans
    (by simpa using mul_le_mul_of_nonneg_left hk hc₀)
  have hx₀ : 0 < c * ell (k + 1) := by linarith
  have hscale : 2 * (c * ell (k + 1)) ≤ c * ell (l + 1) := by
    calc
      _ = c * (2 * ell (k + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hell hc₀
  have hlog : 1 + Real.logb 2 (c * ell (k + 1)) ≤ Real.logb 2 (c * ell (l + 1)) := calc
    _ = Real.logb 2 (2 * (c * ell (k + 1))) := by
      rw [Real.logb_mul (by norm_num) hx₀.ne', Real.logb_self_eq_one (by norm_num)]
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) hscale
  change ⌈Real.logb 2 (c * ell (k + 1))⌉₊ < ⌈Real.logb 2 (c * ell (l + 1))⌉₊
  apply Nat.lt_ceil.mpr
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hx)).trans_le
    (by linarith only [hlog])

private theorem scale_fiber_card {m : ℕ} (hm : 1 ≤ m) (n p : ℕ) :
    ((Kset n).filter (fun k => scaleExponent m k = p)).card ≤ 3 := by
  have h := Finset.card_le_card_of_injOn
    (s := (Kset n).filter (fun k => scaleExponent m k = p)) (t := Finset.range 3)
    (fun k => (k / 2) % 3)
    (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) (by
      intro k hk l hl he
      have hke := (Finset.mem_filter.mp hk).2
      have hle := (Finset.mem_filter.mp hl).2
      have hko := Nat.odd_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have hlo := Nat.odd_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      have hnotkl : ¬ k + 6 ≤ l := by
        intro hkl
        have hs := scale_separated hm hkl
        rw [hke, hle] at hs
        exact (lt_irrefl _ hs)
      have hnotlk : ¬ l + 6 ≤ k := by
        intro hlk
        have hs := scale_separated hm hlk
        rw [hke, hle] at hs
        exact (lt_irrefl _ hs)
      change (k / 2) % 3 = (l / 2) % 3 at he
      have hkDiv := Nat.mod_add_div (k / 2) 3
      have hlDiv := Nat.mod_add_div (l / 2) 3
      omega)
  simpa using h

private theorem card_K_le (n : ℕ) : ((Kset n).card : ℝ) ≤ 10 * lg n := by
  let T := ⌈Real.logb (4 / 3) (4 * max 2 (n : ℝ))⌉₊
  have hkappa : kappa n = 2 * T := rfl
  have h := Finset.card_le_card_of_injOn
    (s := Kset n) (t := Finset.range T) (fun k => k / 2)
    (by
      intro k hk
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      change k / 2 ∈ Finset.range T
      rw [hkappa] at hlt
      exact Finset.mem_range.mpr (by omega))
    (by
      intro k hk l hl hkl
      have hk' := Nat.odd_iff.mp (Finset.mem_filter.mp hk).2
      have hl' := Nat.odd_iff.mp (Finset.mem_filter.mp hl).2
      change k / 2 = l / 2 at hkl
      omega)
  have ht : ((Kset n).card : ℝ) ≤ T := by exact_mod_cast (by simpa using h : (Kset n).card ≤ T)
  have hk := kappa_le_twenty n
  rw [hkappa, Nat.cast_mul, Nat.cast_ofNat] at hk
  linarith only [hk, ht]

variable {α : Type} [DecidableEq α]

private theorem enov_zero_beyond {X : List α} (𝒞 : Multiset (List α)) {m : ℕ}
    (hm : X.length < m) : enov m X 𝒞 = 0 := by
  have hz : X.length + 1 - m = 0 := by omega
  simp [enov, subs, hz]

private theorem relative_ratio_le (X : List α) (𝒞 : Multiset (List α)) {r : ℕ}
    (hr : 1 ≤ r) : (enov r X 𝒞 : ℝ) / r ≤ deltaRel X 𝒞 := by
  by_cases h : r ≤ X.length
  · exact Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length))
      (fun j => (enov j X 𝒞 : ℝ) / j) (b := r)
      (Finset.mem_Icc.mpr ⟨hr, h.trans (le_max_right _ _)⟩)
  · have hone := Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length))
      (fun j => (enov j X 𝒞 : ℝ) / j) (b := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
    have hδ : 0 ≤ deltaRel X 𝒞 := (by positivity : 0 ≤ (enov 1 X 𝒞 : ℝ) / (1 : ℕ)).trans hone
    simpa [enov_zero_beyond 𝒞 (lt_of_not_ge h)] using hδ

private theorem sum_local_novelty (X : List α) (𝒞 : Multiset (List α)) (m : ℕ)
    (hm : 1 ≤ m) : (∑ k ∈ Kset X.length, DeltaLoc X 𝒞 k m) ≤ 10 * Lam X 𝒞 := by
  classical
  let K := Kset X.length
  let L := ⌈lg (X.length : ℝ)⌉₊ + 1
  let f (p : ℕ) := (enov (2 ^ p) X 𝒞 : ℝ) / (2 : ℝ) ^ p
  have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have htop : max 2 (X.length : ℝ) ≤ (2 : ℝ) ^ ⌈lg (X.length : ℝ)⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num)
      (zero_lt_two.trans_le (le_max_left _ _))).1 (Nat.le_ceil _)
  have hzero (p : ℕ) (hp : p ∉ Finset.range L) : f p = 0 := by
    have hp' : ⌈lg (X.length : ℝ)⌉₊ < p := by
      simp only [Finset.mem_range, not_lt, L] at hp
      omega
    have hnlt : (X.length : ℝ) < (2 : ℝ) ^ p :=
      ((le_max_right _ _).trans htop).trans_lt (pow_lt_pow_right₀ (by norm_num) hp')
    have hnlt' : X.length < 2 ^ p := by exact_mod_cast hnlt
    simp [f, enov_zero_beyond 𝒞 hnlt']
  have hLam : Lam X 𝒞 = (L : ℝ) + ∑ p ∈ Finset.range L, f p := by
    unfold Lam
    rw [Finset.sum_add_distrib]
    simp [L, f]
  have hsum_nonneg : 0 ≤ ∑ p ∈ Finset.range L, f p := Finset.sum_nonneg (fun p _ => hf p)
  have hlg : lg (X.length : ℝ) ≤ (L : ℝ) := by
    have hceil := Nat.le_ceil (lg (X.length : ℝ))
    dsimp [L]
    push_cast
    linarith only [hceil]
  -- Sum over the fibers of the exponent map, dropping zero contributions.
  have hweighted : (∑ k ∈ K, f (scaleExponent m k)) ≤ 3 * ∑ p ∈ Finset.range L, f p := calc
    _ = ∑ k ∈ K.filter (fun k => scaleExponent m k ∈ Finset.range L), f (scaleExponent m k) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k hk hn
          exact hzero _ (fun h => hn (Finset.mem_filter.mpr ⟨hk, h⟩))
    _ = ∑ p ∈ Finset.range L, ∑ k ∈ K.filter (fun k => scaleExponent m k = p),
          f (scaleExponent m k) := (Finset.sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      calc
        _ = ∑ _k ∈ K.filter (fun k => scaleExponent m k = p), f p := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [(Finset.mem_filter.mp hk).2]
        _ ≤ 3 * f p := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast scale_fiber_card hm X.length p) (hf p)
  have hDelta (k : ℕ) : DeltaLoc X 𝒞 k m = 1 + f (scaleExponent m k) := by
    simp [DeltaLoc, Rscale, scaleExponent, f]
  rw [Finset.sum_congr rfl (fun k _ => hDelta k), Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, hLam]
  have hcard : (K.card : ℝ) ≤ 10 * (L : ℝ) :=
    (card_K_le X.length).trans (mul_le_mul_of_nonneg_left hlg (by norm_num))
  exact (add_le_add hcard hweighted).trans (by linarith only [hsum_nonneg])

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α : Type) [DecidableEq α] (X : List α) (𝒞 : Multiset (List α)),
      X ≠ [] → ∀ m p : ℕ, m = 2 ^ p → 2 ≤ m →
      (∑ k ∈ Kset X.length, DeltaLoc X 𝒞 k m ≤ C₀ * Lam X 𝒞) ∧
      ∀ k ∈ Kset X.length, DeltaLoc X 𝒞 k m ≤ 1 + deltaRel X 𝒞 := by
  refine ⟨10, by norm_num, ?_⟩
  intro α _ X 𝒞 _ m p _ hm
  refine ⟨sum_local_novelty X 𝒞 m (by omega), ?_⟩
  intro k _
  exact add_le_add (le_refl (1 : ℝ)) (relative_ratio_le X 𝒞 (r := Rscale k m) (by
    unfold Rscale
    have hp : 0 < (2 : ℕ) ^ ⌈Real.logb 2 (50 * (m : ℝ) * ell (k + 1))⌉₊ := by positivity
    omega))
