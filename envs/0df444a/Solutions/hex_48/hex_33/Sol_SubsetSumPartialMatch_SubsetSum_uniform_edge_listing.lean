-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.uniform_edge_listing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:14.770882+00:00
-- url     : https://prove2.me/submissions/64705570-090a-4fb6-800d-5fff11961a4f

import Mathlib
import Definitions.hex_e3.hex_dc.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_E

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem choose_le_pow' (k d : ℕ) : ((k * d).choose d : ℝ) ≤ (3 * (k : ℝ)) ^ d := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) d (k * d)
  have h2 := Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
  have h3 : Real.exp (d : ℝ) ≤ 3 ^ d := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) d
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  calc ((k * d).choose d : ℝ) ≤ ((k * d : ℕ) : ℝ) ^ d / d.factorial := h1
    _ = (k : ℝ) ^ d * ((d : ℝ) ^ d / d.factorial) := by push_cast; rw [mul_pow]; ring
    _ ≤ (k : ℝ) ^ d * 3 ^ d := by gcongr; exact h2.trans h3
    _ = (3 * (k : ℝ)) ^ d := by rw [mul_pow]; ring

theorem eventually_three_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in Filter.atTop, (3 * (k : ℝ)) ≤ (2 : ℝ) ^ (δ * k) := by
  have hr1 : |(2 : ℝ) ^ (-δ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr1
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with k hk
  rw [pow_one, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (δ * k) := by positivity
  have : (2 : ℝ) ^ (-δ * k) * (2 : ℝ) ^ (δ * k) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h1 := mul_lt_mul_of_pos_right hk hpos
  rw [mul_assoc, this] at h1
  linarith

theorem poly_le_exp (δ : ℝ) (hδ : 0 < δ) : ∃ P : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ 4 ≤ P * (2 : ℝ) ^ (δ * n) := by
  have hr1 : |(2 : ℝ) ^ (-δ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hr1
  have ht' := (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
  obtain ⟨M, hM⟩ := ht'.bddAbove_range
  refine ⟨M * 2 ^ δ, fun n => ?_⟩
  have h : ((n + 1 : ℕ) : ℝ) ^ 4 * ((2 : ℝ) ^ (-δ)) ^ (n + 1) ≤ M := hM ⟨n, rfl⟩
  have hrn : ((2 : ℝ) ^ (-δ)) ^ (n + 1) = (2 : ℝ) ^ (-(δ * ((n : ℝ) + 1))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (δ * ((n : ℝ) + 1)) := by positivity
  have he : ((n : ℝ) + 1) ^ 4 =
      ((n + 1 : ℕ) : ℝ) ^ 4 * ((2 : ℝ) ^ (-δ)) ^ (n + 1) * (2 : ℝ) ^ (δ * ((n : ℝ) + 1)) := by
    rw [hrn, mul_assoc, ← Real.rpow_add (by norm_num)]; push_cast; simp
  rw [he]
  calc _ ≤ M * (2 : ℝ) ^ (δ * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right h hpos.le
    _ = M * 2 ^ δ * (2 : ℝ) ^ (δ * n) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

theorem final_bound (lam δ : ℝ) (hl : 0 ≤ lam) (hδ : 0 < δ) (k D E T0 Ch d n : ℕ) (P : ℝ)
    (hD1 : 1 ≤ D) (hD : (D : ℝ) ≤ (2 : ℝ) ^ ((lam + δ) * k)) (h3k : 3 * (k : ℝ) ≤ (2 : ℝ) ^ (δ * k))
    (hP : ((n : ℝ) + 1) ^ 4 ≤ P * (2 : ℝ) ^ (δ * n)) (hCh : (Ch : ℝ) ≤ (3 * (k : ℝ)) ^ d)
    (hkd : k * d ≤ n + k) :
    ((576 * (T0 + 4000) * ((E * (n + 1) + 1) ^ 4 * (D ^ d + 1) * Ch) : ℕ) : ℝ) ≤
      (576 * ((T0 : ℝ) + 4000) * ((E : ℝ) + 1) ^ 4 * 2 * P * (2 : ℝ) ^ ((lam + 2 * δ) * k)) *
        (2 : ℝ) ^ ((lam + 3 * δ) * n) := by
  push_cast
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have h1 : ((E : ℝ) * ((n : ℝ) + 1) + 1) ^ 4 ≤ ((E : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have h2 : (D : ℝ) ^ d + 1 ≤ 2 * (D : ℝ) ^ d := by
    have := one_le_pow₀ (n := d) hD1'; linarith
  have h4 : (D : ℝ) ^ d * (3 * (k : ℝ)) ^ d ≤ (2 : ℝ) ^ ((lam + 2 * δ) * (n + k)) := by
    rw [← mul_pow]
    have hb : (D : ℝ) * (3 * k) ≤ (2 : ℝ) ^ ((lam + 2 * δ) * k) := by
      have : (2 : ℝ) ^ ((lam + 2 * δ) * k) = (2 : ℝ) ^ ((lam + δ) * k) * (2 : ℝ) ^ (δ * k) := by
        rw [← Real.rpow_add (by norm_num)]; ring_nf
      rw [this]; exact mul_le_mul hD h3k (by positivity) (by positivity)
    calc ((D : ℝ) * (3 * k)) ^ d ≤ ((2 : ℝ) ^ ((lam + 2 * δ) * k)) ^ d :=
          pow_le_pow_left₀ (by positivity) hb d
      _ = (2 : ℝ) ^ ((lam + 2 * δ) * ((k * d : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ ((lam + 2 * δ) * (n + k)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact_mod_cast hkd
  have hP0 : 0 ≤ P := by
    by_contra hneg
    have : P * (2 : ℝ) ^ (δ * n) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
    have : (0 : ℝ) < ((n : ℝ) + 1) ^ 4 := by positivity
    linarith
  have he : (2 : ℝ) ^ (δ * n) * (2 : ℝ) ^ ((lam + 2 * δ) * (n + k)) =
      (2 : ℝ) ^ ((lam + 2 * δ) * k) * (2 : ℝ) ^ ((lam + 3 * δ) * n) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
  calc (576 : ℝ) * ((T0 : ℝ) + 4000) * (((E : ℝ) * ((n : ℝ) + 1) + 1) ^ 4 * ((D : ℝ) ^ d + 1) * (Ch : ℝ))
      ≤ 576 * ((T0 : ℝ) + 4000) * ((((E : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ 4) * (2 * (D : ℝ) ^ d) *
          (3 * (k : ℝ)) ^ d) := by gcongr
    _ = 576 * ((T0 : ℝ) + 4000) * ((E : ℝ) + 1) ^ 4 * 2 *
          (((n : ℝ) + 1) ^ 4 * ((D : ℝ) ^ d * (3 * (k : ℝ)) ^ d)) := by ring
    _ ≤ 576 * ((T0 : ℝ) + 4000) * ((E : ℝ) + 1) ^ 4 * 2 *
          ((P * (2 : ℝ) ^ (δ * n)) * (2 : ℝ) ^ ((lam + 2 * δ) * (n + k))) := by
        gcongr
    _ = _ := by rw [mul_assoc P, he]; ring

theorem costWithin_mono {P : Program} {ω : ℕ → Bool} {inp : List ℤ} {T T' : ℝ}
    (h : CostWithin P ω inp T) (hT : T ≤ T') : CostWithin P ω inp T' := by
  obtain ⟨t, h1, h2⟩ := h; exact ⟨t, h1, h2.trans hT⟩

section
variable (c : ℕ) (C0 : LinCircuit (BinStr (2 * c)) (PMCol (2 * c) (1 / 2)))

theorem outL_len' (a : ℕ) (x : BinStr (2 * a)) (D : ℕ) (hDL : C0.degL ≤ D) :
    ((popList (2 * c * dd c (2 * a)) (dd c (2 * a))).flatMap
      (outL (2 * c) 2 (base C0) (2 * c * dd c (2 * a)) (dd c (2 * a)) (base C0 ^ dd c (2 * a)) (rowL C0)
        (digL c (2 * a) (inpX x)))).length ≤
      (2 * c * dd c (2 * a)).choose (dd c (2 * a)) * (2 * D ^ dd c (2 * a)) := by
  refine le_trans (flatMap_len_le _ _ (2 * D ^ dd c (2 * a)) fun v _ => ?_) ?_
  · unfold outL; rw [outW_len]
    have := prodL_len_le (fun b => rowL C0 (codeOf (2 * c) 2 (posOf (2 * c) (Rv v) (2 * c * dd c (2 * a)))
      (digL c (2 * a) (inpX x)) b)) (base C0) D (fun b => (rowL_len C0 _).trans hDL) (dd c (2 * a))
    omega
  · rw [popList_length]

theorem Eb_facts (a : ℕ) : 2 * c + 20 ≤ Eb c C0 ∧ C0.degL ≤ Eb c C0 ∧ C0.degR ≤ Eb c C0 ∧
    2 * a + Eb c C0 ≤ Eb c C0 * (2 * a + 1) := by
  have h : 2 * c + 20 ≤ Eb c C0 ∧ C0.degL ≤ Eb c C0 ∧ C0.degR ≤ Eb c C0 := by unfold Eb; omega
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  have : 2 * a ≤ Eb c C0 * (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_add, mul_one]; omega

theorem AL_nat (hc : 1 ≤ c) (a : ℕ) (ha : 1 ≤ a) (x : BinStr (2 * a)) :
    CostWithin (progL c C0) blankTape (((2 * a : ℕ) : ℤ) :: binWords x)
      ((576 * (tblCost (2 ^ (2 * c)) (base C0) (rowL C0) + 4000) *
        ((Eb c C0 * (2 * a + 1) + 1) ^ 4 * ((max 1 C0.degL) ^ dd c (2 * a) + 1) *
          (2 * c * dd c (2 * a)).choose (dd c (2 * a))) : ℕ) : ℝ) := by
  have hs := (AL_spec c C0 hc a ha x).2
  have hlen : ((((2 * a) : ℕ) : ℤ) :: binWords x).length = 2 * a + 1 := by simp [binWords]
  rw [hlen] at hs
  refine costWithin_mono hs (Nat.cast_le.mpr ?_)
  obtain ⟨hNn, hNh, hNlt⟩ := dd_spec c a hc
  have hdd := dd_le c (2 * a) hc (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := Eb_facts c C0 a
  have hdN : dd c (2 * a) ≤ 2 * c * dd c (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
  have hDE : max 1 C0.degL ≤ Eb c C0 := by omega
  refine harness_cost_le _ (Eb c C0 * (2 * a + 1)) _ _ (2 * a) _ _ _
    (costAL_le c (base C0) (2 * a) (max 1 C0.degL) _ _ (rowL C0) (by omega) (by omega) (by omega)
      (by omega) hdN) ?_ (by omega) rfl (Nat.choose_pos hdN)
  rw [words_AL c C0 (2 * a) x]
  exact (outL_len' c C0 a x (max 1 C0.degL) (le_max_right _ _)).trans (le_of_eq (by ring))

theorem AR_nat (hc : 1 ≤ c) (a : ℕ) (ha : 1 ≤ a) (y : PMCol (2 * a) (1 / 2)) :
    CostWithin (progR c C0) blankTape (((2 * a : ℕ) : ℤ) :: queryWords y.1)
      ((576 * ((tblCost (3 ^ (2 * c)) (base C0) (rowR C0) + 2000) + 4000) *
        ((Eb c C0 * (2 * a + 1) + 1) ^ 4 * ((max 1 C0.degR) ^ dd c (2 * a) + 1) * 1) : ℕ) : ℝ) := by
  have hs := (AR_spec c C0 hc a ha y).2
  have hlen : ((((2 * a) : ℕ) : ℤ) :: queryWords y.1).length = 2 * a + 1 := by simp [queryWords]
  rw [hlen] at hs
  refine costWithin_mono hs (Nat.cast_le.mpr ?_)
  obtain ⟨hNn, hNh, hNlt⟩ := dd_spec c a hc
  have hdd := dd_le c (2 * a) hc (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := Eb_facts c C0 a
  have hDE : max 1 C0.degR ≤ Eb c C0 := by omega
  refine harness_cost_le _ (Eb c C0 * (2 * a + 1)) _ _ (2 * a) _ _ _
    ((costAR_le c (base C0) (2 * a) (max 1 C0.degR) ((max 1 C0.degR) ^ dd c (2 * a)) (Eb c C0 * (2 * a + 1)) (rowR C0) (by omega) (by omega) (by omega)
      (by omega)).trans (le_of_eq (by ring))) ?_ (by omega) rfl le_rfl
  rw [words_AR c C0 a hc y, outW_len]
  have := prodL_len_le (fun b => rowR C0 (codeOf (2 * c) 3 (posOf (2 * c)
        (removals (2 * c) (wOf (digR c (2 * a) (inpY y.1)))) (2 * c * dd c (2 * a)))
        (digR c (2 * a) (inpY y.1)) b)) (base C0) (max 1 C0.degR)
    (fun b => (rowR_len C0 _).trans (le_max_right _ _)) (dd c (2 * a))
  rw [mul_one]; omega

end

end SubsetSumPartialMatch.SubsetSum.C32

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.C32 in
theorem solution {l r ε : ℝ} (hK : (l, r) ∈ K (1 / 2)) (hε : 0 < ε) :
    ∃ (C : ∀ n : ℕ, LinCircuit (BinStr n) (PMCol n (1 / 2)))
      (name : ∀ n : ℕ, (C n).Mid → ℤ) (AL AR : Program) (c : ℝ),
      Deterministic AL ∧ Deterministic AR ∧ 0 < c ∧
      ∀ n : ℕ, 2 ≤ n → Even n →
        (C n).Computes (pm n (1 / 2)) ∧ Function.Injective (name n) ∧
        (∀ x : BinStr n, ∃ es : List (C n).Mid,
          Enumerates es {e | (C n).L x e ≠ 0} ∧
          Outputs AL blankTape ((n : ℤ) :: binWords x)
            (edgeWords (name n) (fun e => (C n).L x e) es) ∧
          CostWithin AL blankTape ((n : ℤ) :: binWords x) (c * (2 : ℝ) ^ ((l + ε) * n))) ∧
        (∀ y : PMCol n (1 / 2), ∃ es : List (C n).Mid,
          Enumerates es {e | (C n).R e y ≠ 0} ∧
          Outputs AR blankTape ((n : ℤ) :: queryWords y.1)
            (edgeWords (name n) (fun e => (C n).R e y) es) ∧
          CostWithin AR blankTape ((n : ℤ) :: queryWords y.1)
            (c * (2 : ℝ) ^ ((r + ε) * n))) := by
  obtain ⟨hl, hr, hKε⟩ := hK
  have hδ : 0 < ε / 3 := by linarith
  obtain ⟨N0, hN0⟩ := hKε (ε / 3) hδ
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (eventually_three_le (ε / 3) hδ)
  obtain ⟨P, hP⟩ := poly_le_exp (ε / 3) hδ
  set c := N0 + K0 + 1 with hcdef
  have hc : 1 ≤ c := by omega
  obtain ⟨C0, hC0, hdL, hdR⟩ := hN0 (2 * c) (by omega)
  have h3k := hK0 (2 * c) (by omega)
  have hk1 : (1 : ℝ) ≤ 3 * ((2 * c : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((2 * c : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * c by omega)
    linarith
  set E := Eb c C0
  set KL : ℝ := 576 * ((tblCost (2 ^ (2 * c)) (base C0) (rowL C0) : ℕ) + 4000) * ((E : ℝ) + 1) ^ 4 * 2 * P *
    (2 : ℝ) ^ ((l + 2 * (ε / 3)) * ((2 * c : ℕ) : ℝ)) with hKL
  set KR : ℝ := 576 * (((tblCost (3 ^ (2 * c)) (base C0) (rowR C0) + 2000 : ℕ) : ℝ) + 4000) * ((E : ℝ) + 1) ^ 4 * 2 *
    P * (2 : ℝ) ^ ((r + 2 * (ε / 3)) * ((2 * c : ℕ) : ℝ)) with hKR
  set cc : ℝ := max (max KL KR) 1 with hcc
  have hcc1 : 0 < cc := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKLc : KL ≤ cc := (le_max_left _ _).trans (le_max_left _ _)
  have hKRc : KR ≤ cc := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨Cn c C0, nameN c C0, progL c C0, progR c C0, cc, progL_det c C0, progR_det c C0, hcc1,
    fun n hn2 hne => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by obtain ⟨t, ht⟩ := hne; omega⟩
  have ha : 1 ≤ a := by omega
  obtain ⟨hNn, hNh, hNlt⟩ := dd_spec c a hc
  have hkd : 2 * c * dd c (2 * a) ≤ 2 * a + 2 * c := by omega
  refine ⟨Cn_computes c hc C0 hC0 (2 * a) (even_two_mul a), nameN_inj c C0 (2 * a),
    fun x => ⟨esAll c C0 (2 * a) x, enum_AL c C0 (2 * a) x, (AL_spec c C0 hc a ha x).1, ?_⟩,
    fun y => ⟨esAllR c C0 a hc y, enum_AR c C0 a hc y, (AR_spec c C0 hc a ha y).1, ?_⟩⟩
  · refine costWithin_mono (AL_nat c C0 hc a ha x) ?_
    have hD : ((max 1 C0.degL : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((l + ε / 3) * ((2 * c : ℕ) : ℝ)) := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) hdL
    refine (final_bound l (ε / 3) hl hδ (2 * c) (max 1 C0.degL) E _ _ _ (2 * a) P (le_max_left _ _) hD
      h3k (hP _) (choose_le_pow' _ _) hkd).trans ?_
    rw [show l + 3 * (ε / 3) = l + ε by ring]
    exact mul_le_mul_of_nonneg_right hKLc (by positivity)
  · refine costWithin_mono (AR_nat c C0 hc a ha y) ?_
    have hD : ((max 1 C0.degR : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r + ε / 3) * ((2 * c : ℕ) : ℝ)) := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) hdR
    refine (final_bound r (ε / 3) hr hδ (2 * c) (max 1 C0.degR) E _ 1 (dd c (2 * a)) (2 * a) P
      (le_max_left _ _) hD h3k (hP _) (by rw [Nat.cast_one]; exact one_le_pow₀ hk1) hkd).trans ?_
    rw [show r + 3 * (ε / 3) = r + ε by ring]
    exact mul_le_mul_of_nonneg_right hKRc (by positivity)
