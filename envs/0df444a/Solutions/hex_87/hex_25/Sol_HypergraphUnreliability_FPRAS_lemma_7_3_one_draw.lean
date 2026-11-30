-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.lemma_7_3_one_draw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:13:52.665974+00:00
-- url     : https://prove2.me/submissions/a74943bb-542b-44aa-97c4-4fc0a4ded7e8

import Mathlib
import Definitions.hex_72.hex_34.Def_HypergraphUnreliability_FPRAS_EulerSampler
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.L73

open HypergraphUnreliability.FPRAS

/-- `q` fair bits, read as a binary number, form a bijection onto `Fin (2^q)`. -/
def bitsEquiv (q : ℕ) : (Fin q → Bool) ≃ Fin (2 ^ q) :=
  ((Equiv.arrowCongr (Fin.revPerm) finTwoEquiv.symm)).trans finFunctionFinEquiv

lemma bitsEquiv_val (q : ℕ) (ω : Fin q → Bool) :
    ((bitsEquiv q ω : Fin (2 ^ q)) : ℕ) = bitsValue (tapeBit ω) 0 q := by
  unfold bitsEquiv bitsValue
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if tapeBit ω (0 + i) then 2 ^ (q - 1 - i) else 0) q]
  rw [← (Fin.revPerm (n := q)).sum_comp _ _ (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.arrowCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply, Function.comp_apply,
    zero_add, tapeBit, Fin.is_lt, dif_pos, Fin.val_rev, Fin.rev_rev]
  have h1 : q - (i + 1) = q - 1 - (i : ℕ) := by omega
  rw [h1]
  cases ω i <;> simp [finTwoEquiv]

lemma card_bits (q : ℕ) (P : ℕ → Prop) :
    (Finset.univ.filter (fun ω : Fin q → Bool => P (bitsValue (tapeBit ω) 0 q))).card =
      ((Finset.range (2 ^ q)).filter P).card := by
  apply Finset.card_bij (fun ω _ => bitsValue (tapeBit ω) 0 q)
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hω⟩
    rw [← bitsEquiv_val]; exact (bitsEquiv q ω).is_lt
  · intro a _ b _ hab
    apply (bitsEquiv q).injective
    apply Fin.ext
    rw [bitsEquiv_val, bitsEquiv_val]; exact hab
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_range] at hJ
    refine ⟨(bitsEquiv q).symm ⟨J, hJ.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← bitsEquiv_val, Equiv.apply_symm_apply]; exact hJ.2
    · rw [← bitsEquiv_val, Equiv.apply_symm_apply]


variable {α : Type}

/-- The number of grid points `J / N` (`J < N`) at or above `s` whose shifted value `J/N - s`
selects `y`. -/
def cnt (N : ℕ) (cats : List (ℚ × α)) (d : α) (s : ℚ) (y : α) : ℕ :=
  ((Finset.range N).filter (fun J : ℕ => s ≤ (J : ℚ) / N ∧ selectCategory cats d ((J : ℚ) / N - s) = y)).card

lemma interval_count (N : ℕ) (hN : 0 < N) (s p : ℚ) (hs : 0 ≤ s) (hp : 0 ≤ p) (h1 : s + p ≤ 1) :
    |((((Finset.range N).filter (fun J : ℕ => s ≤ (J : ℚ) / N ∧ (J : ℚ) / N - s < p)).card : ℕ) : ℚ) / N - p|
      ≤ 1 / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hset : (Finset.range N).filter (fun J : ℕ => s ≤ (J : ℚ) / N ∧ (J : ℚ) / N - s < p) =
      Finset.Ico ⌈s * N⌉₊ ⌈(s + p) * N⌉₊ := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    rw [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ hNq, sub_lt_iff_lt_add', div_lt_iff₀ hNq]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, h2⟩
      have : (J : ℚ) < N := lt_of_lt_of_le h2 (by nlinarith)
      exact_mod_cast this
  rw [hset, Nat.card_Ico]
  have hA1 : s * N ≤ (⌈s * N⌉₊ : ℚ) := Nat.le_ceil _
  have hA2 : (⌈s * N⌉₊ : ℚ) < s * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB1 : (s + p) * N ≤ (⌈(s + p) * N⌉₊ : ℚ) := Nat.le_ceil _
  have hB2 : (⌈(s + p) * N⌉₊ : ℚ) < (s + p) * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hAB : ⌈s * N⌉₊ ≤ ⌈(s + p) * N⌉₊ := Nat.ceil_mono (by nlinarith)
  rw [Nat.cast_sub hAB]
  have hx : ((⌈(s + p) * N⌉₊ : ℚ) - ⌈s * N⌉₊) / N - p =
      (((⌈(s + p) * N⌉₊ : ℚ) - ⌈s * N⌉₊) - p * N) / N := by field_simp
  rw [hx, abs_div, abs_of_pos hNq, div_le_div_iff_of_pos_right hNq, abs_le]
  constructor <;> nlinarith

lemma cnt_nil (N : ℕ) (d : α) (y : α) : cnt N [] d 1 y = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro J hJ h
  obtain ⟨h1, -⟩ := h
  have hJ : J < N := Finset.mem_range.mp hJ
  have hNq : (0 : ℚ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le J) hJ)
  rw [le_div_iff₀ hNq, one_mul] at h1
  have : (J : ℚ) < N := by exact_mod_cast hJ
  linarith

lemma cnt_cons (N : ℕ) (p : ℚ) (a : α) (t : List (ℚ × α)) (d : α) (s : ℚ) (hp : 0 ≤ p) (y : α) :
    cnt N ((p, a) :: t) d s y =
      (if a = y then ((Finset.range N).filter
        (fun J : ℕ => s ≤ (J : ℚ) / N ∧ (J : ℚ) / N - s < p)).card else 0) + cnt N t d (s + p) y := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  split_ifs with hay
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    simp only [selectCategory]
    by_cases h1 : s ≤ (J : ℚ) / N <;> by_cases h2 : (J : ℚ) / N - s < p <;>
      simp only [h1, h2, hay, true_and, and_true, if_true, if_false, sub_sub] <;>
      (try split_ifs) <;> (try linarith) <;> (try simp_all) <;> (try linarith)
  · simp only [zero_add]
    apply Finset.sum_congr rfl
    intro J _
    simp only [selectCategory]
    by_cases h1 : s ≤ (J : ℚ) / N <;> by_cases h2 : (J : ℚ) / N - s < p <;>
      simp only [h1, h2, hay, true_and, if_true, if_false, sub_sub] <;>
      (try split_ifs) <;> (try linarith) <;> (try simp_all) <;> (try linarith)

lemma mass_cons (p : ℚ) (a : α) (t : List (ℚ × α)) (y : α) :
    categoryMass ((p, a) :: t) y = (if a = y then p else 0) + categoryMass t y := by
  unfold categoryMass
  rw [List.filter_cons]
  split_ifs with h1 h2 h2
  · simp
  · simp at h1; exact absurd h1 h2
  · simp at h1; exact absurd h2 h1
  · simp

lemma main_ind [Fintype α] (N : ℕ) (hN : 0 < N) (d : α) : ∀ (cats : List (ℚ × α)) (s : ℚ),
    0 ≤ s → (∀ c ∈ cats, 0 ≤ c.1) → s + (cats.map Prod.fst).sum = 1 →
    ∑ y, |((cnt N cats d s y : ℕ) : ℚ) / N - categoryMass cats y| ≤ (cats.length : ℚ) / N
  | [], s, hs, _, hsum => by
    simp only [List.map_nil, List.sum_nil, add_zero] at hsum
    subst hsum
    simp [cnt_nil, categoryMass]
  | (p, a) :: t, s, hs, hnn, hsum => by
    have hp : 0 ≤ p := hnn (p, a) (by simp)
    have hnn' : ∀ c ∈ t, 0 ≤ c.1 := fun c hc => hnn c (by simp [hc])
    have htnn : 0 ≤ (t.map Prod.fst).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      exact hnn' c hc
    simp only [List.map_cons, List.sum_cons] at hsum
    have ih := main_ind N hN d t (s + p) (by linarith) hnn' (by linarith)
    have hI := interval_count N hN s p hs hp (by linarith)
    set I := ((Finset.range N).filter (fun J : ℕ => s ≤ (J : ℚ) / N ∧ (J : ℚ) / N - s < p)).card
    have hpt : ∀ y, |((cnt N ((p, a) :: t) d s y : ℕ) : ℚ) / N - categoryMass ((p, a) :: t) y| ≤
        (if a = y then |(I : ℚ) / N - p| else 0) +
          |((cnt N t d (s + p) y : ℕ) : ℚ) / N - categoryMass t y| := by
      intro y
      rw [cnt_cons N p a t d s hp y, mass_cons]
      split_ifs
      · have : (((I + cnt N t d (s + p) y : ℕ) : ℚ) / N - (p + categoryMass t y)) =
            ((I : ℚ) / N - p) + (((cnt N t d (s + p) y : ℕ) : ℚ) / N - categoryMass t y) := by
          push_cast; ring
        rw [this]; exact abs_add_le _ _
      · simp
    calc ∑ y, |((cnt N ((p, a) :: t) d s y : ℕ) : ℚ) / N - categoryMass ((p, a) :: t) y|
        ≤ ∑ y, ((if a = y then |(I : ℚ) / N - p| else 0) +
          |((cnt N t d (s + p) y : ℕ) : ℚ) / N - categoryMass t y|) := Finset.sum_le_sum (fun y _ => hpt y)
      _ = |(I : ℚ) / N - p| + ∑ y, |((cnt N t d (s + p) y : ℕ) : ℚ) / N - categoryMass t y| := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
      _ ≤ 1 / N + (t.length : ℚ) / N := add_le_add hI ih
      _ = (((p, a) :: t).length : ℚ) / N := by simp; ring

end HypergraphUnreliability.FPRAS.L73

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.L73 in
theorem solution {α : Type} [Fintype α] (cats : List (ℚ × α)) (d : α) (q C : ℕ)
    (hnn : ∀ c ∈ cats, 0 ≤ c.1) (hsum : (cats.map Prod.fst).sum = 1) (hC : cats.length ≤ C) :
    tvDist (fixedBitLaw cats d q) (fun y => ((categoryMass cats y : ℚ) : ℝ)) ≤
      (C : ℝ) * (1 / 2 : ℝ) ^ q := by
  have hN : 0 < 2 ^ q := Nat.pow_pos (by norm_num)
  have hlaw : ∀ y, fixedBitLaw cats d q y = (((cnt (2 ^ q) cats d 0 y : ℕ) : ℚ) : ℝ) / 2 ^ q := by
    intro y
    unfold fixedBitLaw fairProb fixedBitDraw
    rw [card_bits q (fun J => selectCategory cats d ((J : ℚ) / 2 ^ q) = y)]
    unfold cnt
    congr 2
    push_cast
    congr 1
    ext J
    simp only [Finset.mem_filter, sub_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by positivity, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  have hmain := main_ind (2 ^ q) hN d cats 0 le_rfl hnn (by rw [zero_add, hsum])
  unfold tvDist
  have hpt : ∀ y, |fixedBitLaw cats d q y - ((categoryMass cats y : ℚ) : ℝ)| =
      (((|((cnt (2 ^ q) cats d 0 y : ℕ) : ℚ) / ((2 ^ q : ℕ) : ℚ) - categoryMass cats y|) : ℚ) : ℝ) := by
    intro y; rw [hlaw]; push_cast; rfl
  simp_rw [hpt]
  rw [← Rat.cast_sum]
  have hR : ((∑ y, |((cnt (2 ^ q) cats d 0 y : ℕ) : ℚ) / ((2 ^ q : ℕ) : ℚ) - categoryMass cats y| : ℚ) : ℝ)
      ≤ ((cats.length : ℚ) / ((2 ^ q : ℕ) : ℚ) : ℝ) := by exact_mod_cast hmain
  have hlen : ((cats.length : ℚ) / ((2 ^ q : ℕ) : ℚ) : ℝ) ≤ (C : ℝ) * (1 / 2 : ℝ) ^ q := by
    push_cast
    rw [one_div_pow, mul_one_div]
    apply div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)
  have h0 : (0 : ℝ) ≤ ((∑ y, |((cnt (2 ^ q) cats d 0 y : ℕ) : ℚ) / ((2 ^ q : ℕ) : ℚ) - categoryMass cats y| : ℚ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (fun y _ => abs_nonneg _)
  linarith
