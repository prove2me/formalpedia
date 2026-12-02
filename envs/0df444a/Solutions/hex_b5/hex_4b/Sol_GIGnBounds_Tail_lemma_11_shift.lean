-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_11_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:42:15.181463+00:00
-- url     : https://prove2.me/submissions/64308715-1b84-4b29-968b-e8d245f76f0f

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory

namespace GIGnBounds.Tail
namespace L11Aux


lemma real_iUnion_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (D : ℕ → Set Ω) (b : ℕ → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hbs : Summable b)
    (hD : ∀ j, P.real (D j) ≤ b j) : P.real (⋃ j, D j) ≤ ∑' j, b j := by
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hb0)
  calc P (⋃ j, D j) ≤ ∑' j, P (D j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (b j) := by
        gcongr with j
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hD j)
    _ = ENNReal.ofReal (∑' j, b j) := (ENNReal.ofReal_tsum_of_nonneg hb0 hbs).symm

lemma le_supUpTo (f : ℝ → ℝ) (t₀ u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ t₀) (y : ℝ) (hy : y ≤ f u) :
    (y : EReal) ≤ GIGnBounds.Tail.supUpTo f t₀ := by
  unfold GIGnBounds.Tail.supUpTo
  refine le_trans ?_ (le_iSup₂ (f := fun s (_ : 0 ≤ s ∧ s ≤ t₀) => ((f s : ℝ) : EReal)) u ⟨h0, h1⟩)
  exact_mod_cast hy

/-- dyadic piece `[2^k, 2^{k+1}]` -/
lemma pieceK {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : Ω → ℝ → ℝ) (H₁ H₂ s r₁ r₂ Z : ℝ)
    (hi : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | ∃ j ∈ Finset.range (m + 1), x ≤ φ ω j} ≤ H₁ * (m : ℝ) ^ s * x ^ (-r₁))
    (hii : ∀ j : ℕ, ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | (x : EReal) ≤ GIGnBounds.Tail.supUpTo (fun u => φ ω (j + u) - φ ω j) t₀} ≤
        H₂ * t₀ ^ (r₂ / 2) * x ^ (-r₂))
    (ν l : ℝ) (hν : 0 < ν) (k : ℕ) (hZ : Z ≤ (l + ν * 2 ^ k) / 2) (hpos : 0 < l + ν * 2 ^ k) :
    P.real {ω | ∃ t : ℝ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧ l ≤ φ ω t - ν * t} ≤
      H₁ * ((2:ℝ) ^ (k + 1)) ^ s * ((l + ν * 2 ^ k) / 2) ^ (-r₁) +
        (2:ℝ) ^ k * (H₂ * (1:ℝ) ^ (r₂ / 2) * ((l + ν * 2 ^ k) / 2) ^ (-r₂)) := by
  set y := l + ν * 2 ^ k with hy
  have hsub : {ω | ∃ t : ℝ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧ l ≤ φ ω t - ν * t} ⊆
      {ω | ∃ j ∈ Finset.range (2 ^ (k + 1) + 1), y / 2 ≤ φ ω j} ∪
        ⋃ j ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          {ω | ((y / 2 : ℝ) : EReal) ≤ GIGnBounds.Tail.supUpTo
            (fun u => φ ω ((j : ℕ) + u) - φ ω (j : ℕ)) 1} := by
    rintro ω ⟨t, ht1, ht2, ht3⟩
    have hφt : y ≤ φ ω t := by
      have : ν * 2 ^ k ≤ ν * t := by gcongr
      linarith
    -- choose j
    have h2k : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    obtain ⟨j, hj1, hj2, hju0, hju1⟩ : ∃ j : ℕ, 2 ^ k ≤ j ∧ j < 2 ^ (k + 1) ∧ (j : ℝ) ≤ t ∧ t ≤ j + 1 := by
      by_cases hlt : t < 2 ^ (k + 1)
      · refine ⟨⌊t⌋₊, ?_, ?_, Nat.floor_le (by linarith), (Nat.lt_floor_add_one t).le⟩
        · apply Nat.le_floor; push_cast; exact ht1
        · apply (Nat.floor_lt (by linarith)).mpr; push_cast; exact hlt
      · have ht : t = 2 ^ (k + 1) := le_antisymm ht2 (not_lt.mp hlt)
        refine ⟨2 ^ (k + 1) - 1, ?_, ?_, ?_, ?_⟩
        · rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
        · have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
        · rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith
        · rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith
    by_cases hc : y / 2 ≤ φ ω j
    · left
      exact ⟨j, Finset.mem_range.mpr (by omega), hc⟩
    · right
      simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_ofPred_eq, exists_prop]
      refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
      apply le_supUpTo _ 1 (t - j) (by linarith) (by linarith)
      have : φ ω (↑j + (t - ↑j)) = φ ω t := by congr 1; ring
      rw [this]; push Not at hc; linarith
  have hy2 : 0 < y / 2 := by linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  · have := hi (2 ^ (k + 1)) Nat.one_le_two_pow (y / 2) hZ hy2
    simpa using this
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hb : ∀ j ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        P.real {ω | ((y / 2 : ℝ) : EReal) ≤ GIGnBounds.Tail.supUpTo
            (fun u => φ ω ((j : ℕ) + u) - φ ω (j : ℕ)) 1}
          ≤ H₂ * (1:ℝ) ^ (r₂ / 2) * (y / 2) ^ (-r₂) :=
      fun j _ => hii j 1 one_pos le_rfl (y / 2) hZ hy2
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    congr 1
    rw [pow_succ]; push_cast
    rw [Nat.cast_sub (by omega)]; push_cast; ring


lemma pow2_rpow (j : ℕ) (a : ℝ) : ((2:ℝ) ^ j) ^ a = ((2:ℝ) ^ a) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

lemma piece0 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : Ω → ℝ → ℝ) (hφ0 : ∀ᵐ ω ∂P, φ ω 0 = 0) (H₂ r₂ Z : ℝ) (hH₂ : 0 < H₂) (hr₂ : 2 < r₂)
    (hii : ∀ j : ℕ, ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | (x : EReal) ≤ GIGnBounds.Tail.supUpTo (fun u => φ ω (j + u) - φ ω j) t₀} ≤
        H₂ * t₀ ^ (r₂ / 2) * x ^ (-r₂))
    (ν l : ℝ) (hν : 0 < ν) (hl : 0 < l) (hlZ : Z ≤ l) :
    P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ l ≤ φ ω t - ν * t} ≤
      H₂ * (l * ν) ^ (-(r₂ / 2)) * (1 + 2 * 2 ^ (r₂ / 2)) := by
  set G := {ω | φ ω 0 = 0} with hG
  have hGc : P Gᶜ = 0 := by
    rw [ae_iff] at hφ0; simpa [hG, Set.compl_def] using hφ0
  set ev := {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ l ≤ φ ω t - ν * t}
  have hsplit : P.real ev ≤ P.real (ev ∩ G) := by
    have : ev ⊆ (ev ∩ G) ∪ Gᶜ := by
      intro ω hω; by_cases h : ω ∈ G
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    refine (measureReal_mono this (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
    simp [measureReal_def, hGc]
  have hφ : ∀ ω ∈ G, ∀ t, φ ω t = φ ω (((0:ℕ):ℝ) + t) - φ ω ((0:ℕ):ℝ) := by
    intro ω hω t; simp only [Set.mem_ofPred_eq, hG] at hω; simp [hω]
  set w := (l * ν) ^ (-(r₂ / 2)) with hw
  have hw0 : 0 < w := by positivity
  have h2a : (1:ℝ) ≤ 2 ^ (r₂ / 2) := Real.one_le_rpow (by norm_num) (by linarith)
  refine hsplit.trans ?_
  rcases le_or_gt ν l with hνl | hνl
  · -- one piece
    have hsub : ev ∩ G ⊆ {ω | (l : EReal) ≤ GIGnBounds.Tail.supUpTo
        (fun u => φ ω (((0:ℕ):ℝ) + u) - φ ω ((0:ℕ):ℝ)) 1} := by
      rintro ω ⟨⟨t, ht0, ht1, ht⟩, hωG⟩
      apply le_supUpTo _ 1 t ht0 ht1
      rw [← hφ ω hωG t]; nlinarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (hii 0 1 one_pos le_rfl l hlZ hl).trans ?_
    rw [Real.one_rpow, mul_one]
    have : l ^ (-r₂) ≤ w := by
      rw [hw, show -r₂ = 2 * (-(r₂ / 2)) by ring, Real.rpow_mul hl.le]
      rw [show l ^ (2:ℝ) = l * l by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have h1 : H₂ * l ^ (-r₂) ≤ H₂ * w := by gcongr
    nlinarith [mul_pos hH₂ hw0]
  · -- many pieces
    set C := {ω | (l : EReal) ≤ GIGnBounds.Tail.supUpTo
        (fun u => φ ω (((0:ℕ):ℝ) + u) - φ ω ((0:ℕ):ℝ)) (l / ν)}
    set D := fun j : ℕ => {ω | ((l * (1 + 2 ^ j) : ℝ) : EReal) ≤ GIGnBounds.Tail.supUpTo
        (fun u => φ ω (((0:ℕ):ℝ) + u) - φ ω ((0:ℕ):ℝ)) (min (2 ^ (j + 1) * l / ν) 1)}
    have hsub : ev ∩ G ⊆ C ∪ ⋃ j, D j := by
      rintro ω ⟨⟨t, ht0, ht1, ht⟩, hωG⟩
      by_cases htl : t ≤ l / ν
      · left
        apply le_supUpTo _ _ t ht0 htl
        rw [← hφ ω hωG t]; nlinarith
      · right
        push Not at htl
        have hex : ∃ j : ℕ, t ≤ 2 ^ (j + 1) * l / ν := by
          obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t * ν / l) (by norm_num : (1:ℝ) < 2)
          refine ⟨j, ?_⟩
          rw [le_div_iff₀ hν]
          rw [div_lt_iff₀ hl] at hj
          have : (2:ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        classical
        set j := Nat.find hex
        have hj1 : t ≤ 2 ^ (j + 1) * l / ν := Nat.find_spec hex
        have hj0 : 2 ^ j * l / ν ≤ t := by
          rcases Nat.eq_zero_or_pos j with h | h
          · rw [h]; simp only [pow_zero, one_mul]; exact htl.le
          · have := Nat.find_min hex (show j - 1 < j by omega)
            push Not at this
            rw [show j - 1 + 1 = j by omega] at this
            exact this.le
        simp only [Set.mem_iUnion]
        refine ⟨j, ?_⟩
        apply le_supUpTo _ _ t ht0 (le_min hj1 ht1)
        rw [← hφ ω hωG t]
        have : ν * (2 ^ j * l / ν) ≤ ν * t := by gcongr
        rw [mul_div_cancel₀ _ hν.ne'] at this
        nlinarith
    -- bounds
    have bC : P.real C ≤ H₂ * w := by
      refine (hii 0 (l / ν) (by positivity) ((div_le_one hν).mpr hνl.le) l hlZ hl).trans
        (le_of_eq ?_)
      rw [hw, Real.div_rpow hl.le hν.le, Real.mul_rpow hl.le hν.le, Real.rpow_neg hl.le,
        Real.rpow_neg hl.le, Real.rpow_neg hν.le]
      have e : l ^ r₂ = l ^ (r₂ / 2) * l ^ (r₂ / 2) := by
        rw [← Real.rpow_add hl]; ring_nf
      rw [e]
      have : 0 < l ^ (r₂ / 2) := by positivity
      have : 0 < ν ^ (r₂ / 2) := by positivity
      field_simp
    set ρ := (2:ℝ) ^ (-(r₂ / 2)) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < 1 / 2 := by
      rw [hρ, Real.rpow_neg (by norm_num)]
      have : (2:ℝ) < 2 ^ (r₂ / 2) := by
        calc (2:ℝ) = 2 ^ (1:ℝ) := (Real.rpow_one 2).symm
          _ < 2 ^ (r₂ / 2) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
    have bD : ∀ j, P.real (D j) ≤ H₂ * w * 2 ^ (r₂ / 2) * ρ ^ j := by
      intro j
      have hm0 : 0 < min (2 ^ (j + 1) * l / ν) 1 := lt_min (by positivity) one_pos
      refine (hii 0 _ hm0 (min_le_right _ _) (l * (1 + 2 ^ j))
        (by nlinarith [one_le_pow₀ (M₀ := ℝ) (n := j) (by norm_num : (1:ℝ) ≤ 2)])
        (by positivity)).trans ?_
      have e1 : (min (2 ^ (j + 1) * l / ν) 1) ^ (r₂ / 2) ≤ (2 ^ (j + 1) * l / ν) ^ (r₂ / 2) :=
        Real.rpow_le_rpow hm0.le (min_le_left _ _) (by linarith)
      have e2 : (l * (1 + 2 ^ j)) ^ (-r₂) ≤ (l * 2 ^ j) ^ (-r₂) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
      have e3 : (2 ^ (j + 1) * l / ν) ^ (r₂ / 2) * (l * 2 ^ j) ^ (-r₂) = w * 2 ^ (r₂ / 2) * ρ ^ j := by
        rw [hw, hρ, ← pow2_rpow, pow_succ, mul_comm ((2:ℝ) ^ j) 2, mul_assoc, mul_div_assoc]
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow (by positivity) hν.le,
          Real.mul_rpow (by positivity) hl.le, Real.mul_rpow hl.le (by positivity),
          Real.mul_rpow hl.le hν.le]
        rw [show -r₂ = -(r₂ / 2) + -(r₂ / 2) by ring, Real.rpow_add hl, Real.rpow_add (by positivity)]
        rw [Real.rpow_neg hl.le, Real.rpow_neg hν.le, Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 ^ j)]
        have : 0 < l ^ (r₂ / 2) := by positivity
        have : 0 < ν ^ (r₂ / 2) := by positivity
        have : 0 < ((2:ℝ) ^ j) ^ (r₂ / 2) := by positivity
        field_simp
      have : 0 ≤ (l * (1 + 2 ^ j)) ^ (-r₂) := by positivity
      have : 0 ≤ (min (2 ^ (j + 1) * l / ν) 1) ^ (r₂ / 2) := by positivity
      calc H₂ * min (2 ^ (j + 1) * l / ν) 1 ^ (r₂ / 2) * (l * (1 + 2 ^ j)) ^ (-r₂)
          ≤ H₂ * ((2 ^ (j + 1) * l / ν) ^ (r₂ / 2) * (l * 2 ^ j) ^ (-r₂)) := by
            rw [mul_assoc]; gcongr
        _ = _ := by rw [e3]; ring
    have hsum : Summable (fun j : ℕ => H₂ * w * 2 ^ (r₂ / 2) * ρ ^ j) :=
      (summable_geometric_of_lt_one hρ0.le (by linarith)).mul_left _
    have bU : P.real (⋃ j, D j) ≤ H₂ * w * 2 ^ (r₂ / 2) * 2 := by
      refine (real_iUnion_le P D _ (fun j => by positivity) hsum bD).trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le (by linarith)]
      have : 0 < H₂ * w * 2 ^ (r₂ / 2) := by positivity
      gcongr
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    calc P.real (ev ∩ G) ≤ P.real C + P.real (⋃ j, D j) :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      _ ≤ H₂ * w + H₂ * w * 2 ^ (r₂ / 2) * 2 := add_le_add bC bU
      _ = H₂ * w * (1 + 2 * 2 ^ (r₂ / 2)) := by ring

lemma partial_le (a p q : ℝ) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ∑ k ∈ Finset.range N, min ((a * 2 ^ k) ^ p) ((a * 2 ^ k) ^ (-q)) ≤
      1 / (1 - (2:ℝ) ^ (-p)) + 1 / (1 - (2:ℝ) ^ (-q)) := by
  have hex : ∃ K : ℕ, 1 < a * 2 ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / a) (by norm_num : (1:ℝ) < 2)
    exact ⟨K, by rw [div_lt_iff₀ ha] at hK; linarith⟩
  classical
  set K := Nat.find hex with hKdef
  have hK : 1 < a * 2 ^ K := Nat.find_spec hex
  have hlt : ∀ k < K, a * 2 ^ k ≤ 1 := fun k hk => not_lt.mp (Nat.find_min hex hk)
  set ρp := (2:ℝ) ^ (-p) with hρp
  set ρq := (2:ℝ) ^ (-q) with hρq
  have hρp0 : 0 < ρp := by positivity
  have hρq0 : 0 < ρq := by positivity
  have hρp1 : ρp < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρq1 : ρq < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- termwise bound
  have hterm : ∀ k, min ((a * 2 ^ k) ^ p) ((a * 2 ^ k) ^ (-q)) ≤
      (if k < K then ρp ^ (K - 1 - k) else 0) + (if K ≤ k then ρq ^ (k - K) else 0) := by
    intro k
    by_cases hk : k < K
    · rw [if_pos hk, if_neg (by omega), add_zero]
      refine (min_le_left _ _).trans ?_
      have h1 : a * 2 ^ k = a * 2 ^ (K - 1) * (2:ℝ) ^ (-((K - 1 - k : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        have : (2:ℝ) ^ (K - 1) = 2 ^ k * 2 ^ (K - 1 - k) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; field_simp
      rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
      have h2 : (a * 2 ^ (K - 1)) ^ p ≤ 1 :=
        Real.rpow_le_one (by positivity) (hlt _ (by omega)) hp.le
      have h3 : (2:ℝ) ^ (-((K - 1 - k : ℕ) : ℝ) * p) = ρp ^ (K - 1 - k) := by
        rw [hρp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
      rw [h3]
      have : 0 ≤ ρp ^ (K - 1 - k) := by positivity
      nlinarith
    · rw [if_neg hk, if_pos (by omega), zero_add]
      refine (min_le_right _ _).trans ?_
      have h1 : a * 2 ^ k = a * 2 ^ K * (2:ℝ) ^ (((k - K : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, mul_assoc, ← pow_add]; congr 2; omega
      rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
      have h2 : (a * 2 ^ K) ^ (-q) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hK.le (by linarith)
      have h3 : (2:ℝ) ^ (((k - K : ℕ) : ℝ) * -q) = ρq ^ (k - K) := by
        rw [hρq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
      rw [h3]
      have : 0 ≤ ρq ^ (k - K) := by positivity
      nlinarith
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  · -- first sum
    calc ∑ k ∈ Finset.range N, (if k < K then ρp ^ (K - 1 - k) else 0)
        ≤ ∑ k ∈ Finset.range K, ρp ^ (K - 1 - k) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
          · intros; positivity
      _ = ∑ k ∈ Finset.range K, ρp ^ k := Finset.sum_range_reflect (fun k => ρp ^ k) K
      _ ≤ 1 / (1 - ρp) := by
          rw [geom_sum_eq hρp1.ne, div_eq_mul_inv, one_div]
          rw [show (ρp ^ K - 1) * (ρp - 1)⁻¹ = (1 - ρp ^ K) * (1 - ρp)⁻¹ by
            rw [← neg_sub, ← neg_sub 1 ρp, neg_mul, inv_neg, mul_neg, neg_neg]]
          have : 0 < (1 - ρp)⁻¹ := inv_pos.mpr (by linarith)
          have : 0 ≤ ρp ^ K := by positivity
          nlinarith
  · calc ∑ k ∈ Finset.range N, (if K ≤ k then ρq ^ (k - K) else 0)
        ≤ ∑ i ∈ Finset.range (N - K), ρq ^ i := by
          rw [← Finset.sum_filter]
          have : ∑ k ∈ Finset.filter (fun k => K ≤ k) (Finset.range N), ρq ^ (k - K) =
              ∑ i ∈ Finset.range (N - K), ρq ^ i := by
            apply Finset.sum_nbij' (fun k => k - K) (fun i => i + K)
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
            · intro i _; omega
            · intro k _; rfl
          rw [this]
      _ ≤ 1 / (1 - ρq) := by
          rw [geom_sum_eq hρq1.ne, div_eq_mul_inv, one_div]
          rw [show (ρq ^ (N - K) - 1) * (ρq - 1)⁻¹ = (1 - ρq ^ (N - K)) * (1 - ρq)⁻¹ by
            rw [← neg_sub, ← neg_sub 1 ρq, neg_mul, inv_neg, mul_neg, neg_neg]]
          have : 0 < (1 - ρq)⁻¹ := inv_pos.mpr (by linarith)
          have : 0 ≤ ρq ^ (N - K) := by positivity
          nlinarith


lemma two_rpow_neg_le' (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : (2:ℝ) ^ (-z) ≤ 1 - z / 2 := by
  have h := rpow_one_add_le_one_add_mul_self (s := -1/2) (by norm_num) hz0 hz1
  have : (1 + (-1/2 : ℝ)) ^ z = (2:ℝ) ^ (-z) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
  rw [this] at h; linarith

lemma inv_one_sub_le (z : ℝ) (hz : 0 < z) : 1 / (1 - (2:ℝ) ^ (-z)) ≤ 2 * (1 + 1 / z) := by
  have hlt : (2:ℝ) ^ (-z) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rcases le_or_gt z 1 with h | h
  · have := two_rpow_neg_le' z hz.le h
    rw [div_le_iff₀ (by linarith)]
    have : 2 * (1 + 1 / z) * (z / 2) = z + 1 := by field_simp
    nlinarith [one_div_pos.mpr hz]
  · have : (2:ℝ) ^ (-z) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      apply inv_anti₀ (by norm_num)
      calc (2:ℝ) = 2 ^ (1:ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ z := Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le
    rw [div_le_iff₀ (by linarith)]
    have : 0 < 1 / z := by positivity
    nlinarith

lemma inv_one_sub_le_two (z : ℝ) (hz : 1 ≤ z) : 1 / (1 - (2:ℝ) ^ (-z)) ≤ 2 := by
  have : (2:ℝ) ^ (-z) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), one_div]
    apply inv_anti₀ (by norm_num)
    calc (2:ℝ) = 2 ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ z := Real.rpow_le_rpow_of_exponent_le (by norm_num) hz
  rw [div_le_iff₀ (by linarith)]; linarith

/-- the first dyadic sum -/
lemma sum1 (l ν s r : ℝ) (hl : 0 < l) (hν : 0 < ν) (hs : 1 ≤ s) (hr : s < r) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2:ℝ) ^ k) ^ s * (l + ν * 2 ^ k) ^ (-r) ≤
      l ^ (-(r - s)) * ν ^ (-s) * (2 + 2 * (1 + 1 / (r - s))) := by
  set c := l ^ (-(r - s)) * ν ^ (-s) with hc
  have hc0 : 0 < c := by positivity
  have hterm : ∀ k : ℕ, ((2:ℝ) ^ k) ^ s * (l + ν * 2 ^ k) ^ (-r) ≤
      c * min ((ν / l * 2 ^ k) ^ s) ((ν / l * 2 ^ k) ^ (-(r - s))) := by
    intro k
    have h2k : (0:ℝ) < 2 ^ k := by positivity
    rw [mul_min_of_nonneg _ _ hc0.le]
    apply le_min
    · calc ((2:ℝ) ^ k) ^ s * (l + ν * 2 ^ k) ^ (-r) ≤ ((2:ℝ) ^ k) ^ s * l ^ (-r) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos hl (by nlinarith) (by linarith)
        _ = c * (ν / l * 2 ^ k) ^ s := by
            rw [hc, Real.mul_rpow (by positivity) h2k.le, Real.div_rpow hν.le hl.le,
              Real.rpow_neg hl.le, Real.rpow_neg hl.le, Real.rpow_neg hν.le, Real.rpow_sub hl]
            have : 0 < l ^ s := by positivity
            have : 0 < l ^ r := by positivity
            have : 0 < ν ^ s := by positivity
            field_simp
    · calc ((2:ℝ) ^ k) ^ s * (l + ν * 2 ^ k) ^ (-r) ≤ ((2:ℝ) ^ k) ^ s * (ν * 2 ^ k) ^ (-r) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = c * (ν / l * 2 ^ k) ^ (-(r - s)) := by
            have hx : (0:ℝ) < ν / l * 2 ^ k := by positivity
            rw [hc, Real.rpow_neg hx.le, Real.rpow_sub hx,
              Real.mul_rpow (x := ν / l) (y := 2 ^ k) (by positivity) h2k.le,
              Real.mul_rpow (x := ν / l) (y := 2 ^ k) (by positivity) h2k.le,
              Real.div_rpow (x := ν) (y := l) hν.le hl.le, Real.div_rpow (x := ν) (y := l) hν.le hl.le,
              Real.mul_rpow hν.le h2k.le]
            simp only [Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 ^ k), Real.rpow_neg hl.le,
              Real.rpow_neg hν.le, Real.rpow_sub hl]
            have : 0 < l ^ s := by positivity
            have : 0 < l ^ r := by positivity
            have : 0 < ν ^ s := by positivity
            have : 0 < ν ^ r := by positivity
            have : 0 < ((2:ℝ) ^ k) ^ s := by positivity
            have : 0 < ((2:ℝ) ^ k) ^ r := by positivity
            field_simp
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  refine (partial_le (ν / l) s (r - s) (by positivity) (by linarith) (by linarith) N).trans ?_
  have h1 := inv_one_sub_le_two s hs
  have h2 := inv_one_sub_le (r - s) (by linarith)
  linarith


lemma sum2 (l ν r : ℝ) (hl : 0 < l) (hν : 0 < ν) (hr : 2 < r) (N : ℕ) :
    ∑ k ∈ Finset.range N, (2:ℝ) ^ k * (l + ν * 2 ^ k) ^ (-r) ≤ 6 * (l * ν) ^ (-(r / 2)) := by
  rcases le_or_gt ν l with h | h
  · have := sum1 l ν 1 r hl hν le_rfl (by linarith) N
    simp only [Real.rpow_one] at this
    refine this.trans ?_
    have h3 : 1 / (r - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h4 : l ^ (-(r - 1)) * ν ^ (-1:ℝ) ≤ (l * ν) ^ (-(r / 2)) := by
      have k1 : (l * ν) ^ (r / 2) ≤ l ^ (r - 1) * ν := by
        rw [Real.mul_rpow hl.le hν.le]
        have : ν ^ (r / 2) = ν ^ (r / 2 - 1) * ν := by
          rw [← Real.rpow_add_one hν.ne']; ring_nf
        have e3 : l ^ (r - 1) = l ^ (r / 2) * l ^ (r / 2 - 1) := by
          rw [← Real.rpow_add hl]; ring_nf
        rw [this, e3]
        have : ν ^ (r / 2 - 1) ≤ l ^ (r / 2 - 1) := Real.rpow_le_rpow hν.le h (by linarith)
        have : 0 < l ^ (r / 2) := by positivity
        have : 0 < ν := hν
        calc l ^ (r / 2) * (ν ^ (r / 2 - 1) * ν) ≤ l ^ (r / 2) * (l ^ (r / 2 - 1) * ν) := by gcongr
          _ = _ := by ring
      rw [Real.rpow_neg hl.le, Real.rpow_neg hν.le, Real.rpow_neg (by positivity), Real.rpow_one,
        ← mul_inv]
      exact inv_anti₀ (by positivity) k1
    have h5 : 0 ≤ l ^ (-(r - 1)) * ν ^ (-1:ℝ) := by positivity
    nlinarith
  · set ρ := (2:ℝ) ^ (-(r - 1)) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : 1 / (1 - ρ) ≤ 2 := inv_one_sub_le_two (r - 1) (by linarith)
    have hρlt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ k : ℕ, (2:ℝ) ^ k * (l + ν * 2 ^ k) ^ (-r) ≤ ν ^ (-r) * ρ ^ k := by
      intro k
      have h2k : (0:ℝ) < 2 ^ k := by positivity
      calc (2:ℝ) ^ k * (l + ν * 2 ^ k) ^ (-r) ≤ (2:ℝ) ^ k * (ν * 2 ^ k) ^ (-r) := by
            apply mul_le_mul_of_nonneg_left _ h2k.le
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = ν ^ (-r) * ρ ^ k := by
            rw [hρ, ← pow2_rpow, Real.mul_rpow hν.le h2k.le]
            rw [Real.rpow_neg h2k.le, Real.rpow_neg h2k.le, Real.rpow_sub h2k, Real.rpow_one]
            have : 0 < ((2:ℝ) ^ k) ^ r := by positivity
            field_simp
    refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
    rw [← Finset.mul_sum, geom_sum_eq hρlt.ne]
    have hg : (ρ ^ N - 1) / (ρ - 1) ≤ 2 := by
      rw [div_le_iff_of_neg (by linarith)]
      have : 0 ≤ ρ ^ N := by positivity
      rw [div_le_iff₀ (by linarith)] at hρ1
      nlinarith
    have hν' : ν ^ (-r) ≤ (l * ν) ^ (-(r / 2)) := by
      rw [show -r = 2 * (-(r / 2)) by ring, Real.rpow_mul hν.le]
      rw [show ν ^ (2:ℝ) = ν * ν by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    have : 0 ≤ ν ^ (-r) := by positivity
    have : 0 ≤ (ρ ^ N - 1) / (ρ - 1) := by
      apply div_nonneg_of_nonpos
      · have : ρ ^ N ≤ 1 := pow_le_one₀ hρ0.le hρlt.le
        linarith
      · linarith
    nlinarith


lemma fixed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : Ω → ℝ → ℝ) (hφ0 : ∀ᵐ ω ∂P, φ ω 0 = 0) (H₁ H₂ s r₁ r₂ Z : ℝ) (hH₁ : 0 < H₁)
    (hH₂ : 0 < H₂) (hs : 1 < s) (hr₁ : s < r₁) (hr₂ : 2 < r₂)
    (hi : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | ∃ j ∈ Finset.range (m + 1), x ≤ φ ω j} ≤ H₁ * (m : ℝ) ^ s * x ^ (-r₁))
    (hii : ∀ j : ℕ, ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | (x : EReal) ≤ GIGnBounds.Tail.supUpTo (fun u => φ ω (j + u) - φ ω j) t₀} ≤
        H₂ * t₀ ^ (r₂ / 2) * x ^ (-r₂))
    (ν l : ℝ) (hν : 0 < ν) (hl : 0 < l) (hlZ : Z ≤ l) (hlZ2 : Z ≤ (l + ν) / 2) :
    P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ l ≤ φ ω t - ν * t} ≤
      12 * (1 + 1 / (r₁ - s)) * (H₁ * 4 ^ r₁ * l ^ (-(r₁ - s)) * ν ^ (-s) +
        H₂ * 4 ^ r₂ * (l * ν) ^ (-(r₂ / 2))) := by
  set A := fun k : ℕ => {ω | ∃ t : ℝ, 2 ^ k ≤ t ∧ t ≤ 2 ^ (k + 1) ∧ l ≤ φ ω t - ν * t}
  set B := {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ l ≤ φ ω t - ν * t}
  have hsub : {ω | ∃ t : ℝ, 0 ≤ t ∧ l ≤ φ ω t - ν * t} ⊆ B ∪ ⋃ k, A k := by
    rintro ω ⟨t, ht0, ht⟩
    by_cases h1 : t ≤ 1
    · exact Or.inl ⟨t, ht0, h1, ht⟩
    · right
      push Not at h1
      have hex : ∃ k : ℕ, t ≤ 2 ^ (k + 1) := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
        exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
      classical
      set k := Nat.find hex
      have hk1 : t ≤ 2 ^ (k + 1) := Nat.find_spec hex
      have hk0 : (2:ℝ) ^ k ≤ t := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, pow_zero]; exact h1.le
        · have := Nat.find_min hex (show k - 1 < k by omega)
          push Not at this
          rw [show k - 1 + 1 = k by omega] at this
          exact this.le
      simp only [Set.mem_iUnion]
      exact ⟨k, t, hk0, hk1, ht⟩
  set b := fun k : ℕ => H₁ * ((2:ℝ) ^ (k + 1)) ^ s * ((l + ν * 2 ^ k) / 2) ^ (-r₁) +
        (2:ℝ) ^ k * (H₂ * (1:ℝ) ^ (r₂ / 2) * ((l + ν * 2 ^ k) / 2) ^ (-r₂)) with hb
  have hbk : ∀ k, b k = H₁ * 2 ^ s * 2 ^ r₁ * (((2:ℝ) ^ k) ^ s * (l + ν * 2 ^ k) ^ (-r₁)) +
      H₂ * 2 ^ r₂ * ((2:ℝ) ^ k * (l + ν * 2 ^ k) ^ (-r₂)) := by
    intro k
    have hy : 0 < l + ν * 2 ^ k := by positivity
    simp only [hb, Real.one_rpow, mul_one]
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), Real.div_rpow hy.le (by norm_num),
      Real.div_rpow hy.le (by norm_num)]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) r₁, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) r₂,
      Real.rpow_neg hy.le r₁, Real.rpow_neg hy.le r₂]
    have : (0:ℝ) < 2 ^ r₁ := by positivity
    have : (0:ℝ) < 2 ^ r₂ := by positivity
    field_simp
  have hb0 : ∀ k, 0 ≤ b k := fun k => by simp only [hb]; positivity
  have hpart : ∀ N, ∑ k ∈ Finset.range N, b k ≤
      H₁ * 2 ^ s * 2 ^ r₁ * (l ^ (-(r₁ - s)) * ν ^ (-s) * (2 + 2 * (1 + 1 / (r₁ - s)))) +
        H₂ * 2 ^ r₂ * (6 * (l * ν) ^ (-(r₂ / 2))) := by
    intro N
    simp only [hbk, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := sum1 l ν s r₁ hl hν hs.le hr₁ N
    have h2 := sum2 l ν r₂ hl hν hr₂ N
    have : 0 ≤ H₁ * 2 ^ s * 2 ^ r₁ := by positivity
    have : 0 ≤ H₂ * 2 ^ r₂ := by positivity
    gcongr
  have hsumm : Summable b := summable_of_sum_range_le hb0 hpart
  have hA : ∀ k, P.real (A k) ≤ b k := fun k =>
    pieceK P φ H₁ H₂ s r₁ r₂ Z hi hii ν l hν k
      (by have : ν ≤ ν * 2 ^ k := le_mul_of_one_le_right hν.le (one_le_pow₀ (by norm_num))
          linarith)
      (by positivity)
  have hB := piece0 P φ hφ0 H₂ r₂ Z hH₂ hr₂ (fun j t₀ h1 h2 x h3 h4 => hii j t₀ h1 h2 x h3 h4) ν l hν hl hlZ
  have htot : P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ l ≤ φ ω t - ν * t} ≤
      H₂ * (l * ν) ^ (-(r₂ / 2)) * (1 + 2 * 2 ^ (r₂ / 2)) +
      (H₁ * 2 ^ s * 2 ^ r₁ * (l ^ (-(r₁ - s)) * ν ^ (-s) * (2 + 2 * (1 + 1 / (r₁ - s)))) +
        H₂ * 2 ^ r₂ * (6 * (l * ν) ^ (-(r₂ / 2)))) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
    gcongr
    exact (real_iUnion_le P A b hb0 hsumm hA).trans (Real.tsum_le_of_sum_range_le hb0 hpart)
  refine htot.trans ?_
  -- constants
  set c := 1 / (r₁ - s) with hc
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg zero_le_one (by linarith)
  set U := l ^ (-(r₁ - s)) * ν ^ (-s) with hU
  set V := (l * ν) ^ (-(r₂ / 2)) with hV
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := by positivity
  have k1 : (2:ℝ) ^ s * 2 ^ r₁ ≤ 4 ^ r₁ := by
    rw [← Real.rpow_add (by norm_num), show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have k2 : (2:ℝ) ^ r₂ ≤ 4 ^ r₂ := Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
  have k3 : (2:ℝ) ^ (r₂ / 2) ≤ 2 ^ r₂ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have k4 : (1:ℝ) ≤ 2 ^ r₂ := Real.one_le_rpow (by norm_num) (by linarith)
  have e1 : H₁ * 2 ^ s * 2 ^ r₁ * (U * (2 + 2 * (1 + c))) ≤ 12 * (1 + c) * (H₁ * 4 ^ r₁ * U) := by
    have : H₁ * 2 ^ s * 2 ^ r₁ * (U * (2 + 2 * (1 + c))) = (2 ^ s * 2 ^ r₁) * (H₁ * U * (4 + 2 * c)) := by
      ring
    rw [this]
    have : 0 ≤ H₁ * U := by positivity
    calc (2 ^ s * 2 ^ r₁) * (H₁ * U * (4 + 2 * c)) ≤ 4 ^ r₁ * (H₁ * U * (4 + 2 * c)) := by
          gcongr
      _ ≤ 4 ^ r₁ * (H₁ * U * (12 * (1 + c))) := by
          have : (0:ℝ) ≤ 4 ^ r₁ := by positivity
          gcongr; linarith
      _ = _ := by ring
  have e2 : H₂ * V * (1 + 2 * 2 ^ (r₂ / 2)) + H₂ * 2 ^ r₂ * (6 * V) ≤ 12 * (1 + c) * (H₂ * 4 ^ r₂ * V) := by
    have : 0 ≤ H₂ * V := by positivity
    have : H₂ * V * (1 + 2 * 2 ^ (r₂ / 2)) + H₂ * 2 ^ r₂ * (6 * V) =
        H₂ * V * (1 + 2 * 2 ^ (r₂ / 2) + 6 * 2 ^ r₂) := by ring
    rw [this]
    calc H₂ * V * (1 + 2 * 2 ^ (r₂ / 2) + 6 * 2 ^ r₂) ≤ H₂ * V * (12 * 4 ^ r₂) := by
          gcongr; linarith
      _ ≤ H₂ * V * (12 * (1 + c) * 4 ^ r₂) := by
          have : (0:ℝ) ≤ 4 ^ r₂ := by positivity
          gcongr; nlinarith
      _ = _ := by ring
  nlinarith


lemma exists_of_le_supFrom (f : ℝ → ℝ) (x y : ℝ) (hy : y < x)
    (h : (x : EReal) ≤ GIGnBounds.Tail.supFrom f) : ∃ t, 0 ≤ t ∧ y ≤ f t := by
  unfold GIGnBounds.Tail.supFrom at h
  have h1 : (y : EReal) < ⨆ t : ℝ, ⨆ (_ : 0 ≤ t), ((f t : ℝ) : EReal) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hy) h
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp h1
  obtain ⟨ht0, ht1⟩ := lt_iSup_iff.mp ht
  exact ⟨t, ht0, (EReal.coe_lt_coe_iff.mp ht1).le⟩

end L11Aux
end GIGnBounds.Tail

open GIGnBounds.Tail in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : Ω → ℝ → ℝ) (hφ0 : ∀ᵐ ω ∂P, φ ω 0 = 0) (H₁ H₂ s r₁ r₂ Z : ℝ) (hH₁ : 0 < H₁)
    (hH₂ : 0 < H₂) (hs : 1 < s) (hr₁ : s < r₁) (hr₂ : 2 < r₂) (hZ : 0 ≤ Z)
    (hi : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | ∃ j ∈ Finset.range (m + 1), x ≤ φ ω j} ≤ H₁ * (m : ℝ) ^ s * x ^ (-r₁))
    (hii : ∀ j : ℕ, ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | (x : EReal) ≤ supUpTo (fun u => φ ω (j + u) - φ ω j) t₀} ≤
        H₂ * t₀ ^ (r₂ / 2) * x ^ (-r₂))
    (ν : ℝ) (hν : 0 < ν) (x : ℝ) (hx : 2 * Z ≤ x) (hx0 : 0 < x) :
    P.real {ω | (x : EReal) ≤ supFrom (fun t => φ ω t - ν * t)} ≤
      12 * (1 + 1 / (r₁ - s)) * (H₁ * 4 ^ r₁ * x ^ (-(r₁ - s)) * ν ^ (-s) +
        H₂ * 4 ^ r₂ * (x * ν) ^ (-(r₂ / 2))) := by
  set F : ℝ → ℝ := fun l => 12 * (1 + 1 / (r₁ - s)) * (H₁ * 4 ^ r₁ * l ^ (-(r₁ - s)) * ν ^ (-s) +
        H₂ * 4 ^ r₂ * (l * ν) ^ (-(r₂ / 2))) with hF
  have hcont : ContinuousAt F x := by
    simp only [hF]
    have h1 : ContinuousAt (fun l : ℝ => l ^ (-(r₁ - s))) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have h2 : ContinuousAt (fun l : ℝ => (l * ν) ^ (-(r₂ / 2))) x := by
      have := (Real.continuousAt_rpow_const (x * ν) (-(r₂ / 2)) (Or.inl (mul_pos hx0 hν).ne'))
      exact this.comp (f := fun l : ℝ => l * ν) (by fun_prop)
    fun_prop
  have hlim : Filter.Tendsto (fun ε : ℝ => F (x - ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F x)) := by
    have : Filter.Tendsto (fun ε : ℝ => x - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have : Filter.Tendsto (fun ε : ℝ => x - ε) (nhds 0) (nhds (x - 0)) :=
        tendsto_const_nhds.sub Filter.tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp this
  refine ge_of_tendsto hlim ?_
  have hpos : 0 < min ν (x / 2) := lt_min hν (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hεν : ε < ν := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hεx : ε < x / 2 := lt_of_lt_of_le hε1 (min_le_right _ _)
  have hsub : {ω | (x : EReal) ≤ GIGnBounds.Tail.supFrom (fun t => φ ω t - ν * t)} ⊆
      {ω | ∃ t : ℝ, 0 ≤ t ∧ x - ε ≤ φ ω t - ν * t} := by
    intro ω hω
    exact GIGnBounds.Tail.L11Aux.exists_of_le_supFrom _ x (x - ε) (by linarith) hω
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact GIGnBounds.Tail.L11Aux.fixed P φ hφ0 H₁ H₂ s r₁ r₂ Z hH₁ hH₂ hs hr₁ hr₂ hi hii ν (x - ε) hν (by linarith)
    (by linarith) (by linarith)
