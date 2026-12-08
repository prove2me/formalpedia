-- Prove2me | solution 1 for SparseTCount.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:17:47.73082+00:00
-- url     : https://prove2.me/submissions/1183206b-a795-470c-b486-618c1db55057

import Mathlib

namespace Sol

open Classical in
lemma weight_sum {S : Type} [Fintype S] (f : S → Bool) :
    ∑ w : S → Bool, (81 / 256 : ℝ) ^ hammingDist f w = (337 / 256 : ℝ) ^ Fintype.card S := by
  have h1 : ∀ w : S → Bool, (81 / 256 : ℝ) ^ hammingDist f w =
      ∏ x, (if f x ≠ w x then (81 / 256 : ℝ) else 1) := by
    intro w
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  simp_rw [h1]
  have h2 := (Fintype.prod_sum (fun (x : S) (b : Bool) =>
    (if f x ≠ b then (81 / 256 : ℝ) else 1))).symm
  rw [h2]
  have h3 : ∀ x : S, ∑ b : Bool, (if f x ≠ b then (81 / 256 : ℝ) else 1) = 337 / 256 := by
    intro x
    rw [Fintype.sum_bool]
    cases f x <;> norm_num
  simp_rw [h3]
  rw [Finset.prod_const, Finset.card_univ]

open Classical in
lemma ball_bound {S : Type} [Fintype S] (f : S → Bool) :
    (((Finset.univ : Finset (S → Bool)).filter
        (fun w => 4 * hammingDist f w ≤ Fintype.card S)).card : ℝ) *
      (3 / 4 : ℝ) ^ Fintype.card S ≤ (337 / 256 : ℝ) ^ Fintype.card S := by
  rw [← weight_sum f, ← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _w ∈ (Finset.univ : Finset (S → Bool)).filter
          (fun w => 4 * hammingDist f w ≤ Fintype.card S), (3 / 4 : ℝ) ^ Fintype.card S
      ≤ ∑ w ∈ (Finset.univ : Finset (S → Bool)).filter
          (fun w => 4 * hammingDist f w ≤ Fintype.card S), (81 / 256 : ℝ) ^ hammingDist f w := by
        apply Finset.sum_le_sum
        intro w hw
        have hw' := (Finset.mem_filter.1 hw).2
        calc (3 / 4 : ℝ) ^ Fintype.card S ≤ (3 / 4 : ℝ) ^ (4 * hammingDist f w) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hw'
          _ = (81 / 256 : ℝ) ^ hammingDist f w := by rw [pow_mul]; norm_num
    _ ≤ ∑ w : S → Bool, (81 / 256 : ℝ) ^ hammingDist f w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)

open Classical in
lemma bin (S : Type) [Fintype S] :
    ∃ C : Finset (S → Bool),
      (∀ f ∈ C, ∀ g ∈ C, f ≠ g → Fintype.card S ≤ 4 * hammingDist f g) ∧
      2 ^ Fintype.card S ≤ C.card ^ 8 := by
  set s := Fintype.card S with hs
  let valid : Finset (S → Bool) → Prop :=
    fun C => ∀ f ∈ C, ∀ g ∈ C, f ≠ g → s ≤ 4 * hammingDist f g
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (S → Bool))).filter valid) Finset.card
    ⟨∅, by simp [valid]⟩
  have hCv : valid C := (Finset.mem_filter.1 hC).2
  have cover : ∀ w : S → Bool, ∃ f ∈ C, 4 * hammingDist f w ≤ s := by
    intro w
    by_contra hcon
    push Not at hcon
    have hwC : w ∉ C := by
      intro hw
      have := hcon w hw
      simp at this
    have hval : valid (insert w C) := by
      intro f hf g hg hne
      rcases Finset.mem_insert.1 hf with h1 | hf <;> rcases Finset.mem_insert.1 hg with h2 | hg
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, hammingDist_comm]; exact (hcon g hg).le
      · rw [h2]; exact (hcon f hf).le
      · exact hCv f hf g hg hne
    have := hmax (insert w C) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hval⟩)
    rw [Finset.card_insert_of_notMem hwC] at this
    omega
  refine ⟨C, hCv, ?_⟩
  have hcount : (2 : ℝ) ^ s ≤ ∑ f ∈ C,
      (((Finset.univ : Finset (S → Bool)).filter (fun w => 4 * hammingDist f w ≤ s)).card : ℝ) := by
    have h1 : (Finset.univ : Finset (S → Bool)) ⊆
        C.biUnion (fun f => (Finset.univ : Finset (S → Bool)).filter
          (fun w => 4 * hammingDist f w ≤ s)) := by
      intro w _
      obtain ⟨f, hf, hfw⟩ := cover w
      exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfw⟩⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at h2
    exact_mod_cast h2
  have h3 : (2 : ℝ) ^ s * (3 / 4 : ℝ) ^ s ≤ (C.card : ℝ) * (337 / 256 : ℝ) ^ s := by
    calc (2 : ℝ) ^ s * (3 / 4 : ℝ) ^ s
        ≤ (∑ f ∈ C, (((Finset.univ : Finset (S → Bool)).filter
            (fun w => 4 * hammingDist f w ≤ s)).card : ℝ)) * (3 / 4 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = ∑ f ∈ C, (((Finset.univ : Finset (S → Bool)).filter
            (fun w => 4 * hammingDist f w ≤ s)).card : ℝ) * (3 / 4 : ℝ) ^ s :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _f ∈ C, (337 / 256 : ℝ) ^ s := Finset.sum_le_sum fun f _ => ball_bound f
      _ = (C.card : ℝ) * (337 / 256 : ℝ) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : (384 / 337 : ℝ) ^ s ≤ (C.card : ℝ) := by
    have e : (2 : ℝ) ^ s * (3 / 4 : ℝ) ^ s = (384 / 337 : ℝ) ^ s * (337 / 256 : ℝ) ^ s := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [e] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  have h5 : (2 : ℝ) ^ s ≤ (C.card : ℝ) ^ 8 := by
    calc (2 : ℝ) ^ s ≤ ((384 / 337 : ℝ) ^ 8) ^ s :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) s
      _ = ((384 / 337 : ℝ) ^ s) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (C.card : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h4 8
  exact_mod_cast h5

end Sol

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ (S : Type) [Fintype S] [DecidableEq S] (m : ℕ), 1 ≤ m →
        ∃ 𝒞 : Finset (S → Fin m → Bool),
          (∀ f ∈ 𝒞, ∀ g ∈ 𝒞, f ≠ g → (Fintype.card S : ℝ) / 4 ≤ hammingDist f g) ∧
          c * (Fintype.card S : ℝ) * m ≤ Real.logb 2 𝒞.card := by
  classical
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro S _ _ m hm
  obtain ⟨C, hC, hcard⟩ := Sol.bin S
  let Φ : (Fin m → S → Bool) → (S → Fin m → Bool) := fun g x j => g j x
  have hΦ : Function.Injective Φ := by
    intro g g' h
    funext j x
    exact congrFun (congrFun h x) j
  refine ⟨(Fintype.piFinset fun _ : Fin m => C).image Φ, ?_, ?_⟩
  · intro f hf f' hf' hne
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hf'
    have hgg : g ≠ g' := fun h => hne (by rw [h])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hgg
    have h1 := hC (g j) (Fintype.mem_piFinset.1 hg j) (g' j) (Fintype.mem_piFinset.1 hg' j) hj
    have h2 : hammingDist (g j) (g' j) ≤ hammingDist (Φ g) (Φ g') := by
      unfold hammingDist
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro h
      exact hx (congrFun h j)
    have h3 : (Fintype.card S : ℝ) ≤ 4 * (hammingDist (Φ g) (Φ g') : ℝ) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 4 h2)
    linarith
  · rw [Finset.card_image_of_injective _ hΦ, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow]
    have hCpos : 0 < C.card := by
      rcases Nat.eq_zero_or_pos C.card with h | h
      · rw [h] at hcard; simp at hcard
      · exact h
    have h1 : (2 : ℝ) ^ Fintype.card S ≤ (C.card : ℝ) ^ 8 := by exact_mod_cast hcard
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast at h2
    nlinarith
