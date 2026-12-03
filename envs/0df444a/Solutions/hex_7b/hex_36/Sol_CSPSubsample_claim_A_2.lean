-- Prove2me | solution 1 for CSPSubsample.claim_A_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:47:50.819204+00:00
-- url     : https://prove2.me/submissions/0aafc98f-45df-4f79-91ff-7f17d555da44

import Mathlib
import Definitions.hex_04.hex_29.Def_CSPSubsample_probWR


open CSPSubsample

lemma cspA2_card_eq_iff {n N : ℕ} (s : Fin N → Fin n) :
    (sampleSet s).card = N ↔ Function.Injective s := by
  unfold sampleSet
  have h := Finset.card_image_iff (s := (Finset.univ : Finset (Fin N))) (f := s)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.coe_univ, Set.injOn_univ]

lemma cspA2_count_inj (n N : ℕ) :
    (Finset.univ.filter fun s : Fin N → Fin n => (sampleSet s).card = N).card =
      n.descFactorial N := by
  have : (Finset.univ.filter fun s : Fin N → Fin n => (sampleSet s).card = N) =
      (Finset.univ : Finset (Fin N ↪ Fin n)).map ⟨_, DFunLike.coe_injective⟩ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, cspA2_card_eq_iff]
    exact ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨e, he⟩ => he ▸ e.injective⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

lemma cspA2_desc_bound (n : ℕ) (hn : 1 ≤ n) : ∀ N : ℕ,
    (n : ℝ) ^ N * ((n : ℝ) - (N : ℝ) ^ 2) ≤ (n : ℝ) * (n.descFactorial N : ℝ)
  | 0 => by simp
  | N + 1 => by
    have ih := cspA2_desc_bound n hn N
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ N := by positivity
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases hN : N ≤ n
    · rw [Nat.cast_sub hN]
      have hD : (0 : ℝ) ≤ n.descFactorial N := by positivity
      have hnN : (0 : ℝ) ≤ (n : ℝ) - N := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hN
        linarith
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih hnN, mul_nonneg hpow
        (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3 + n * N + n)]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have : (n : ℝ) < N := by exact_mod_cast (by omega : n < N)
      push_cast
      nlinarith [mul_nonneg hpow (by positivity : (0 : ℝ) ≤ n)]

lemma cspA2_count_fiber {n N : ℕ} (A : Finset (Fin n)) (hA : A.card = N) :
    (Finset.univ.filter fun s : Fin N → Fin n =>
        sampleSet s = A ∧ (sampleSet s).card = N).card = N.factorial := by
  have hcard : Fintype.card (Fin N) = Fintype.card A := by simp [hA]
  have key : (Finset.univ.filter fun s : Fin N → Fin n =>
      sampleSet s = A ∧ (sampleSet s).card = N).card = Fintype.card (Fin N ≃ A) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (e : Fin N ≃ A) _ => fun i => (e i : Fin n)) ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have himg : sampleSet (fun i => (e i : Fin n)) = A := by
        ext x
        simp only [sampleSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      exact ⟨himg, by rw [himg, hA]⟩
    · intro e₁ _ e₂ _ h
      ext i
      exact congrArg Fin.val (congrFun h i)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨himg, hc⟩ := hs
      have hinj := (cspA2_card_eq_iff s).1 hc
      have hmem : ∀ i, s i ∈ A := fun i => himg ▸ by simp [sampleSet]
      let f : Fin N → A := fun i => ⟨s i, hmem i⟩
      have hf : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨fun i j h => hinj (congrArg Subtype.val h), hcard⟩
      exact ⟨Equiv.ofBijective f hf, Finset.mem_univ _, rfl⟩
  rw [key, Fintype.card_equiv (Fintype.equivOfCardEq hcard), Fintype.card_fin]

theorem solution (n N : ℕ) (hn : 1 ≤ n) :
    1 - (N : ℝ) ^ 2 / n ≤ CSPSubsample.probWR n N (fun s => (CSPSubsample.sampleSet s).card = N) ∧
      (N ≤ n → ∀ A : Finset (Fin n),
        ((Finset.univ.filter fun s : Fin N → Fin n =>
            CSPSubsample.sampleSet s = A ∧ (CSPSubsample.sampleSet s).card = N).card : ℝ) /
          ((Finset.univ.filter fun s : Fin N → Fin n =>
            (CSPSubsample.sampleSet s).card = N).card : ℝ) =
        if A.card = N then 1 / (n.choose N : ℝ) else 0) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · unfold probWR
    rw [cspA2_count_inj]
    have hpow : (0 : ℝ) < (n : ℝ) ^ N := by positivity
    rw [le_div_iff₀ hpow, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add,
      ← sub_le_iff_le_add', le_div_iff₀ hnpos]
    have := cspA2_desc_bound n hn N
    nlinarith
  · intro hNn A
    rw [cspA2_count_inj]
    split_ifs with hA
    · rw [cspA2_count_fiber A hA, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have h1 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      field_simp
    · have : (Finset.univ.filter fun s : Fin N → Fin n =>
          sampleSet s = A ∧ (sampleSet s).card = N) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2
        exact hA (h1 ▸ h2)
      rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
