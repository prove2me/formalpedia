-- Prove2me | solution 1 for FuzzyGames.TUCore.piV_smallest
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T19:27:53.852643+00:00
-- url     : https://prove2.me/submissions/bee19fd4-feb1-4b61-bff3-d85418567bd0

import Mathlib
import Definitions.hex_91.hex_84.Def_FuzzyGames_TUCore_Basic
set_option autoImplicit false
namespace FuzzyGames.TUCore

section aux
variable {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ)

lemma bal_nonempty (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    (FuzzyGames.NTUCore.balances 𝒞 τ).Nonempty := by
  classical
  refine ⟨fun A => ∑ j, if A = {j} then τ j else 0, ?_, ?_, ?_⟩
  · intro A
    exact Finset.sum_nonneg (fun j _ => by split_ifs; exact hτ j; exact le_rfl)
  · intro A hA
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro rfl
    exact hA (𝒞.singleton_mem j)
  · intro i
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq', Finset.mem_filter, 𝒞.singleton_mem]

lemma bal_le (τ : Fin n → ℝ) (hτ : 0 ≤ τ) (m : Finset (Fin n) → ℝ)
    (hm : m ∈ FuzzyGames.NTUCore.balances 𝒞 τ) (A : Finset (Fin n)) (hA : A ∈ 𝒞.C) :
    m A ≤ ∑ j, τ j := by
  obtain ⟨hm0, hm1, hm2⟩ := hm
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hA
    exact 𝒞.empty_not_mem hA
  obtain ⟨i, hi⟩ := hne
  calc m A ≤ ∑ B ∈ 𝒞.C.filter (fun B => i ∈ B), m B :=
        Finset.single_le_sum (f := m) (fun B _ => hm0 B) (Finset.mem_filter.2 ⟨hA, hi⟩)
    _ = τ i := hm2 i
    _ ≤ ∑ j, τ j := Finset.single_le_sum (f := τ) (fun j _ => hτ j) (Finset.mem_univ i)

lemma bdd (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    BddAbove ((fun m => ∑ A ∈ 𝒞.C, m A * v A) '' FuzzyGames.NTUCore.balances 𝒞 τ) := by
  refine ⟨∑ A ∈ 𝒞.C, (∑ j, τ j) * |v A|, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  apply Finset.sum_le_sum
  intro A hA
  have h1 := bal_le 𝒞 τ hτ m hm A hA
  have h0 := hm.1 A
  calc m A * v A ≤ m A * |v A| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

lemma le_piV (τ : Fin n → ℝ) (hτ : 0 ≤ τ) (m : Finset (Fin n) → ℝ)
    (hm : m ∈ FuzzyGames.NTUCore.balances 𝒞 τ) :
    ∑ A ∈ 𝒞.C, m A * v A ≤ piV 𝒞 v τ :=
  le_csSup (bdd 𝒞 v τ hτ) ⟨m, hm, rfl⟩

lemma piV_le (τ : Fin n → ℝ) (hτ : 0 ≤ τ) (b : ℝ)
    (h : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ, ∑ A ∈ 𝒞.C, m A * v A ≤ b) :
    piV 𝒞 v τ ≤ b :=
  csSup_le ((bal_nonempty 𝒞 τ hτ).image _) (by rintro _ ⟨m, hm, rfl⟩; exact h m hm)

lemma piV_add (τ σ : Fin n → ℝ) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    piV 𝒞 v τ + piV 𝒞 v σ ≤ piV 𝒞 v (τ + σ) := by
  have hτσ : 0 ≤ τ + σ := add_nonneg hτ hσ
  have key : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ, ∀ m' ∈ FuzzyGames.NTUCore.balances 𝒞 σ,
      ∑ A ∈ 𝒞.C, m A * v A + ∑ A ∈ 𝒞.C, m' A * v A ≤ piV 𝒞 v (τ + σ) := by
    intro m hm m' hm'
    have hmem : m + m' ∈ FuzzyGames.NTUCore.balances 𝒞 (τ + σ) := by
      refine ⟨fun A => ?_, fun A hA => ?_, fun i => ?_⟩
      · simpa using add_nonneg (hm.1 A) (hm'.1 A)
      · simp [hm.2.1 A hA, hm'.2.1 A hA]
      · simp [Finset.sum_add_distrib, hm.2.2 i, hm'.2.2 i]
    have h := le_piV 𝒞 v _ hτσ _ hmem
    simpa [add_mul, Finset.sum_add_distrib] using h
  have h1 : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ,
      ∑ A ∈ 𝒞.C, m A * v A ≤ piV 𝒞 v (τ + σ) - piV 𝒞 v σ := by
    intro m hm
    have : piV 𝒞 v σ ≤ piV 𝒞 v (τ + σ) - ∑ A ∈ 𝒞.C, m A * v A :=
      piV_le 𝒞 v σ hσ _ (fun m' hm' => by linarith [key m hm m' hm'])
    linarith
  have := piV_le 𝒞 v τ hτ _ h1
  linarith

lemma piV_smul (t : ℝ) (ht : 0 ≤ t) (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    t * piV 𝒞 v τ ≤ piV 𝒞 v (t • τ) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    have hm : (0 : Finset (Fin n) → ℝ) ∈ FuzzyGames.NTUCore.balances 𝒞 (0 • τ) := by
      refine ⟨fun A => le_rfl, fun A _ => rfl, fun i => by simp⟩
    have := le_piV 𝒞 v _ (by simp) _ hm
    simpa using this
  · have hτ' : 0 ≤ t • τ := smul_nonneg ht hτ
    have key : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ,
        t * ∑ A ∈ 𝒞.C, m A * v A ≤ piV 𝒞 v (t • τ) := by
      intro m hm
      have hmem : t • m ∈ FuzzyGames.NTUCore.balances 𝒞 (t • τ) := by
        refine ⟨fun A => ?_, fun A hA => ?_, fun i => ?_⟩
        · simpa using mul_nonneg ht (hm.1 A)
        · simp [hm.2.1 A hA]
        · simp [← Finset.mul_sum, hm.2.2 i]
      have h := le_piV 𝒞 v _ hτ' _ hmem
      simpa [mul_assoc, Finset.mul_sum] using h
    have := piV_le 𝒞 v τ hτ (piV 𝒞 v (t • τ) / t)
      (fun m hm => by rw [le_div_iff₀ h]; linarith [key m hm])
    rw [le_div_iff₀ h] at this
    linarith

end aux

lemma piV_smul_eq {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ)
    (t : ℝ) (ht : 0 < t) (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    piV 𝒞 v (t • τ) = t * piV 𝒞 v τ := by
  have h1 := piV_smul 𝒞 v t ht.le τ hτ
  have h2 := piV_smul 𝒞 v t⁻¹ (inv_pos.2 ht).le (t • τ) (smul_nonneg ht.le hτ)
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 ht.le
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h3
  linarith

lemma piV_concave {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) (piV 𝒞 v) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h1 := piV_smul 𝒞 v a ha x hx'
  have h2 := piV_smul 𝒞 v b hb y hy'
  have h3 := piV_add 𝒞 v (a • x) (b • y) (smul_nonneg ha hx') (smul_nonneg hb hy')
  simp only [smul_eq_mul]
  linarith

lemma piV_coal {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) (hA : A ∈ 𝒞.C) :
    v A ≤ piV 𝒞 v (FuzzyGames.NTUCore.coal A) := by
  classical
  have hτ : 0 ≤ FuzzyGames.NTUCore.coal A := by
    intro i; simp only [FuzzyGames.NTUCore.coal, Pi.zero_apply]; split_ifs <;> norm_num
  have hm : (fun B => if B = A then (1 : ℝ) else 0) ∈
      FuzzyGames.NTUCore.balances 𝒞 (FuzzyGames.NTUCore.coal A) := by
    refine ⟨fun B => by dsimp only; split_ifs <;> norm_num, fun B hB => ?_, fun i => ?_⟩
    · dsimp only; rw [if_neg]; rintro rfl; exact hB hA
    · simp [Finset.sum_ite_eq', hA, FuzzyGames.NTUCore.coal, Finset.mem_filter]
  have := le_piV 𝒞 v _ hτ _ hm
  simpa [Finset.sum_ite_eq', hA] using this

lemma w_zero {n : ℕ} (w : (Fin n → ℝ) → ℝ)
    (hh : ∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → w (t • τ) = t * w τ) : w 0 = 0 := by
  have := hh 2 (by norm_num) 0 le_rfl
  rw [smul_zero] at this
  linarith

lemma w_add {n : ℕ} (w : (Fin n → ℝ) → ℝ) (hc : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) w)
    (hh : ∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → w (t • τ) = t * w τ)
    (x y : Fin n → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : w x + w y ≤ w (x + y) := by
  have h := hc.2 (show x ∈ Set.Ici (0 : Fin n → ℝ) from hx) (show y ∈ Set.Ici (0 : Fin n → ℝ) from hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e : x + y = (2 : ℝ) • ((1/2 : ℝ) • x + (1/2 : ℝ) • y) := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  have hn : 0 ≤ (1/2 : ℝ) • x + (1/2 : ℝ) • y :=
    add_nonneg (smul_nonneg (by norm_num) hx) (smul_nonneg (by norm_num) hy)
  rw [e, hh 2 (by norm_num) _ hn]
  simp only [smul_eq_mul] at h
  linarith

lemma w_sum {n : ℕ} (w : (Fin n → ℝ) → ℝ) (hc : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) w)
    (hh : ∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → w (t • τ) = t * w τ)
    {ι : Type*} (S : Finset ι) (u : ι → Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ i ∈ S, w (u i) ≤ w (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [w_zero w hh]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := w_add w hc hh (u a) (∑ i ∈ S, u i) (hu a) (Finset.sum_nonneg (fun i _ => hu i))
    linarith

lemma piV_min {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ)
    (w : (Fin n → ℝ) → ℝ) (hc : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) w)
    (hh : ∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → w (t • τ) = t * w τ)
    (hv : ∀ A ∈ 𝒞.C, w (FuzzyGames.NTUCore.coal A) ≥ v A) (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    piV 𝒞 v τ ≤ w τ := by
  refine piV_le 𝒞 v τ hτ _ (fun m hm => ?_)
  have hcn : ∀ A, 0 ≤ FuzzyGames.NTUCore.coal (n := n) A := by
    intro A i; simp only [FuzzyGames.NTUCore.coal, Pi.zero_apply]; split_ifs <;> norm_num
  have hτe : τ = ∑ A ∈ 𝒞.C, m A • FuzzyGames.NTUCore.coal A := by
    funext i
    have := hm.2.2 i
    rw [← this, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    simp [FuzzyGames.NTUCore.coal]
  have hs := w_sum w hc hh 𝒞.C (fun A => m A • FuzzyGames.NTUCore.coal A)
    (fun A => smul_nonneg (hm.1 A) (hcn A))
  rw [← hτe] at hs
  refine le_trans (Finset.sum_le_sum (fun A hA => ?_)) hs
  have h0 := hm.1 A
  have hvA := hv A hA
  rcases h0.eq_or_lt with h | h
  · rw [← h, zero_smul, w_zero w hh]; simp
  · rw [hh _ h _ (hcn A)]
    exact mul_le_mul_of_nonneg_left hvA h0

end FuzzyGames.TUCore

theorem solution {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ) :
    (ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) (FuzzyGames.TUCore.piV 𝒞 v) ∧
      ∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → FuzzyGames.TUCore.piV 𝒞 v (t • τ) = t * FuzzyGames.TUCore.piV 𝒞 v τ) ∧
    (∀ A ∈ 𝒞.C, FuzzyGames.TUCore.piV 𝒞 v (FuzzyGames.NTUCore.coal A) ≥ v A) ∧
    (∀ w : (Fin n → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) w →
      (∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → w (t • τ) = t * w τ) →
      (∀ A ∈ 𝒞.C, w (FuzzyGames.NTUCore.coal A) ≥ v A) →
      ∀ τ : Fin n → ℝ, 0 ≤ τ → FuzzyGames.TUCore.piV 𝒞 v τ ≤ w τ) :=
  ⟨⟨FuzzyGames.TUCore.piV_concave 𝒞 v, fun t ht τ hτ => FuzzyGames.TUCore.piV_smul_eq 𝒞 v t ht τ hτ⟩,
    fun A hA => FuzzyGames.TUCore.piV_coal 𝒞 v A hA,
    fun w hc hh hv τ hτ => FuzzyGames.TUCore.piV_min 𝒞 v w hc hh hv τ hτ⟩
