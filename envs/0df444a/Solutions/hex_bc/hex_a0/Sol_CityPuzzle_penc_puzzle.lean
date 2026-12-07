-- Prove2me | solution 1 for CityPuzzle.penc_puzzle
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:01:34.376971+00:00
-- url     : https://prove2.me/submissions/f92fb658-acc6-456b-a366-9c1676face88

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CityPuzzleSol3
open CityPuzzle

variable {K M C : Type} [Fintype K] [Fintype M] [Fintype C]

lemma le_one_of_dist {α : Type*} [Fintype α] (p : α → ℝ) (hp : IsDist p) (a : α) : p a ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ a)

lemma valid [Nonempty K] [Nonempty M] (E : SKE K M C) (hE : E.IsValid) :
    (puzzleOfSKE E).IsValid := by
  refine ⟨⟨fun p => mul_nonneg (by positivity) ((hE.1 _ _).1 _), ?_⟩,
    fun k s => ⟨(hE.2 _ _).1 _, le_one_of_dist _ (hE.2 _ _) _⟩⟩
  simp only [puzzleOfSKE, Fintype.sum_prod_type, ← Finset.mul_sum]
  have : ∀ m : M, ∑ c : C, ∑ k : K, E.enc k m c = Fintype.card K := by
    intro m; rw [Finset.sum_comm]; simp [(hE.1 _ _).2, Finset.card_univ]
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [this, Finset.card_univ]
  field_simp

lemma corr (E : SKE K M C) : (puzzleOfSKE E).correctness = E.correctness := by
  simp only [Puzzle.correctness, SKE.correctness, puzzleOfSKE, avg, Fintype.sum_prod_type,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma dist_prob (E : SKE K M C) (hE : E.IsValid) (A : M × C → K → ℝ) (hA : IsKernel A)
    (m₀ : M) : IsProbFn (skeDist E A m₀) := by
  intro c
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg ((hA _).1 k) ((hE.2 _ _).1 _), ?_⟩
  calc skeDist E A m₀ c ≤ ∑ k', A (m₀, c) k' * 1 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (le_one_of_dist _ (hE.2 _ _) _) ((hA _).1 k)
    _ = 1 := by simp [(hA _).2]

lemma avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, mul_add]

lemma avg_mono {α : Type*} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)

lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) : avg (fun _ : α => r) = r := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, Finset.card_univ]

lemma adv [Nonempty K] [Nonempty M] (E : SKE K M C) (hE : E.IsValid) (A : M × C → K → ℝ)
    (hA : IsKernel A) : puzAdv (puzzleOfSKE E) A ≤
        avg (fun m₀ : M => avg (fun m₁ : M => encAdv E m₀ m₁ (skeDist E A m₀))) +
          (Fintype.card K : ℝ) / Fintype.card M := by
  set D := skeDist E A with hD
  let real : M → ℝ := fun m₀ => avg (fun k : K => ∑ c, E.enc k m₀ c * D m₀ c)
  let ideal : M → M → ℝ := fun m₀ m₁ => avg (fun k : K => ∑ c, E.enc k m₁ c * D m₀ c)
  have hreal : puzAdv (puzzleOfSKE E) A = avg real := by
    simp only [puzAdv, puzzleOfSKE, avg, real, hD, skeDist, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    ring_nf
  have henc : ∀ m₀ m₁, encAdv E m₀ m₁ (D m₀) = |real m₀ - ideal m₀ m₁| := by
    intro m₀ m₁
    simp only [encAdv, real, ideal, avg, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have hsumD : ∀ c, ∑ m₀, D m₀ c ≤ Fintype.card K := by
    intro c
    calc ∑ m₀, D m₀ c ≤ ∑ m₀ : M, ∑ k' : K, E.dec k' c m₀ :=
          Finset.sum_le_sum fun m₀ _ => Finset.sum_le_sum fun k _ => by
            have h1 := le_one_of_dist _ (hA (m₀, c)) k
            nlinarith [(hE.2 k c).1 m₀]
      _ = Fintype.card K := by rw [Finset.sum_comm]; simp [(hE.2 _ _).2, Finset.card_univ]
  have hideal : avg (fun m₀ => avg (fun m₁ => ideal m₀ m₁)) ≤
      (Fintype.card K : ℝ) / Fintype.card M := by
    have heq : avg (fun m₀ => avg (fun m₁ => ideal m₀ m₁)) =
        ((Fintype.card M : ℝ))⁻¹ * ((Fintype.card M : ℝ))⁻¹ * ((Fintype.card K : ℝ))⁻¹ *
          ∑ m₁, ∑ k, ∑ c, E.enc k m₁ c * ∑ m₀, D m₀ c := by
      simp only [avg, ideal, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun m₀ _ => ?_
      ring
    rw [heq]
    have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb : ∑ m₁, ∑ k, ∑ c, E.enc k m₁ c * ∑ m₀, D m₀ c ≤
        ∑ m₁ : M, ∑ k : K, ∑ c, E.enc k m₁ c * Fintype.card K :=
      Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hsumD c) ((hE.1 _ _).1 _)
    have hs : ∑ m₁ : M, ∑ k : K, ∑ c, E.enc k m₁ c * (Fintype.card K : ℝ) =
        Fintype.card M * Fintype.card K * Fintype.card K := by
      simp only [← Finset.sum_mul, (hE.1 _ _).2]
      simp [Finset.card_univ]
    calc _ ≤ ((Fintype.card M : ℝ))⁻¹ * ((Fintype.card M : ℝ))⁻¹ *
          ((Fintype.card K : ℝ))⁻¹ * (Fintype.card M * Fintype.card K * Fintype.card K) := by
          rw [← hs]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp
  rw [hreal]
  calc avg real = avg (fun m₀ => avg (fun m₁ : M => real m₀)) := by simp only [avg_const]
    _ ≤ avg (fun m₀ => avg (fun m₁ => encAdv E m₀ m₁ (D m₀) + ideal m₀ m₁)) :=
        avg_mono _ _ fun m₀ => avg_mono _ _ fun m₁ => by
          rw [henc]; have := le_abs_self (real m₀ - ideal m₀ m₁); linarith
    _ = avg (fun m₀ => avg (fun m₁ => encAdv E m₀ m₁ (D m₀))) +
          avg (fun m₀ => avg (fun m₁ => ideal m₀ m₁)) := by
        simp only [avg_add]
    _ ≤ _ := by linarith

end CityPuzzleSol3

open CityPuzzle in
theorem solution {K M C : Type} [Fintype K] [Fintype M] [Fintype C] [Nonempty K]
    [Nonempty M] (E : SKE K M C) (hE : E.IsValid) (A : M × C → K → ℝ) (hA : IsKernel A) :
    (puzzleOfSKE E).IsValid ∧ (puzzleOfSKE E).correctness = E.correctness ∧
      (∀ m₀, IsProbFn (skeDist E A m₀)) ∧
      puzAdv (puzzleOfSKE E) A ≤
        avg (fun m₀ : M => avg (fun m₁ : M => encAdv E m₀ m₁ (skeDist E A m₀))) +
          (Fintype.card K : ℝ) / Fintype.card M :=
  ⟨CityPuzzleSol3.valid E hE, CityPuzzleSol3.corr E, CityPuzzleSol3.dist_prob E hE A hA,
    CityPuzzleSol3.adv E hE A hA⟩

#print axioms solution
