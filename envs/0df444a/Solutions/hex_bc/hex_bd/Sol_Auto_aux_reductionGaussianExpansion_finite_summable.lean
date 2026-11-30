-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_finite_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:51:45.622736+00:00
-- url     : https://prove2.me/submissions/273d38ef-6f04-4711-a4c7-a221c235839c

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_40.hex_c3.Thm_Auto_aux_reductionGaussianExpansion_pair_summable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {α : Type*} (B : Finset α) (p : α → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : α → Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      ∑ b ∈ B, twoDimensionalGaussian
        (fun r => gaussianExpansionPair (p b) m r j) (u b) v) := by
  classical
  let F : α → (Fin 2 → ℕ) → ℝ := fun b m => gaussianExpansionWeight m *
    twoDimensionalGaussian (fun r => gaussianExpansionPair (p b) m r j) (u b) v
  have hF (b : α) (hb : b ∈ B) : Summable (F b) := by
    simpa [F] using aux_reductionGaussianExpansion_pair_summable
      (p b) (hp b hb) (u b) j v
  have hsum (s : Finset α) (hs : ∀ b ∈ s, Summable (F b)) :
      Summable (fun m => ∑ b ∈ s, F b m) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hs b (Finset.mem_insert_self b s)).add
        (ih (fun c hc => hs c (Finset.mem_insert_of_mem hc)))
  have hmain := hsum B hF
  convert hmain using 1
  funext m
  dsimp [F]
  rw [Finset.mul_sum]
end Auto
