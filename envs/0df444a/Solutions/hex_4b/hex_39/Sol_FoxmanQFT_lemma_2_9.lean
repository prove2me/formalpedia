-- Prove2me | solution 1 for FoxmanQFT.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:00:51.098712+00:00
-- url     : https://prove2.me/submissions/3ccfbde8-43aa-4fe9-843c-f19ce50b0dea

import Mathlib
import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

theorem fx_lemma_2_9 {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (bs : ι → A)
    (hdual : ∀ i j : ι, τ (bs i * b j) = if i = j then 1 else 0) (x : A) :
    x = ∑ a : ι, τ (bs a * x) • b a := by
  have h : ∀ a, τ (bs a * x) = b.repr x a := by
    intro a
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum, map_sum]
    simp [hdual]
  simp only [h]
  exact (b.sum_repr x).symm

end FoxmanQFT

theorem solution {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (bs : ι → A)
    (hdual : ∀ i j : ι, τ (bs i * b j) = if i = j then 1 else 0) (x : A) :
    x = ∑ a : ι, τ (bs a * x) • b a :=
  FoxmanQFT.fx_lemma_2_9 τ b bs hdual x
