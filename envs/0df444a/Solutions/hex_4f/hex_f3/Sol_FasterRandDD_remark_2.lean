-- Prove2me | solution 1 for FasterRandDD.remark_2
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T04:18:11.218812+00:00
-- url     : https://prove2.me/submissions/3fea8e6e-8c48-4d4e-b1f0-985ee7db75bb

import Mathlib
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

open Matrix
open scoped Kronecker
open FasterRandDD

theorem solution {s b : Type} [Fintype s] [DecidableEq s] [Fintype b] [DecidableEq b]
    (ρ : Matrix (s × b) (s × b) ℂ) (hρ : IsDensity ρ)
    (F : ℕ) (a : Fin F → ℝ) (ha : Function.Injective a)
    (Proj : Fin F → Matrix (s × b) (s × b) ℂ)
    (hProjproj : ∀ i, Proj i * Proj i = Proj i ∧ (Proj i).IsHermitian)
    (hProjorth : ∀ i j, i ≠ j → Proj i * Proj j = 0) (hProjsum : ∑ i, Proj i = 1)
    (G : Finset (Matrix s s ℂ)) (hGne : G.Nonempty)
    (hGu : ∀ g ∈ G, g ∈ Matrix.unitaryGroup s ℂ)
    (D : Matrix (s × b) (s × b) ℂ) (hD : D ∈ Matrix.unitaryGroup (s × b) ℂ) :
    let p : Fin F → ℂ := fun i =>
      (Proj i * randChannel (fun g : G => (g : Matrix s s ℂ)) D ρ).trace
    let q : Fin F → G → ℂ := fun i g =>
      (Proj i * conjChannel (liftSys b (g : Matrix s s ℂ) * D * (liftSys b (g : Matrix s s ℂ))ᴴ) ρ).trace /
        (G.card : ℂ)
    (∀ i, ∑ g, q i g = p i) ∧
      ∀ f : ℝ → ℝ, ∑ i, ∑ g, (f (a i) : ℂ) * q i g = ∑ i, (f (a i) : ℂ) * p i := by
  intro p q
  have avg (i : Fin F) : ∑ g, q i g = p i := by
    unfold p q randChannel
    rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum,
      Fintype.card_coe, smul_eq_mul, ← Finset.sum_div,div_eq_mul_inv,mul_comm]
  refine ⟨avg, fun f => Finset.sum_congr rfl ?_⟩
  intro i _
  rw [← Finset.mul_sum, avg]
