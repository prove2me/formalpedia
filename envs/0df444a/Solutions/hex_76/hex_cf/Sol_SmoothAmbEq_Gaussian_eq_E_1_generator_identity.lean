-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.eq_E_1_generator_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:57:37.852377+00:00
-- url     : https://prove2.me/submissions/e47ad9e4-4359-4bee-8dc1-2a6e4612aaaf

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open Set
open SmoothAmbEq.Gaussian

namespace GenId

theorem gen_identity (M : Model) (f : ℝ → ℝ → ℝ) (fβ : ℝ → ℝ) (z p t x β ft fββ : ℝ)
    (ht : t ∈ Icc 0 M.T) (hft : HasDerivWithinAt (fun s => f s β) ft (Icc 0 M.T) t)
    (hfβ : ∀ b, HasDerivAt (fun b' => f t b') (fβ b) b) (hfββ : HasDerivAt fβ fββ β) :
    gen M z p (fun s y b => -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * y + f s b))
        t x β
      = -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - t)) * x + f t β) *
        (ft - M.k * Real.exp (M.r * (M.T - t)) * p * (z - M.r)
          + M.ζ t / M.σ ^ 2 * (z - β) * fβ β
          + 1 / 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - t)) * M.σ ^ 2 * p ^ 2
          + 1 / 2 * (M.ζ t ^ 2 / M.σ ^ 2) * (fββ + fβ β ^ 2)
          - M.k * Real.exp (M.r * (M.T - t)) * M.ζ t * p * fβ β) := by
  set g := fun s y b => -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * y + f s b)
    with hg
  set E := Real.exp (M.r * (M.T - t)) with hE
  have hE2 : Real.exp (2 * M.r * (M.T - t)) = E ^ 2 := by
    rw [hE, sq, ← Real.exp_add]; congr 1; ring
  -- time derivative
  have hdt : HasDerivWithinAt (fun s => g s x β)
      (g t x β * (M.k * M.r * E * x + ft)) (Icc 0 M.T) t := by
    have h1 : HasDerivAt (fun s => Real.exp (M.r * (M.T - s))) (E * (-M.r)) t := by
      have := (((hasDerivAt_id' t).const_sub M.T).const_mul M.r).exp
      refine this.congr_deriv ?_
      simp [hE]
    have h2 := ((h1.hasDerivWithinAt (s := Icc 0 M.T)).const_mul (-M.k)).mul_const x
    have h3 := ((h2.add hft).exp).const_mul (-(1 / M.k))
    refine h3.congr_deriv ?_
    simp only [hg, Pi.add_apply]; ring
  have Dt : derivWithin (fun s => g s x β) (Icc 0 M.T) t = g t x β * (M.k * M.r * E * x + ft) :=
    hdt.derivWithin (uniqueDiffOn_Icc M.hT t ht)
  -- x derivatives
  have dx : ∀ y b : ℝ, HasDerivAt (fun y => g t y b) (g t y b * (-M.k * E)) y := by
    intro y b
    have := ((((hasDerivAt_id' y).const_mul (-M.k * E)).add_const (f t b)).exp).const_mul
      (-(1 / M.k))
    refine this.congr_deriv ?_
    simp only [hg, hE]; ring
  have Dx : ∀ b : ℝ, deriv (fun y => g t y b) = fun y => g t y b * (-M.k * E) :=
    fun b => funext fun y => (dx y b).deriv
  -- β derivatives
  have db : ∀ y b : ℝ, HasDerivAt (fun b => g t y b) (g t y b * fβ b) b := by
    intro y b
    have := ((((hfβ b).const_add (-M.k * E * y)).exp).const_mul (-(1 / M.k)))
    refine this.congr_deriv ?_
    simp only [hg, hE]; ring
  have Db : ∀ y : ℝ, deriv (fun b => g t y b) = fun b => g t y b * fβ b :=
    fun y => funext fun b => (db y b).deriv
  have Dxx : deriv (fun y => deriv (fun y' => g t y' β) y) x = g t x β * (-M.k * E) * (-M.k * E) := by
    rw [Dx β]; exact ((dx x β).mul_const _).deriv
  have Dbb : deriv (fun b => deriv (fun b' => g t x b') b) β
      = g t x β * fβ β * fβ β + g t x β * fββ := by
    rw [Db x]; exact ((db x β).mul hfββ).deriv
  have Dxb : deriv (fun b => deriv (fun y => g t y b) x) β = g t x β * fβ β * (-M.k * E) := by
    have e : (fun b => deriv (fun y => g t y b) x) = fun b => g t x b * (-M.k * E) :=
      funext fun b => (dx x b).deriv
    rw [e]; exact ((db x β).mul_const _).deriv
  have Dβ : deriv (fun b => g t x b) β = g t x β * fβ β := (db x β).deriv
  have Dx1 : deriv (fun y => g t y β) x = g t x β * (-M.k * E) := (dx x β).deriv
  simp only [gen]
  rw [Dt, Dx1, Dβ, Dxx, Dbb, Dxb, hE2]
  have hgt : g t x β = -(1 / M.k) * Real.exp (-M.k * E * x + f t β) := rfl
  rw [← hgt]
  ring

end GenId

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (f : ℝ → ℝ → ℝ) (fβ : ℝ → ℝ)
    (z p t x β ft fββ : ℝ) (ht : t ∈ Icc 0 M.T)
    (hft : HasDerivWithinAt (fun s => f s β) ft (Icc 0 M.T) t)
    (hfβ : ∀ b, HasDerivAt (fun b' => f t b') (fβ b) b) (hfββ : HasDerivAt fβ fββ β) :
    gen M z p (fun s y b => -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * y + f s b))
        t x β
      = -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - t)) * x + f t β) *
        (ft - M.k * Real.exp (M.r * (M.T - t)) * p * (z - M.r)
          + M.ζ t / M.σ ^ 2 * (z - β) * fβ β
          + 1 / 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - t)) * M.σ ^ 2 * p ^ 2
          + 1 / 2 * (M.ζ t ^ 2 / M.σ ^ 2) * (fββ + fβ β ^ 2)
          - M.k * Real.exp (M.r * (M.T - t)) * M.ζ t * p * fβ β) :=
  GenId.gen_identity M f fβ z p t x β ft fββ ht hft hfβ hfββ
