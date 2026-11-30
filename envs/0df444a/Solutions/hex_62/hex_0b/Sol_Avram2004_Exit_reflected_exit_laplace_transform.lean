-- Prove2me | solution 1 for Avram2004.Exit.reflected_exit_laplace_transform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:06:07.603605+00:00
-- url     : https://prove2.me/submissions/20a29fac-cd0a-47d6-aa4c-ea1c8e5066b4

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_64.hex_a6.Thm_Avram2004_EX_S_exists_filtration
import Theorems.hex_05.hex_01.Thm_Avram2004_EX_S_C_all
import Theorems.hex_38.hex_23.Thm_Avram2004_EX_S_tilt
import Theorems.hex_24.hex_82.Thm_Avram2004_EX_S_W_diff
import Theorems.hex_14.hex_84.Thm_Avram2004_EX_S_W0_diff


set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.MAIN

open Avram2004.Markov92562e40 Avram2004.EX

theorem alg (E1 E2 Ek A B C D : ℝ) (hE : E1 * E2 = Ek) (hk : Ek ≠ 0) :
    E1 * (E2 * A - E2 * B * (Ek * C) / (Ek * D)) = Ek * (A - B * C / D) := by
  rw [mul_div_assoc, mul_div_mul_left C D hk, ← hE]; ring

theorem main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Exit.IsSNLevy P X) (hS : Shared.Standing P X)
    (s x k u v : ℝ) (hxs : x ≤ s) (hk : 0 < k) (hu : 0 ≤ u)
    (hv : Integrable (fun ω => Real.exp (v * X 1 ω)) P) :
    Integrable (Exit.exitFunctional s x X k u v) P ∧
    ∫ ω, Exit.exitFunctional s x X k u v ω ∂P
      = Real.exp (-v * (s - x)) *
        (Shared.Z P X v (u - Shared.psi P X v) (k - (s - x))
          - Shared.W P X v (u - Shared.psi P X v) (k - (s - x))
            * ((u - Shared.psi P X v) * Shared.W P X v (u - Shared.psi P X v) k + v * Shared.Z P X v (u - Shared.psi P X v) k)
            / (deriv (Shared.W P X v (u - Shared.psi P X v)) k + v * Shared.W P X v (u - Shared.psi P X v) k)) := by
  obtain ⟨𝓕, h𝓕⟩ := S_exists_filtration P X hX
  obtain ⟨hint, heq⟩ := S_C_all 𝓕 P X h𝓕 hS hxs hk hu hv
  refine ⟨hint, ?_⟩
  rw [heq]

  set p := u - Shared.psi P X v with hp
  have hW : ∀ y, Shared.W P X v p y = Real.exp (-(v * y)) * WW P X u y := fun y =>
    (S_tilt 𝓕 P X h𝓕 hu hv y).1
  have hZ : ∀ y, Shared.Z P X v p y = Real.exp (-(v * y)) * ZZ P X u v y := fun y =>
    (S_tilt 𝓕 P X h𝓕 hu hv y).2
  have hWfun : Shared.W P X v p = fun y => Real.exp (-(v * y)) * WW P X u y := funext hW

  have hdiff : DifferentiableAt ℝ (WW P X u) k := by
    rcases hu.lt_or_eq with hu' | hu'
    · exact S_W_diff 𝓕 P X h𝓕 hS hu' hk
    · subst hu'; exact S_W0_diff 𝓕 P X h𝓕 hS hk
  have hder : deriv (Shared.W P X v p) k =
      Real.exp (-(v * k)) * deriv (WW P X u) k - v * (Real.exp (-(v * k)) * WW P X u k) := by
    rw [hWfun]
    have h1 : HasDerivAt (fun y => Real.exp (-(v * y))) (Real.exp (-(v * k)) * (-v)) k := by
      have := ((hasDerivAt_id k).const_mul v).neg.exp
      simpa using this
    have h2 : HasDerivAt (fun y => Real.exp (-(v * y)) * WW P X u y)
        (Real.exp (-(v * k)) * -v * WW P X u k + Real.exp (-(v * k)) * deriv (WW P X u) k) k :=
      h1.mul hdiff.hasDerivAt
    rw [h2.deriv]; ring
  rw [hW, hW, hZ, hZ, hder]
  unfold RHSu
  rw [← hp]
  have hden : Real.exp (-(v * k)) * deriv (WW P X u) k - v * (Real.exp (-(v * k)) * WW P X u k)
      + v * (Real.exp (-(v * k)) * WW P X u k) = Real.exp (-(v * k)) * deriv (WW P X u) k := by ring
  rw [hden]
  have hnum : p * (Real.exp (-(v * k)) * WW P X u k) + v * (Real.exp (-(v * k)) * ZZ P X u v k)
      = Real.exp (-(v * k)) * (v * ZZ P X u v k + p * WW P X u k) := by ring
  rw [hnum]
  have e1 : Real.exp (-v * (s - x)) * Real.exp (-(v * (k - (s - x)))) = Real.exp (-(v * k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hek : Real.exp (-(v * k)) ≠ 0 := (Real.exp_pos _).ne'
  exact (alg _ _ _ _ _ _ _ e1 hek).symm

end Avram2004.EX.MAIN

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Avram2004 Avram2004.Exit

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : IsSNLevy P X) (hS : Shared.Standing P X)
    (s x k u v : ℝ) (hxs : x ≤ s) (hk : 0 < k) (hu : 0 ≤ u)
    (hv : Integrable (fun ω => Real.exp (v * X 1 ω)) P) :
    Integrable (exitFunctional s x X k u v) P ∧
    ∫ ω, exitFunctional s x X k u v ω ∂P
      = Real.exp (-v * (s - x)) *
        (Shared.Z P X v (u - Shared.psi P X v) (k - (s - x))
          - Shared.W P X v (u - Shared.psi P X v) (k - (s - x))
            * ((u - Shared.psi P X v) * Shared.W P X v (u - Shared.psi P X v) k + v * Shared.Z P X v (u - Shared.psi P X v) k)
            / (deriv (Shared.W P X v (u - Shared.psi P X v)) k + v * Shared.W P X v (u - Shared.psi P X v) k)) :=
  Avram2004.EX.MAIN.main P X hX hS s x k u v hxs hk hu hv
