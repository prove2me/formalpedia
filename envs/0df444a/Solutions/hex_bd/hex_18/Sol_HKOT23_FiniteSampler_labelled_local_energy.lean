-- Prove2me | solution 1 for HKOT23.FiniteSampler.labelled_local_energy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:32:23.17109+00:00
-- url     : https://prove2.me/submissions/d796b01e-dab9-4ab0-b015-f5ce0135e961

import Mathlib
import Theorems.hex_c0.hex_63.Thm_HKOT23_FiniteSampler_local_haar_residual_energy

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ContinuousLinearMap

theorem solution {E G J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Monoid G] [MeasurableSpace G] [Fintype J] (μ : Measure G) [IsProbabilityMeasure μ]
    (Q : E →L[ℂ] E) (hQ : Q*Q=Q)
    (ρ : G →* (E →L[ℂ] E)) (u : G → E →ₗᵢ[ℂ] E)
    (hu : ∀ g, (u g).toContinuousLinearMap = ρ g)
    (v : J → G) (L : ℕ)
    (hint : ∀ x, Integrable (fun g => u g x) μ)
    (hMean : ∀ x, ∫ g, u g x ∂μ = Q x)
    (hFix : ∀ j x, u (v j) (Q x) = Q x)
    (hApprox : ∀ g, ∃ word : List J,
      word.length ≤ L ∧ ‖ρ g - ρ (word.map v).prod‖ ≤ (1/2:ℝ)) :
    ∀ x, ‖x-Q x‖^2 ≤ 4*(L:ℝ)^2*∑ j, ‖u (v j) x-x‖^2 := by
  classical
  let V := fun j => u (v j)
  let A := Finset.univ.image V
  have act (g : G) (x : E) : u g x = ρ g x := DFunLike.congr_fun (hu g) x
  have wordAct (l : List J) (x : E) :
      (l.map V).foldr (fun W y => W y) x = ρ (l.map v).prod x := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.foldr_cons,List.prod_cons,map_mul,ih]
      exact act _ _
  intro x
  have hsum : (∑ W ∈ A, ‖W x-x‖^2) ≤ ∑ j, ‖u (v j) x-x‖^2 :=
    Finset.sum_image_le_of_nonneg (s := Finset.univ) (g := V)
      (f := fun W => ‖W x-x‖^2) (fun _ _ => sq_nonneg _)
  refine le_trans (HKOT23.FiniteSampler.local_haar_residual_energy μ Q hQ u A L hint hMean ?_ ?_ x)
    (mul_le_mul_of_nonneg_left hsum (by positivity))
  · intro W hW
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hW
    exact hFix j
  · intro g
    obtain ⟨l,hl,he⟩ := hApprox g
    refine ⟨l.map V,by simpa using hl,?_,?_⟩
    · intro W hW
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hW
      exact Finset.mem_image_of_mem V (Finset.mem_univ _)
    · intro y
      rw [wordAct,act]
      exact ((ρ g-ρ (l.map v).prod).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))
