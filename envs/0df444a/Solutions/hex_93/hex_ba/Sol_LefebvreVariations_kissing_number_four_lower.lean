-- Prove2me | solution 1 for LefebvreVariations.kissing_number_four_lower
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:47:20.401775+00:00
-- url     : https://prove2.me/submissions/f99b83b3-cd4f-47d0-a4ae-b54679c1c1d2

import Mathlib
import Definitions.hex_77.hex_0a.Def_KissingNumber

open KissingNumber
open scoped InnerProductSpace

/-- The 24 roots of `D₄` (`±eᵢ ± eⱼ`, `i < j`) as integer vectors. -/
def kiss4Roots : List (List ℤ) :=
  [[1, 1, 0, 0], [1, -1, 0, 0], [-1, 1, 0, 0], [-1, -1, 0, 0], [1, 0, 1, 0], [1, 0, -1, 0],
   [-1, 0, 1, 0], [-1, 0, -1, 0], [1, 0, 0, 1], [1, 0, 0, -1], [-1, 0, 0, 1], [-1, 0, 0, -1],
   [0, 1, 1, 0], [0, 1, -1, 0], [0, -1, 1, 0], [0, -1, -1, 0], [0, 1, 0, 1], [0, 1, 0, -1],
   [0, -1, 0, 1], [0, -1, 0, -1], [0, 0, 1, 1], [0, 0, 1, -1], [0, 0, -1, 1], [0, 0, -1, -1]]

def kiss4C (i : Fin 24) (k : Fin 4) : ℤ := (kiss4Roots.getD i.val []).getD k.val 0

def kiss4Dot (i j : Fin 24) : ℤ :=
  kiss4C i 0 * kiss4C j 0 + kiss4C i 1 * kiss4C j 1 + kiss4C i 2 * kiss4C j 2 +
    kiss4C i 3 * kiss4C j 3

theorem kiss4Dot_self : ∀ i : Fin 24, kiss4Dot i i = 2 := by decide +kernel

theorem kiss4Dot_ne : ∀ i j : Fin 24, i ≠ j → kiss4Dot i j ≤ 1 := by decide +kernel

noncomputable def kiss4V (i : Fin 24) : Ambient 4 :=
  WithLp.toLp 2 (fun k => (kiss4C i k : ℝ) / Real.sqrt 2)

theorem kiss4V_inner (i j : Fin 24) : ⟪kiss4V i, kiss4V j⟫_ℝ = (kiss4Dot i j : ℝ) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [kiss4V, PiLp.inner_apply, Fin.sum_univ_four, kiss4Dot, RCLike.inner_apply,
    conj_trivial]
  push_cast
  field_simp
  rw [h2]
  ring

theorem kiss4V_norm (i : Fin 24) : ‖kiss4V i‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (kiss4V i)
  rw [kiss4V_inner, kiss4Dot_self] at h
  have hn := norm_nonneg (kiss4V i)
  nlinarith

theorem kiss4V_injective : Function.Injective kiss4V := by
  intro i j hij
  by_contra hne
  have h1 : ⟪kiss4V i, kiss4V j⟫_ℝ = 1 := by
    rw [hij, real_inner_self_eq_norm_sq, kiss4V_norm]; norm_num
  rw [kiss4V_inner] at h1
  have h3 : (kiss4Dot i j : ℝ) ≤ 1 := by exact_mod_cast kiss4Dot_ne i j hne
  linarith

/-- The `D₄` kissing configuration, rescaled to unit vectors. -/
noncomputable def kiss4Config : KissingConfig 4 where
  points := Finset.univ.image kiss4V
  unit_norm := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact kiss4V_norm i
  inner_le := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    rw [kiss4V_inner]
    have h3 : (kiss4Dot i j : ℝ) ≤ 1 := by exact_mod_cast kiss4Dot_ne i j hij
    linarith

theorem solution : (24 : ℕ∞) ≤ kissingNumber 4 := by
  have hcard : kiss4Config.points.card = 24 := by
    simp [kiss4Config, Finset.card_image_of_injective _ kiss4V_injective]
  unfold kissingNumber
  refine le_trans ?_ (le_iSup _ kiss4Config)
  rw [hcard]
  rfl
