-- Prove2me | solution 1 for KallMayerSLP.GenConcave.proposition_2_2_consequence
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:13:07.153462+00:00
-- url     : https://prove2.me/submissions/0c62ec13-8708-4ac2-bba2-7ee1cda8d76f

import Mathlib
import Definitions.hex_ca.hex_43.Def_KallMayerSLP_GenConcave_IsGammaConcaveFun
import Definitions.hex_bc.hex_3f.Def_KallMayerSLP_GenConcave_IsGammaConcaveMeasure
import Theorems.hex_ca.hex_32.Thm_KallMayerSLP_GenConcave_proposition_2_2
import Theorems.hex_b7.hex_2c.Thm_KallMayerSLP_GenConcave_gammaConcave_antitone

open MeasureTheory Matrix

set_option autoImplicit false
open MeasureTheory Matrix KallMayerSLP.GenConcave
open scoped Pointwise

theorem solution {r n : ℕ} (γ : EReal) (μ : Measure (Fin r → ℝ))
    (hμ : IsGammaConcaveMeasure γ μ) :
    IsGammaConcaveFun γ (fun y : Fin r → ℝ => (μ (Set.Iic y)).toReal) ∧
    IsGammaConcaveFun γ (fun y : Fin r → ℝ => (μ (Set.Ici y)).toReal) ∧
    ∀ (T : Matrix (Fin r) (Fin n) ℝ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Convex ℝ {x : Fin n → ℝ | α ≤ (μ {ξ | ξ ≤ T *ᵥ x}).toReal} ∧
      Convex ℝ {x : Fin n → ℝ | α ≤ (μ {ξ | T *ᵥ x ≤ ξ}).toReal} := by
  classical
  have hlo_set (y : Fin r → ℝ) : Set.Iic (0 : Fin r → ℝ) + {y} = Set.Iic y := by
    ext z
    constructor
    · intro hz
      rcases Set.mem_add.mp hz with ⟨u,hu,v,hv,rfl⟩
      have hv' : v = y := Set.mem_singleton_iff.mp hv
      subst v
      change u ≤ 0 at hu
      change ∀ i, u i + y i ≤ y i
      intro i
      have hui : u i ≤ 0 := hu i
      linarith
    · intro hz
      change z ≤ y at hz
      refine Set.mem_add.mpr ⟨z-y, ?_, y, Set.mem_singleton y, sub_add_cancel z y⟩
      change z-y ≤ 0
      exact sub_nonpos.mpr hz
  have hhi_set (y : Fin r → ℝ) : Set.Ici (0 : Fin r → ℝ) + {y} = Set.Ici y := by
    ext z
    constructor
    · intro hz
      rcases Set.mem_add.mp hz with ⟨u,hu,v,hv,rfl⟩
      have hv' : v = y := Set.mem_singleton_iff.mp hv
      subst v
      change 0 ≤ u at hu
      change ∀ i, y i ≤ u i + y i
      intro i
      have hui : 0 ≤ u i := hu i
      linarith
    · intro hz
      change y ≤ z at hz
      refine Set.mem_add.mpr ⟨z-y, ?_, y, Set.mem_singleton y, sub_add_cancel z y⟩
      change 0 ≤ z-y
      exact sub_nonneg.mpr hz
  have hlo : IsGammaConcaveFun γ (fun y : Fin r → ℝ => (μ (Set.Iic y)).toReal) := by
    simpa only [hlo_set] using
      proposition_2_2 γ μ hμ (Set.Iic (0 : Fin r → ℝ)) (convex_Iic _) isClosed_Iic
  have hhi : IsGammaConcaveFun γ (fun y : Fin r → ℝ => (μ (Set.Ici y)).toReal) := by
    simpa only [hhi_set] using
      proposition_2_2 γ μ hμ (Set.Ici (0 : Fin r → ℝ)) (convex_Ici _) isClosed_Ici
  refine ⟨hlo,hhi,?_⟩
  intro T α hα
  have hqlo := (gammaConcave_antitone (fun y : Fin r → ℝ => (μ (Set.Iic y)).toReal)).2 γ hlo
  have hqhi := (gammaConcave_antitone (fun y : Fin r → ℝ => (μ (Set.Ici y)).toReal)).2 γ hhi
  constructor
  · intro x hx y hy a b ha hb hab
    change α ≤ (μ (Set.Iic (T *ᵥ (a • x + b • y)))).toReal
    have h := (hqlo α) ⟨Set.mem_univ _,hx⟩ ⟨Set.mem_univ _,hy⟩ ha hb hab
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul] using h.2
  · intro x hx y hy a b ha hb hab
    change α ≤ (μ (Set.Ici (T *ᵥ (a • x + b • y)))).toReal
    have h := (hqhi α) ⟨Set.mem_univ _,hx⟩ ⟨Set.mem_univ _,hy⟩ ha hb hab
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul] using h.2
