-- Prove2me | solution 1 for HarrowNielsenRobust.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:01:15.664655+00:00
-- url     : https://prove2.me/submissions/8c0870d5-c9dc-4b3a-a931-5535c6e3861c

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma isSeparableOp_comp {a b : Type*} [Fintype a] [Fintype b]
    {E F : MatrixMap (a × b) (a × b) ℂ} (hE : IsSeparableOp E) (hF : IsSeparableOp F) :
    IsSeparableOp (E ∘ₗ F) := by
  obtain ⟨N, K, L, hK⟩ := hE
  obtain ⟨M, K', L', hK'⟩ := hF
  refine ⟨N * M, fun k => K (finProdFinEquiv.symm k).1 * K' (finProdFinEquiv.symm k).2,
    fun k => L (finProdFinEquiv.symm k).1 * L' (finProdFinEquiv.symm k).2, fun X => ?_⟩
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, LinearMap.comp_apply, hK, hK', Fintype.sum_prod_type,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_kronecker_mul, conjTranspose_mul, Matrix.mul_assoc]

lemma prop5_identity {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E₁ E₂ : MatrixMap (a × b) (a × b) ℂ)
    (hunital : E₁ 1 = 1) (h₂ : IsChannel E₂) (s t : ℂ) :
    (E₁ + s • depol (a × b)) ∘ₗ (E₂ + t • depol (a × b)) =
      E₁ ∘ₗ E₂ + (s + t + s * t) • depol (a × b) := by
  have hc : (Fintype.card (a × b) : ℂ) ≠ 0 := by simp
  have h1 : ∀ X, E₁ (depol (a × b) X) = depol (a × b) X := by
    intro X
    simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, map_smul, hunital]
  have h2 : ∀ X, depol (a × b) (E₂ X) = depol (a × b) X := by
    intro X
    simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, h₂.2 X]
  have h3 : ∀ X, depol (a × b) (depol (a × b) X) = depol (a × b) X := by
    intro X
    simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, trace_smul, trace_one, smul_eq_mul]
    congr 1
    field_simp
  ext1 X
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    h1, h2, h3]
  simp only [smul_add, smul_smul, add_smul, mul_comm t s]
  abel

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E₁ E₂ : MatrixMap (a × b) (a × b) ℂ) (h₁ : IsChannel E₁)
    (hunital : E₁ 1 = 1) (h₂ : IsChannel E₂) :
    randomRob (E₁ ∘ₗ E₂) ≤ randomRob E₁ + randomRob E₂ + randomRob E₁ * randomRob E₂ := by
  -- for admissible s, t: R_r(E₁E₂) ≤ s + (1 + s) t, then take infima over t and s
  have key : ∀ s t : ℝ≥0, IsSeparableOp (E₁ + ((s : ℝ) : ℂ) • depol (a × b)) →
      IsSeparableOp (E₂ + ((t : ℝ) : ℂ) • depol (a × b)) →
      randomRob (E₁ ∘ₗ E₂) ≤ (s : ℝ≥0∞) + (1 + (s : ℝ≥0∞)) * t := by
    intro s t hs ht
    have h := isSeparableOp_comp hs ht
    rw [prop5_identity E₁ E₂ hunital h₂] at h
    have hr : (((s : ℝ) : ℂ) + ((t : ℝ) : ℂ) + ((s : ℝ) : ℂ) * ((t : ℝ) : ℂ)) =
        (((s + (1 + s) * t : ℝ≥0) : ℝ) : ℂ) := by push_cast; ring
    rw [hr] at h
    unfold randomRob relRob
    refine (iInf₂_le (s + (1 + s) * t) h).trans (le_of_eq ?_)
    push_cast; rfl
  by_cases hR2 : randomRob E₂ = ⊤
  · simp [hR2]
  have step : ∀ s : ℝ≥0, IsSeparableOp (E₁ + ((s : ℝ) : ℂ) • depol (a × b)) →
      randomRob (E₁ ∘ₗ E₂) ≤ (s : ℝ≥0∞) + (1 + (s : ℝ≥0∞)) * randomRob E₂ := by
    intro s hs
    have h0 : (1 + (s : ℝ≥0∞)) ≠ 0 := by simp
    have ht : (1 + (s : ℝ≥0∞)) ≠ ⊤ := by simp
    unfold randomRob relRob
    rw [ENNReal.mul_iInf_of_ne h0 ht, ENNReal.add_iInf]
    refine le_iInf fun t => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ht, ENNReal.add_iInf]
    exact le_iInf fun htt => key s t hs htt
  have h0 : (1 + randomRob E₂) ≠ 0 := by simp
  have ht : (1 + randomRob E₂) ≠ ⊤ := by simp [hR2]
  have hfin : randomRob E₁ * (1 + randomRob E₂) + randomRob E₂ =
      randomRob E₁ + randomRob E₂ + randomRob E₁ * randomRob E₂ := by ring
  rw [← hfin]
  conv_rhs => rw [randomRob, relRob]
  rw [ENNReal.iInf_mul_of_ne h0 ht, ENNReal.iInf_add]
  refine le_iInf fun s => ?_
  rw [ENNReal.iInf_mul_of_ne h0 ht, ENNReal.iInf_add]
  refine le_iInf fun hs => ?_
  refine (step s hs).trans (le_of_eq ?_)
  ring
