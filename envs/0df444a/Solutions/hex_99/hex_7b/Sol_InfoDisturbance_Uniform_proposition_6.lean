-- Prove2me | solution 1 for InfoDisturbance.Uniform.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:02:01.17662+00:00
-- url     : https://prove2.me/submissions/5d0ca097-4386-4653-a444-242ecc521945

import Definitions.hex_e1.hex_24.Def_InfoDisturbance_Uniform_Model
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open scoped Matrix ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms QAlgorithms.QuditFidelity MeasureTheory

namespace Aux
theorem coarse {d : ℕ} {J : Type*} [Fintype J] (ψ : EuclideanSpace ℂ (Fin d))
    (P : J → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ j, (P j).PosSemidef) :
    ∑ j, (inner ℂ ψ (act (P j) ψ)).re ^ 2
      ≤ (inner ℂ ψ (act (cfc Real.sqrt (∑ j, P j * P j)) ψ)).re ^ 2 := by
  have eform : ∀ A : Matrix (Fin d) (Fin d) ℂ, inner ℂ ψ (act A ψ)
      = star (WithLp.ofLp ψ) ⬝ᵥ (A *ᵥ WithLp.ofLp ψ) := by
    intro A
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have pos : ∀ A : Matrix (Fin d) (Fin d) ℂ, A.PosSemidef → 0 ≤ (inner ℂ ψ (act A ψ)).re := by
    intro A hA
    rw [eform]
    exact (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg _)).1
  set a : J → ℝ := fun j => (inner ℂ ψ (act (P j) ψ)).re with ha
  have a0 : ∀ j, 0 ≤ a j := fun j => pos _ (hP j)
  show ∑ j, a j ^ 2 ≤ _
  set Q := ∑ j, P j * P j with hQ
  have herm : ∀ j, (P j)ᴴ = P j := fun j => (hP j).1.eq
  have Qpos : Q.PosSemidef := by
    rw [hQ]
    refine Matrix.posSemidef_sum _ (fun j _ => ?_)
    have h := Matrix.posSemidef_conjTranspose_mul_self (P j)
    rwa [herm j] at h
  have Q0 : 0 ≤ Q := Matrix.nonneg_iff_posSemidef.2 Qpos
  have sqe : cfc Real.sqrt Q = CFC.sqrt Q := by
    rw [CFC.sqrt_eq_real_sqrt Q Q0, cfcₙ_eq_cfc]
  rw [sqe]
  set N2 := ∑ j, a j ^ 2 with hN2
  have N20 : 0 ≤ N2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases N20.eq_or_lt with h | h
  · rw [← h]; exact sq_nonneg _
  set N := Real.sqrt N2 with hN
  have Np : 0 < N := Real.sqrt_pos.2 h
  have N2e : N ^ 2 = N2 := Real.sq_sqrt N20
  set c : J → ℝ := fun j => a j / N with hc
  have c0 : ∀ j, 0 ≤ c j := fun j => div_nonneg (a0 j) Np.le
  have csum : ∑ j, c j ^ 2 = 1 := by
    simp only [hc, div_pow]
    rw [← Finset.sum_div, ← hN2, N2e, div_self h.ne']
  set M : Matrix (Fin d) (Fin d) ℂ := ∑ j, (c j : ℂ) • P j with hM
  have Mpos : M.PosSemidef := by
    rw [hM]
    refine Matrix.posSemidef_sum _ (fun j _ => ?_)
    exact (hP j).smul (by exact_mod_cast c0 j)
  have Mherm : Mᴴ = M := Mpos.1.eq
  have key : (Q - M * M).PosSemidef := by
    have e : Q - M * M = ∑ j, (P j - (c j : ℂ) • M)ᴴ * (P j - (c j : ℂ) • M) := by
      have t : ∀ j, (P j - (c j : ℂ) • M)ᴴ * (P j - (c j : ℂ) • M)
          = P j * P j - ((c j : ℂ) • P j) * M - M * ((c j : ℂ) • P j) + ((c j ^ 2 : ℝ) : ℂ) • (M * M) := by
        intro j
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, herm, Mherm, Complex.star_def, Complex.conj_ofReal]
        rw [sub_mul, mul_sub, mul_sub]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        push_cast
        rw [sq]
        abel
      rw [Finset.sum_congr rfl (fun j _ => t j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hM, ← hQ, ← Finset.sum_smul]
      rw [show (∑ j, ((c j ^ 2 : ℝ) : ℂ)) = 1 by rw [← Complex.ofReal_sum, csum, Complex.ofReal_one], one_smul]
      abel
    rw [e]
    exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)
  have le : M * M ≤ Q := Matrix.le_iff.2 key
  have M0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.2 Mpos
  have mono : M ≤ CFC.sqrt Q := by
    have h1 := CFC.sqrt_le_sqrt _ _ le
    rwa [CFC.sqrt_mul_self M M0] at h1
  have diff := Matrix.le_iff.1 mono
  have h2 := pos _ diff
  have lin : ∀ A B : Matrix (Fin d) (Fin d) ℂ, (inner ℂ ψ (act (A - B) ψ)).re
      = (inner ℂ ψ (act A ψ)).re - (inner ℂ ψ (act B ψ)).re := by
    intro A B
    rw [eform, eform, eform, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [lin] at h2
  have Mval : (inner ℂ ψ (act M ψ)).re = N := by
    rw [eform, hM, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have t : ∀ j, (star (WithLp.ofLp ψ) ⬝ᵥ (((c j : ℂ) • P j) *ᵥ WithLp.ofLp ψ)).re = c j * a j := by
      intro j
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ha]
      simp only [eform]
    rw [Finset.sum_congr rfl (fun j _ => t j)]
    have : ∑ j, c j * a j = N2 / N := by
      rw [hN2, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hc]; ring
    rw [this, ← N2e]
    field_simp
  rw [Mval] at h2
  rw [← N2e]
  have h3 : N ≤ (inner ℂ ψ (act (CFC.sqrt Q) ψ)).re := by linarith
  exact pow_le_pow_left₀ Np.le h3 2
end Aux
end

open scoped Matrix ComplexOrder Kronecker
open QAlgorithms QAlgorithms.QuditFidelity MeasureTheory
namespace InfoDisturbance.Uniform

theorem _root_.solution {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d))
    (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    (inner ℂ ψ (act P₁ ψ)).re ^ 2 + (inner ℂ ψ (act P₂ ψ)).re ^ 2
      ≤ (inner ℂ ψ (act (cfc Real.sqrt (P₁ * P₁ + P₂ * P₂)) ψ)).re ^ 2  := by
  have h := Aux.coarse ψ ![P₁, P₂] (fun j => by fin_cases j <;> assumption)
  simpa [Fin.sum_univ_two] using h


end InfoDisturbance.Uniform

