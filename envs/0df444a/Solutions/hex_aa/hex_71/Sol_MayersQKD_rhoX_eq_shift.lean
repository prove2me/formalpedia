-- Prove2me | solution 1 for MayersQKD.rhoX_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:32:19.709109+00:00
-- url     : https://prove2.me/submissions/6e3872c5-217d-42b2-ab4c-9c9ec9aafb40

import Mathlib
import Definitions.hex_ad.hex_32.Def_MayersQKD_rhoX

open MayersQKD MayersBC InnerProductSpace
open scoped ComplexConjugate

private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma twice (a b : Bits N) : a + (a + b) = b := by
  funext i
  simp only [Pi.add_apply, ← add_assoc]
  have h (x : ZMod 2) : x + x = 0 := by revert x; decide
  rw [h,zero_add]

private lemma rankMul (a b c d : Photons N) :
    rankOne ℂ a b * rankOne ℂ c d = inner ℂ b c • rankOne ℂ a d := by
  rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne]

private lemma conjugate (θ : Bases N) (β a : Bits N) :
    shiftU θ β * rankOne ℂ (bb84State θ a) (bb84State θ a) * shiftU θ β =
    rankOne ℂ (bb84State θ (β+a)) (bb84State θ (β+a)) := by
  unfold shiftU
  rw [Finset.sum_mul, Fintype.sum_eq_single a]
  · rw [rankMul, orthoState, if_pos rfl, one_smul,
      Finset.mul_sum, Fintype.sum_eq_single (β+a)]
    · rw [rankMul, orthoState, twice, if_pos rfl, one_smul]
    · intro i hi
      have hn : a ≠ β + i := fun h => hi (by rw [h,twice])
      rw [rankMul, orthoState, if_neg hn, zero_smul]
  · intro i hi
    rw [rankMul, orthoState, if_neg hi, zero_smul]

theorem solution {N r m : ℕ} (f : HashMatrix r m N) (θ : Bases N)
    (x : Fin r ⊕ Fin m → ZMod 2) (β : Bits N) (hβ : f.mulVec β = x) :
    rhoX f θ x = shiftU θ β * rhoX f θ 0 * shiftU θ β := by
  unfold rhoX stateSum
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp_rw [conjugate]
  refine congrArg (fun z : Photons N →L[ℂ] Photons N => ((2 : ℂ) ^ ((r : ℤ) + m - N)) • z) ?_
  symm
  apply Finset.sum_bij' (fun a _ => β+a) (fun b _ => β+b)
  · intro a ha
    simp only [coset,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
    rw [Matrix.mulVec_add, hβ, ha, add_zero]
  · intro b hb
    simp only [coset,Finset.mem_filter,Finset.mem_univ,true_and] at hb ⊢
    rw [Matrix.mulVec_add, hβ, hb]
    funext i
    exact (show ∀ z : ZMod 2, z+z = 0 by decide) (x i)
  · exact fun a _ => twice β a
  · exact fun b _ => twice β b
  · exact fun _ _ => rfl
