-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.blockTensor_aConcise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:45.366804+00:00
-- url     : https://prove2.me/submissions/e948f057-f38d-43c1-b10b-26aade9eaef6

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction

open ExplicitTensorBarrier694.Explicit

namespace T35Concise

/-- The slice values used in the Vandermonde argument. -/
lemma entry_slice (e m i j α' i' : ℕ) (he : 1 ≤ e) (hα' : α' < e ^ 2)
    (ha : α' + e ^ 2 * i' < m * e ^ 2) (hb : j * e < m * e ^ 2) (hc : (i + j) * e < m * e ^ 2) :
    blockEntry e m (α' + e ^ 2 * i') (j * e) ((i + j) * e) =
      if i' = i then (2 : ℤ) ^ (α' * j) else 0 := by
  have he0 : 0 < e := he
  have he2 : 0 < e ^ 2 := by positivity
  have h1 : (α' + e ^ 2 * i') / e ^ 2 = i' := by
    rw [Nat.add_mul_div_left _ _ he2, Nat.div_eq_of_lt hα', zero_add]
  have h2 : (α' + e ^ 2 * i') % e ^ 2 = α' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hα']
  have h3 : j * e / e = j := Nat.mul_div_cancel j he0
  have h4 : j * e % e = 0 := Nat.mul_mod_left j e
  have h5 : (i + j) * e / e = i + j := Nat.mul_div_cancel _ he0
  have h6 : (i + j) * e % e = 0 := Nat.mul_mod_left _ e
  unfold blockEntry
  rw [h1, h2, h3, h4, h5, h6]
  by_cases hi : i' = i
  · subst hi; simp [ha, hb, hc]
  · have : ¬ (i + j = i' + j) := by omega
    simp [hi, Ne.symm hi]

end T35Concise

theorem solution (e m : ℕ) (he : 2 ≤ e) (hm : e ^ 2 ≤ m) :
    AConcise (blockTensor e m) := by
  intro φ ψ hφψ
  set δ : Fin (m * e ^ 2) → ℂ := φ - ψ with hδ
  have hc : ∀ (j : Fin (m * e ^ 2)) (k : Fin (m * e ^ 2)),
      ∑ a, δ a * blockTensor e m a j k = 0 := by
    intro j k
    have := congrFun (congrFun hφψ j) k
    simp only [contract] at this
    simp only [hδ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  suffices hz : δ = 0 by
    funext a; have := congrFun hz a; simp [hδ, sub_eq_zero] at this; exact this
  have he1 : 1 ≤ e := by omega
  have hme : e ≤ m := le_trans (by nlinarith) hm
  -- for each block i, Vandermonde
  have hblock : ∀ (i : Fin m) (α : Fin (e ^ 2)), δ (finProdFinEquiv (i, α)) = 0 := by
    intro i
    let δ' : Fin (e ^ 2) → ℂ := fun α => δ (finProdFinEquiv (i, α))
    let v : Fin (e ^ 2) → ℂ := fun α => (2 : ℂ) ^ (α : ℕ)
    have hv : Function.Injective v := by
      intro x y hxy
      have h : ((2 : ℝ) ^ (x : ℕ) : ℂ) = ((2 : ℝ) ^ (y : ℕ) : ℂ) := by
        simpa [v] using hxy
      have h' : (2 : ℝ) ^ (x : ℕ) = (2 : ℝ) ^ (y : ℕ) := by exact_mod_cast h
      exact Fin.ext (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h'))
    have hdet : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hv
    have hvec : Matrix.vecMul δ' (Matrix.vandermonde v) = 0 := by
      funext j
      have hj : (j : ℕ) < e ^ 2 := j.2
      have hb : (j : ℕ) * e < m * e ^ 2 := by
        calc (j : ℕ) * e < e ^ 2 * e := Nat.mul_lt_mul_of_pos_right hj (by omega)
          _ ≤ m * e ^ 2 := by nlinarith
      have hc' : ((i : ℕ) + j) * e < m * e ^ 2 := by
        have hi : (i : ℕ) < m := i.2
        have : (i : ℕ) + j < m * e := by
          have : m + e ^ 2 ≤ m * e := by nlinarith
          omega
        calc ((i : ℕ) + j) * e < m * e * e := Nat.mul_lt_mul_of_pos_right this (by omega)
          _ = m * e ^ 2 := by ring
      have h := hc ⟨(j : ℕ) * e, hb⟩ ⟨((i : ℕ) + j) * e, hc'⟩
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single i] at h
      · simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, δ', v]
        rw [← h]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        congr 1
        simp only [blockTensor, finProdFinEquiv_apply_val]
        rw [T35Concise.entry_slice e m i j α i he1 α.2 (by
            have := (finProdFinEquiv (i, α)).2; simpa using this) hb hc']
        simp [← pow_mul, mul_comm]
      · intro i' _ hi'
        refine Finset.sum_eq_zero (fun α _ => ?_)
        simp only [blockTensor, finProdFinEquiv_apply_val]
        rw [T35Concise.entry_slice e m i j α i' he1 α.2 (by
            have := (finProdFinEquiv (i', α)).2; simpa using this) hb hc']
        have : (i' : ℕ) ≠ i := fun h => hi' (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro α
    have := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
    exact congrFun this α
  funext a
  have := hblock (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
