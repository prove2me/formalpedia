-- Prove2me | solution 1 for QaryBPQM.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:09:15.743014+00:00
-- url     : https://prove2.me/submissions/c9015231-faaf-4886-8d6a-16818d544482

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate

namespace L13

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma inner_tensor {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a a' : EuclideanSpace ℂ ι₁)
    (b b' : EuclideanSpace ℂ ι₂) :
    ⟪tensorVec a b, tensorVec a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [tensorVec, PiLp.toLp_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

/-- Convolution theorem for the eigen-list transform. -/
lemma conv (q : ℕ) [NeZero q] (g₁ g₂ : ZMod q → ℂ) (m : ZMod q) :
    (1 / (q : ℂ)) * ∑ k, (∑ j, g₁ j * rou q (j * k)) * (∑ j, g₂ j * rou q (j * (m - k))) =
      ∑ j, g₁ j * g₂ j * rou q (j * m) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  calc (1 / (q : ℂ)) * ∑ k, (∑ j, g₁ j * rou q (j * k)) * (∑ j, g₂ j * rou q (j * (m - k)))
      = (1 / (q : ℂ)) * ∑ k, ∑ j, ∑ j', (g₁ j * g₂ j' * rou q (j' * m)) * rou q ((j - j') * k) := by
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j' _ => ?_))
        have : rou q (j * k) * rou q (j' * (m - k)) = rou q (j' * m) * rou q ((j - j') * k) := by
          rw [← rou_add, ← rou_add]; congr 1; ring
        calc g₁ j * rou q (j * k) * (g₂ j' * rou q (j' * (m - k)))
            = g₁ j * g₂ j' * (rou q (j * k) * rou q (j' * (m - k))) := by ring
          _ = _ := by rw [this]; ring
    _ = (1 / (q : ℂ)) * ∑ j, ∑ j', (g₁ j * g₂ j' * rou q (j' * m)) * ∑ k, rou q ((j - j') * k) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j' _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ j, g₁ j * g₂ j * rou q (j * m) := by
        simp_rw [sum_rou, sub_eq_zero]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        field_simp

end L13

open L13 in
/-- arXiv:2601.21330v1, Lemma 13: bit-node eigen-list update. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (lam₁ lam₂ : ZMod q → ℝ) (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ lam₁) (hlam₂ : HasEigenList ψ₂ lam₂) :
    bitComb (pureChan ψ₁) (pureChan ψ₂) = pureChan (fun u => tensorVec (ψ₁ u) (ψ₂ u)) ∧
    IsSymPSC (fun u => tensorVec (ψ₁ u) (ψ₂ u)) ∧
    HasEigenList (fun u => tensorVec (ψ₁ u) (ψ₂ u)) (bitEigen lam₁ lam₂) ∧
    IsoEquivPSC (fun u => tensorVec (ψ₁ u) (ψ₂ u)) (canonState (bitEigen lam₁ lam₂)) := by
  set t : ZMod q → EuclideanSpace ℂ (ι₁ × ι₂) := fun u => tensorVec (ψ₁ u) (ψ₂ u) with ht
  have h1 : bitComb (pureChan ψ₁) (pureChan ψ₂) = pureChan t := by
    funext l
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [bitComb, pureChan, pureDM, ht, tensorVec, Matrix.kronecker_apply, PiLp.toLp_apply,
      map_mul]
    ring
  have hgram : ∀ u v, gram t u v = gram ψ₁ u v * gram ψ₂ u v := by
    intro u v
    simp only [gram, ht, inner_tensor]
  have hsym : IsSymPSC t := by
    refine ⟨fun u => ?_, fun i j => ?_⟩
    · have e := inner_tensor (ψ₁ u) (ψ₁ u) (ψ₂ u) (ψ₂ u)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hψ₁.1 u, hψ₂.1 u] at e
      have e2 : ((‖t u‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; simpa [ht] using e
      have e3 := Complex.ofReal_injective e2
      have := norm_nonneg (t u)
      nlinarith
    · rw [hgram, hgram, hψ₁.2 i j, hψ₂.2 i j]
  have hE : HasEigenList t (bitEigen lam₁ lam₂) := by
    intro m
    have hl1 : ∀ k, ((lam₁ k : ℝ) : ℂ) = ∑ j, gram ψ₁ 0 j * rou q (j * k) := hlam₁
    have hl2 : ∀ k, ((lam₂ k : ℝ) : ℂ) = ∑ j, gram ψ₂ 0 j * rou q (j * k) := hlam₂
    simp only [bitEigen, eigenList, hgram]
    push_cast
    simp_rw [hl1, hl2]
    exact conv q (fun j => gram ψ₁ 0 j) (fun j => gram ψ₂ 0 j) m
  refine ⟨h1, hsym, hE, ?_⟩
  exact ((QaryBPQM.lemma_7 hq).2 t t (bitEigen lam₁ lam₂) hsym hsym hE hE).2.2
