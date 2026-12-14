-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_18
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:29:31.706924+00:00
-- url     : https://prove2.me/submissions/c14dd995-a506-4b8f-9842-fb5868422d08

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_8458f186

/-- The boundary matrix of `[C^•, D_•]` in the elementary-map basis:
`∂ E_{(x,y)} = Σ_{y'} ∂_D(y',y) E_{(x,y')} + Σ_{x'} ∂_C(x',x) E_{(x',y)}`. -/
lemma bd_apply (C D : F2Complex) (q p : (chainMapComplex C D).ι) :
    (chainMapComplex C D).bd q p =
      (if q.1 = p.1 then D.bd q.2 p.2 else 0) + (if q.2 = p.2 then C.bd q.1 p.1 else 0) := by
  show homBd C.dual D (elemMap C.dual D p) q.2 q.1 = _
  simp only [homBd, elemMap, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · simp only [mul_ite, mul_one, mul_zero]
    by_cases h : q.1 = p.1
    · simp [h]
    · simp [h]
  · simp only [ite_mul, one_mul, zero_mul]
    by_cases h : q.2 = p.2
    · simp only [h, and_true, if_true]
      rw [Finset.sum_eq_single p.1]
      · simp only [if_true]
        rfl
      · intro b _ hb
        simp [hb]
      · intro hp
        exact absurd (Finset.mem_univ _) hp
    · simp [h]

lemma deg_apply (C D : F2Complex) (p : (chainMapComplex C D).ι) :
    (chainMapComplex C D).deg p = D.deg p.2 + C.deg p.1 := by
  show D.deg p.2 - -C.deg p.1 = _
  ring

lemma tensor_bd_apply (C D : F2Complex) (q p : (tensor D C).ι) :
    (tensor D C).bd q p =
      (if q.2 = p.2 then D.bd q.1 p.1 else 0) + (if q.1 = p.1 then C.bd q.2 p.2 else 0) := rfl

lemma tensor_deg_apply (C D : F2Complex) (p : (tensor D C).ι) :
    (tensor D C).deg p = D.deg p.1 + C.deg p.2 := rfl

/-- The swap of the two tensor legs, as a linear equivalence of the chain spaces. -/
def swapEquiv (C D : F2Complex) :
    ((chainMapComplex C D).ι → ZMod 2) ≃ₗ[ZMod 2] ((tensor D C).ι → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.prodComm D.ι C.ι)

lemma swapEquiv_apply (C D : F2Complex) (v : (chainMapComplex C D).ι → ZMod 2)
    (q : (tensor D C).ι) : swapEquiv C D v q = v (q.2, q.1) := rfl

end P2M_8458f186

open P2M_8458f186

theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex) :
    Nonempty (ChainIso (chainMapComplex C D) (tensor D C)) := by
  refine ⟨{ toEquiv := swapEquiv C D, map_deg := ?_, comm_bd := ?_ }⟩
  · intro j v
    constructor
    · intro hv q hq
      obtain ⟨d, c⟩ := q
      change D.deg d + C.deg c ≠ j at hq
      show v (c, d) = 0
      apply hv
      show D.deg d - -C.deg c ≠ j
      omega
    · intro hv p hp
      obtain ⟨c, d⟩ := p
      change D.deg d - -C.deg c ≠ j at hp
      have := hv (d, c)
      apply this
      show D.deg d + C.deg c ≠ j
      omega
  · intro v
    funext q
    obtain ⟨d, c⟩ := q
    show ∑ p : C.ι × D.ι, (chainMapComplex C D).bd (c, d) p * v p =
      ∑ p : D.ι × C.ι, (tensor D C).bd (d, c) p * v (p.2, p.1)
    refine Fintype.sum_equiv (Equiv.prodComm C.ι D.ι) _ _ ?_
    rintro ⟨c', d'⟩
    show (chainMapComplex C D).bd (c, d) (c', d') * v (c', d') =
      (tensor D C).bd (d, c) (d', c') * v (c', d')
    erw [bd_apply, tensor_bd_apply]
    rfl
