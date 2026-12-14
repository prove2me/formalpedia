-- Prove2me | solution 1 for ZSZLPCodes.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:09:11.592064+00:00
-- url     : https://prove2.me/submissions/1647765f-25f7-4e00-a613-243f4be60be7

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock

open Matrix

open ZSZLPCodes

theorem solution {G : Type*} [CommGroup G] [Fintype G] (a b : GA G)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    codeDistance (Hleft a b) ≤ ((wt a + wt b : ℕ) : ℕ∞) := by
  classical
  -- the codeword `(b, a)`
  set v : Fin 2 × G → ZMod 2 := fun c => (![b, a] c.1).coeff c.2 with hv_def
  have e0 : ∀ y, v (0, y) = b.coeff y := fun y => rfl
  have e1 : ∀ y, v (1, y) = a.coeff y := fun y => rfl
  have hker : Hleft a b *ᵥ v = 0 := by
    funext g
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, e0, e1,
      Pi.zero_apply]
    have h0 : ∀ y, Hleft a b g (0, y) = a.coeff (g * y⁻¹) := fun y => rfl
    have h1 : ∀ y, Hleft a b g (1, y) = b.coeff (g * y⁻¹) := fun y => rfl
    simp only [h0, h1]
    have key : ∑ h, b.coeff (g * h⁻¹) * a.coeff h = ∑ h, a.coeff (g * h⁻¹) * b.coeff h := by
      refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ ?_
      intro h
      simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
      rw [mul_comm (b.coeff _)]
      congr 2
      rw [_root_.mul_inv_rev, inv_inv, mul_comm h, mul_inv_cancel_left]
    rw [key, CharTwo.add_self_eq_zero]
  have hne : v ≠ 0 := by
    intro hv0
    apply ha
    ext h
    have := congrFun hv0 (1, h)
    rw [e1] at this
    simpa using this
  have hw : hammingNorm v = wt a + wt b := by
    have hsupp : ∀ p : GA G, wt p = ∑ y, if p.coeff y ≠ 0 then 1 else 0 := by
      intro p
      unfold wt
      rw [← Finset.card_filter]
      congr 1
      ext y
      simp
    unfold hammingNorm
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, hsupp a, hsupp b, add_comm]
    simp only [e0, e1]
  have hle : codeDistance (Hleft a b) ≤ (hammingNorm v : ℕ∞) := by
    unfold codeDistance
    exact iInf_le_of_le v (iInf_le_of_le hker (iInf_le_of_le hne le_rfl))
  calc codeDistance (Hleft a b) ≤ (hammingNorm v : ℕ∞) := hle
    _ = ((wt a + wt b : ℕ) : ℕ∞) := by rw [hw]

