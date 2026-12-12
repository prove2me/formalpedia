-- Prove2me | solution 2 for NonAbelianSidonDichotomy.dic_spsidon_bound_and_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:00:37.80179+00:00
-- url     : https://prove2.me/submissions/9eda593b-f65a-4353-94ab-d1d2daffbe6b

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) :
    (∀ (A : H × Bool → Prop), IsSPSidon (dicGenOps Hops z hz2) A →
      (∀ u1 u2, A (u1, false) → A (u2, false) → u1 = u2) ∧
      (∀ v1 v2, A (v1, true) → A (v2, true) → v1 = v2)) ∧
    (∀ h : H, Hops.mul h h ≠ Hops.one → Hops.mul h h ≠ z →
      IsSPSidon (dicGenOps Hops z hz2) (fun p => p = (h, false) ∨ p = (Hops.one, true))) := by
  constructor
  · intro A hSP
    constructor
    · intro u1 u2 ha hb
      have hcomm : (dicGenOps Hops z hz2).mul (u1, false) (u2, false) =
                   (dicGenOps Hops z hz2).mul (u2, false) (u1, false) := by
        simp only [dicGenOps, Bool.not_false, ↓reduceIte, Hops.mul_comm]
      exact congrArg Prod.fst (hSP _ _ _ _ ha hb hb ha hcomm).1
    · intro v1 v2 ha hb
      have hsq : (dicGenOps Hops z hz2).mul (v1, true) (v1, true) =
                 (dicGenOps Hops z hz2).mul (v2, true) (v2, true) := by
        simp only [dicGenOps, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Hops.mul_inv, Hops.one_mul]
      exact congrArg Prod.fst (hSP _ _ _ _ ha ha hb hb hsq).1
  · intro h hh1 hhz
    have hxy : (h, false) ≠ (Hops.one, true) := by intro heq; cases heq
    have hnc : (dicGenOps Hops z hz2).mul (h, false) (Hops.one, true) ≠
               (dicGenOps Hops z hz2).mul (Hops.one, true) (h, false) := by
      intro heq
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Hops.mul_one, Hops.one_mul] at heq
      have h1 : h = Hops.inv h := congrArg Prod.fst heq
      have h2 : Hops.mul h h = Hops.one := by
        calc Hops.mul h h = Hops.mul h (Hops.inv h) := by rw [← h1]
          _ = Hops.one := Hops.mul_inv h
      exact hh1 h2
    have hsq : (dicGenOps Hops z hz2).mul (h, false) (h, false) ≠
               (dicGenOps Hops z hz2).mul (Hops.one, true) (Hops.one, true) := by
      intro heq
      simp only [dicGenOps, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Hops.mul_inv, Hops.one_mul] at heq
      exact hhz (congrArg Prod.fst heq)
    intro a b c d ha hb hc hd heq
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hxy (mul_left_cancel (dicGenOps Hops z hz2) heq))
    · exact False.elim (hxy (mul_right_cancel (dicGenOps Hops z hz2) heq))
    · exact False.elim (hsq heq)
    · exact False.elim (hxy (mul_left_cancel (dicGenOps Hops z hz2) heq).symm)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hnc heq)
    · exact False.elim (hxy (mul_right_cancel (dicGenOps Hops z hz2) heq))
    · exact False.elim (hxy (mul_right_cancel (dicGenOps Hops z hz2) heq).symm)
    · exact False.elim (hnc heq.symm)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hxy (mul_left_cancel (dicGenOps Hops z hz2) heq))
    · exact False.elim (hsq heq.symm)
    · exact False.elim (hxy (mul_right_cancel (dicGenOps Hops z hz2) heq).symm)
    · exact False.elim (hxy (mul_left_cancel (dicGenOps Hops z hz2) heq).symm)
    · exact ⟨rfl, rfl⟩
