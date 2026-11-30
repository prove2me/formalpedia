-- Prove2me | solution 1 for N4Code.equiv_code1xx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:23.903897+00:00
-- url     : https://prove2.me/submissions/8861f657-2cca-4b73-bce7-d36f6769e593

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (colX : Column) (t1 tu tv : Fin 3)
    (hC1 : C t1 = col1) (hCu : C tu = colX) (hCv : C tv = colX)
    (hall : ∀ t : Fin 3, C t = col1 ∨ C t = colX)
    (huniq1 : ∀ u : Fin 3, C u = col1 → u = t1)
    (huniqX : ∀ u : Fin 3, C u = colX → u = tu ∨ u = tv)
    (ht1u : t1 ≠ tu) (ht1v : t1 ≠ tv) (htuv : tu ≠ tv) :
    Equivalent C (code1xx colX) := by
  have htri : ∀ t : Fin 3, t = t1 ∨ t = tu ∨ t = tv := by
    intro t
    rcases hall t with hv1 | hvX
    · left; exact huniq1 t hv1
    · rcases huniqX t hvX with htu | htv
      · right; left; exact htu
      · right; right; exact htv
  let toFun : Fin 3 → Fin 3 := fun t => if t = t1 then ⟨0, by decide⟩ else if t = tu then ⟨1, by decide⟩ else ⟨2, by decide⟩
  let invFun : Fin 3 → Fin 3 := fun j => if j.val = 0 then t1 else if j.val = 1 then tu else tv
  let p : Fin 3 ≃ Fin 3 :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro t
        rcases htri t with ht1c | htuc | htvc
        · subst t; simp [toFun, invFun]
        · subst t; simp [toFun, invFun, ht1u.symm]
        · subst t; simp [toFun, invFun, ht1v.symm, htuv.symm]
      right_inv := by
        intro j
        fin_cases j
        · simp [toFun, invFun]
        · simp [toFun, invFun, ht1u.symm]
        · simp [toFun, invFun, ht1v.symm, htuv.symm] }
  refine ⟨Equiv.refl (Fin 4), p, fun _ => false, ?_⟩
  intro t
  rcases htri t with ht1c | htuc | htvc
  · subst t
    have hp : p t1 = ⟨0, by decide⟩ := by simp [p, toFun]
    simp [code1xx, hp, hC1]
    change col1 = col1
    rfl
  · subst t
    have hp : p tu = ⟨1, by decide⟩ := by simp [p, toFun, ht1u.symm]
    simp [code1xx, hp, hCu]
    change colX = colX
    rfl
  · subst t
    have hp : p tv = ⟨2, by decide⟩ := by simp [p, toFun, ht1v.symm, htuv.symm]
    simp [code1xx, hp, hCv]
    change colX = colX
    rfl
end N4Code
