-- Prove2me | solution 1 for N4Code.equiv_types3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:43.828316+00:00
-- url     : https://prove2.me/submissions/91df2b6f-cdbb-46b4-9bf0-091579fb90ec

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
theorem _root_.solution (C D : Code 3) (i j k : ℕ) (ρ : Equiv (Fin 4) (Fin 4)) (f : Fin 3 → Bool)
    (t1 t2 t3 : Fin 3)
    (_ht1 : colVal (C t1) = i) (_ht2 : colVal (C t2) = j) (_ht3 : colVal (C t3) = k)
    (huniq1 : ∀ u : Fin 3, colVal (C u) = i → u = t1)
    (huniq2 : ∀ u : Fin 3, colVal (C u) = j → u = t2)
    (huniq3 : ∀ u : Fin 3, colVal (C u) = k → u = t3)
    (htypes : ∀ t : Fin 3, colVal (C t) = i ∨ colVal (C t) = j ∨ colVal (C t) = k)
    (hne12 : t1 ≠ t2) (hne13 : t1 ≠ t3) (hne23 : t2 ≠ t3)
    (hD0 : D 0 = rowPermute ρ (if f t1 then flipCol (C t1) else C t1))
    (hD1 : D 1 = rowPermute ρ (if f t2 then flipCol (C t2) else C t2))
    (hD2 : D 2 = rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) :
    Equivalent C D := by
  have htri : ∀ t : Fin 3, t = t1 ∨ t = t2 ∨ t = t3 := by
    intro t
    rcases htypes t with hv1 | hv2 | hv3
    · left; exact huniq1 t hv1
    · right; left; exact huniq2 t hv2
    · right; right; exact huniq3 t hv3
  let toFun : Fin 3 → Fin 3 := fun t => if t = t1 then ⟨0, by decide⟩ else if t = t2 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  let invFun : Fin 3 → Fin 3 := fun j => if j.val = 0 then t1 else if j.val = 1 then t2 else t3
  let p : Fin 3 ≃ Fin 3 :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro t
        rcases htri t with ht1c | ht2c | ht3c
        · subst t; simp [toFun, invFun]
        · subst t; simp [toFun, invFun, hne12.symm]
        · subst t; simp [toFun, invFun, hne13.symm, hne23.symm]
      right_inv := by
        intro t
        fin_cases t
        · simp [toFun, invFun]
        · simp [toFun, invFun, hne12.symm]
        · simp [toFun, invFun, hne13.symm, hne23.symm] }
  refine ⟨ρ, p, f, ?_⟩
  intro t
  rcases htri t with ht1c | ht2c | ht3c
  · subst t
    have hp : p t1 = ⟨0, by decide⟩ := by simp [p, toFun]
    rw [hp]
    exact hD0
  · subst t
    have hp : p t2 = ⟨1, by decide⟩ := by simp [p, toFun, hne12.symm]
    rw [hp]
    exact hD1
  · subst t
    have hp : p t3 = ⟨2, by decide⟩ := by simp [p, toFun, hne13.symm, hne23.symm]
    rw [hp]
    exact hD2
end N4Code
