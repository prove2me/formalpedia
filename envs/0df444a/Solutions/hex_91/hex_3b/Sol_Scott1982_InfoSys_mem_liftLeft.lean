-- Prove2me | solution 1 for Scott1982.InfoSys.mem_liftLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:12:46.879722+00:00
-- url     : https://prove2.me/submissions/bad62a78-4e81-4a37-b715-fc487c51c602

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement


section
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
private theorem mem_foldr_liftLeft (s : Multiset α) (p : ProdToken A B) :
    p ∈ Multiset.foldr (fun x : α => insert (mkLeft A B x)) (∅ : Finset (ProdToken A B)) s ↔
      ∃ x ∈ s, p = mkLeft A B x := by
  refine Multiset.induction_on s ?_ ?_
  · constructor
    · intro hp
      exact False.elim (Finset.notMem_empty p hp)
    · rintro ⟨_, hx, _⟩
      exact False.elim (by cases hx)
  · intro x t ih
    simp only [Multiset.foldr_cons, Finset.mem_insert, ih, Multiset.mem_cons]
    constructor
    · rintro (hp | ⟨y, hy, hp⟩)
      · exact ⟨x, Or.inl rfl, hp⟩
      · exact ⟨y, Or.inr hy, hp⟩
    · rintro ⟨y, hy, hp⟩
      rcases hy with rfl | hy
      · exact Or.inl hp
      · exact Or.inr ⟨y, hy, hp⟩
namespace ApproximableMap
variable {C : InfoSys γ}
end ApproximableMap
end InfoSys
end Scott1982
end

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys
theorem _root_.solution {v : Finset α} {p : ProdToken A B} :
    p ∈ liftLeft A B v ↔ ∃ x ∈ v, p = mkLeft A B x := by
  unfold liftLeft
  exact mem_foldr_liftLeft A B v.1 p
end Scott1982.InfoSys
