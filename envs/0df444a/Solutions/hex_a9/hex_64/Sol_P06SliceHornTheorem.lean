-- Prove2me | solution 1 for P06SliceHornTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:10:54.645073+00:00
-- url     : https://prove2.me/submissions/47413db8-a97b-49b3-88ee-0e3610bab2a7

import Definitions.hex_fa.hex_7c.Def_P06SliceHorn

namespace P06SliceHorn
open MvPolynomial
variable {r : ℕ}

private theorem criterion (S : Finset (Var r)) : Backdoor S ↔
    ∀ i, (i,false) ∈ S ∨ (i,true) ∈ S := by
  constructor
  · intro h i
    obtain ⟨f,hf⟩ := h (fun _ => false)
    by_contra hmiss
    have hl : (i,false) ∉ S := fun p => hmiss (.inl p)
    have hr : (i,true) ∉ S := fun p => hmiss (.inr p)
    let c : Clause r := (i, !f (i,false), !f (i,true))
    exact hf c (by simp [Dropped, c, hl, hr]) (by simp [c, hl, hr])
  · intro h b
    refine ⟨fun _ => false, ?_⟩
    intro c _ both
    exact (h c.1).elim both.1.1 both.2.1

private theorem minimum (r : ℕ) : IsLeast {d | ∃ S : Finset (Var r), Backdoor S ∧ S.card = d} r := by
  constructor
  · let g : Fin r → Var r := fun i => (i,false)
    refine ⟨Finset.univ.image g, (criterion _).mpr (fun i => Or.inl ?_), ?_⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · rw [Finset.card_image_of_injective _ (show Function.Injective g from
        fun _ _ h => congrArg Prod.fst h)]
      simp
  · rintro _ ⟨S,hs,rfl⟩
    have hsub : Finset.univ ⊆ S.image Prod.fst := by
      intro i _
      obtain h | h := (criterion S).mp hs i
      · exact Finset.mem_image.mpr ⟨(i,false),h,rfl⟩
      · exact Finset.mem_image.mpr ⟨(i,true),h,rfl⟩
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem four (i : Fin r) : IsLeast {d | Refutes r d} 1 := by
  let z : Bool → Bool → Poly (Atom r) := fun s t => X (.inr (i,s,t))
  constructor
  · refine ⟨(z false false + z false true) + (z true false + z true true), ?_, ?_, ?_⟩
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      all_goals exact (totalDegree_add _ _).trans (by simp [z])
    · simp [z, clearSlot]
    · have h (a b : Poly (Var r)) : a * b + a * (1 + b) = a := by
        rw [← mul_add, add_comm 1 b, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, mul_one]
      simp only [z,map_add,bind₁_X_right,evaluateSlot,viol,Bool.false_eq_true,if_false,if_true,h]
      rw [add_comm 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rintro d ⟨p,hp,h0,h1⟩
    by_contra! h
    have hd : p.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp hd,bind₁_C_right] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
end P06SliceHorn

open P06SliceHorn
theorem solution : ∀ r : ℕ, 0 < r →
    (¬ ∃ v : P06SliceHorn.Var r → Bool, ∀ c, P06SliceHorn.Holds v c) ∧
    (∀ S : Finset (P06SliceHorn.Var r), P06SliceHorn.Backdoor S ↔
      ∀ i : Fin r, (i,false) ∈ S ∨ (i,true) ∈ S) ∧
    IsLeast {d | ∃ S : Finset (P06SliceHorn.Var r), P06SliceHorn.Backdoor S ∧ S.card = d} r ∧
    IsLeast {d | P06SliceHorn.Refutes r d} 1 := by
  intro r hr
  let i : Fin r := ⟨0,hr⟩
  refine ⟨?_, criterion, minimum r, four i⟩
  rintro ⟨v,hv⟩
  have h := hv (i, !v (i,false), !v (i,true))
  simp [Holds] at h
