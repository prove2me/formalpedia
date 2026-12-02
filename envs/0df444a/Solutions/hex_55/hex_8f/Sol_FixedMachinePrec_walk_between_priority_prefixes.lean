-- Prove2me | solution 1 for FixedMachinePrec.walk_between_priority_prefixes
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T07:54:17.424518+00:00
-- url     : https://prove2.me/submissions/5605e2ab-98f3-4d9a-bab1-c2c13c8be136

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_82.hex_12.Thm_FixedMachinePrec_common_cutoff_spare_endpoint
import Theorems.hex_1b.hex_f8.Thm_FixedMachinePrec_normalized_prefix_separator

open FixedMachinePrec


set_option maxHeartbeats 1600000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (hm : 3 ≤ m) (W : Finset (Fin N)) (hne : W.Nonempty)
    (pri : List (Fin N)) (hl : IsPriorityList p W pri) (S : List (Finset (Fin N))) (hz : IsNormalized p m W pri S)
    (lo hi : ℕ) (order : lo ≤ hi) (bound : hi ≤ W.card) (ext : Finset (Fin N))
    (up : ∀ x ∈ ext, ∀ y ∈ W, p x y → y ∈ ext) (start : priorityPrefix pri lo ⊆ ext) :
    let sep := fun k t => if t=0 then priorityPrefix pri k ⊆ ext else Separates p S (priorityPrefix pri k) t
    ∃ marks c, (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast? = some c ∧ c ∈ marks ∧
      Separates p S (priorityPrefix pri hi) c ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length ∧ ∃ k, lo ≤ k ∧ k ≤ hi ∧ Separates p S (priorityPrefix pri k) t) ∧
      (0::marks).IsChain (fun a b => ∃ k, lo ≤ k ∧ k ≤ hi ∧ sep k a ∧ sep k b ∧
        ((∃ e ∈ S.getD (b-1) ∅, ∀ y ∈ W \ priorityPrefix pri k, ¬p y e) ∨ (a=0 ∧ b=c ∧ k=hi))) := by
  classical
  let sep := fun k t => if t=0 then priorityPrefix pri k ⊆ ext else Separates p S (priorityPrefix pri k) t
  let link := fun a b => ∃ k, lo ≤ k ∧ k ≤ hi ∧ sep k a ∧ sep k b ∧ ∃ e ∈ S.getD (b-1) ∅, ∀ y ∈ W \ priorityPrefix pri k, ¬p y e
  let Good (l : List ℕ) := (0::l).Pairwise (· < ·) ∧ (0::l).IsChain link ∧ ∀ t ∈ l, 1 ≤ t ∧ t ≤ S.length ∧ ∃ k, lo ≤ k ∧ k ≤ hi ∧ Separates p S (priorityPrefix pri k) t
  have build (d : ℕ) (bd : lo+d ≤ hi) : ∃ l a, Good l ∧ (0::l).getLast? = some a ∧ sep (lo+d) a := by
    induction d with
    | zero => exact ⟨[],0,⟨by simp,by simp,by simp⟩,rfl,by simpa [sep] using start⟩
    | succ d ih =>
      obtain ⟨l,a,g,last,sa⟩ := ih (by omega)
      obtain ⟨t,lt,st,sn,free⟩ := common_cutoff_spare_endpoint m p hp W pri hl S hz (lo+d) a (by omega) ext up sa
      rcases lt.eq_or_lt with rfl|at'
      · exact ⟨l,a,g,last,sn⟩
      · have nz : t≠0 := by omega
        have now : Separates p S (priorityPrefix pri (lo+d)) t := by simpa only [if_neg nz] using st
        have leLast (x) (hx : x ∈ 0::l) : x ≤ a := by
          obtain ⟨i,il,rfl⟩ := List.mem_iff_getElem.mp hx
          have eq : (0::l)[(0::l).length-1] = a := by simpa [List.getLast?_eq_getElem?] using last
          rw [← eq];by_cases e : i=(0::l).length-1
          · simp [e]
          · exact (List.pairwise_iff_getElem.mp g.1 _ _ il (by simp) (by omega)).le
        have edge : link a t := ⟨lo+d,by omega,by omega,sa,st,free at'⟩
        refine ⟨l++[t],t,⟨List.pairwise_append.mpr ⟨g.1,by simp,?_⟩,g.2.1.append (by simp) (by simpa [last] using edge),?_⟩,List.getLast?_append_cons (0::l) t [],sn⟩
        · intro x hx z hz';obtain rfl := List.mem_singleton.mp hz';exact (leLast x hx).trans_lt at'
        · intro x hx;rcases List.mem_append.mp hx with old|ne
          · exact g.2.2 x old
          · obtain rfl := List.mem_singleton.mp ne;exact ⟨now.2.1,now.2.2.1,lo+d,by omega,by omega,now⟩
  obtain ⟨l,a,g,last,endSep⟩ := build (hi-lo) (by omega)
  rw [show lo+(hi-lo)=hi by omega] at endSep
  by_cases zero : a=0
  · subst a
    obtain ⟨c,hc⟩ := normalized_prefix_separator m p hm hp W hne pri hl S hz hi bound
    have nz : c ≠ 0 := by have := hc.2.1;omega
    refine ⟨[c],c,by simp;omega,rfl,by simp,hc,?_,?_⟩
    · intro x hx;obtain rfl := List.mem_singleton.mp hx;exact ⟨hc.2.1,hc.2.2.1,hi,order,le_rfl,hc⟩
    · exact List.isChain_cons_cons.mpr ⟨⟨hi,order,le_rfl,endSep,by simpa only [if_neg nz] using hc,Or.inr ⟨rfl,rfl,rfl⟩⟩,by simp⟩
  · have am : a∈0::l := List.mem_of_mem_getLast? (by simp [last]);refine ⟨l,a,g.1,last,(List.mem_cons.mp am).resolve_left zero,by simpa [sep,zero] using endSep,g.2.2,?_⟩
    exact g.2.1.imp fun _ _ ⟨k,kl,ku,pa,pb,spare⟩ => ⟨k,kl,ku,pa,pb,Or.inl spare⟩
