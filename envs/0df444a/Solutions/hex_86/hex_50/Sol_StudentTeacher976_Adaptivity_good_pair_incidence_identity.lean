-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_incidence_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:05:30.336885+00:00
-- url     : https://prove2.me/submissions/9b6c1083-c1c7-416f-90c9-6b6d102be6ff

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.GoodPairIncidence

/-- Count every good vertex of every k-set, without choosing one or assuming uniqueness. -/
theorem identity {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0<k) (G : Finset α→α→Prop) :
    (∑ V∈U.powersetCard k,(V.filter fun x=>G (V.erase x) x).card)=
      ∑ S∈U.powersetCard (k-1),(U.filter fun x=>x∉S ∧ G S x).card := by
  classical
  let P := (U.powersetCard (k-1)).sigma fun S=>U.filter fun x=>x∉S ∧ G S x
  let Q := (U.powersetCard k).sigma fun V=>V.filter fun x=>G (V.erase x) x
  have hp (p : (S : Finset α)×α) (h : p∈P) :
      p.1⊆U ∧ p.1.card=k-1 ∧ p.2∈U ∧ p.2∉p.1 ∧ G p.1 p.2 := by
    simpa only [P,Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_filter,and_assoc] using h
  have herase (p : (S : Finset α)×α) (h : p∈P) :
      (insert p.2 p.1).erase p.2=p.1 := Finset.erase_insert (hp p h).2.2.2.1
  have hbij : P.card=Q.card := by
    apply Finset.card_bij (fun p _=>(⟨insert p.2 p.1,p.2⟩ : (S : Finset α)×α))
    · intro p h
      obtain ⟨hSU,hc,hx,hn,hG⟩ := hp p h
      simp only [Q,Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_filter]
      refine ⟨⟨Finset.insert_subset hx hSU,?_⟩,Finset.mem_insert_self _ _,?_⟩
      · rw [Finset.card_insert_of_notMem hn,hc];omega
      · rw [herase p h];exact hG
    · intro p hp' p' hp'' he
      have hsets : insert p.2 p.1=insert p'.2 p'.1 := congrArg Sigma.fst he
      have hval : p.2=p'.2 := by simpa using congrArg (fun a : (S : Finset α)×α=>a.2) he
      have hfst : p.1=p'.1 := by
        calc
          p.1=(insert p.2 p.1).erase p.2 := (herase p hp').symm
          _=(insert p'.2 p'.1).erase p'.2 := by rw [hsets,hval]
          _=p'.1 := herase p' hp''
      cases p;cases p';simp_all
    · intro a ha
      obtain ⟨hVU,hc,hx,hG⟩ : a.1⊆U ∧ a.1.card=k ∧ a.2∈a.1 ∧ G (a.1.erase a.2) a.2 := by
        simpa only [Q,Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_filter,and_assoc] using ha
      refine ⟨⟨a.1.erase a.2,a.2⟩,?_,?_⟩
      · simp only [P,Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_filter]
        refine ⟨⟨(Finset.erase_subset _ _).trans hVU,by rw [Finset.card_erase_of_mem hx,hc]⟩,
          hVU hx,Finset.notMem_erase _ _,hG⟩
      · simp only [Finset.insert_erase hx]
  calc
    (∑V∈U.powersetCard k,(V.filter fun x=>G (V.erase x) x).card)=Q.card := (Finset.card_sigma _ _).symm
    _=P.card := hbij.symm
    _=_ := Finset.card_sigma _ _
end StudentTeacher976.Adaptivity.GoodPairIncidence
end

section
open scoped BigOperators Classical
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0<k) (G : Finset α→α→Prop) :
    (∑ V∈U.powersetCard k,(V.filter fun x=>G (V.erase x) x).card)=
      ∑ S∈U.powersetCard (k-1),(U.filter fun x=>x∉S ∧ G S x).card := StudentTeacher976.Adaptivity.GoodPairIncidence.identity U k hk G
end
