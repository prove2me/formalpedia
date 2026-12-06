-- Prove2me | solution 1 for ssc_ham_tour_edge_selection
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.385222+00:00
-- url     : https://prove2.me/submissions/e25aeaab-484d-41bd-8676-03c55eeeea27

import Definitions.hex_18.hex_52.Def_SscArcLabels
import Mathlib.Logic.Equiv.Fin.Rotate
open Ssc Ssc.HamCuts

theorem solution {m n : ℕ} (src dst : Fin m → Fin (n+1)) (root : Fin (n+1)) (G : Finset (Fin m))
    (tour : Hamiltonian (graphOf src dst G)) :
    ∃ S, Valid src dst G S ∧ S.image src=Finset.univ ∧ S.image dst=Finset.univ ∧
      Connected root (arcRelation src dst S) := by
  classical
  obtain ⟨order,along,close⟩ := tour
  let rot := finRotate (n+1)
  have step (i : Fin n) : rot i.castSucc=i.succ := finRotate_of_lt i.isLt
  have present (i : Fin (n+1)) : (order i,order (rot i))∈graphOf src dst G := by
    induction i using Fin.lastCases with
    | last => simpa [rot,finRotate_last] using close
    | cast i => simpa [step] using along i
  choose pick inG ends using fun i=>Finset.mem_image.mp (present i)
  have srcAt (i) : src (pick i)=order i := congrArg Prod.fst (ends i)
  have dstAt (i) : dst (pick i)=order (rot i) := congrArg Prod.snd (ends i)
  let S := Finset.univ.image pick
  have picked (i) : pick i∈S := Finset.mem_image_of_mem pick (Finset.mem_univ i)
  have okay : Valid src dst G S := by
    refine ⟨?_,?_,?_⟩
    · rintro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact inG i
    · rintro e he f hf eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      rw [srcAt,srcAt] at eq; exact congrArg pick (order.injective eq)
    · rintro e he f hf eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      rw [dstAt,dstAt] at eq; exact congrArg pick (rot.injective (order.injective eq))
  refine ⟨S,okay,?_,?_,?_⟩
  · apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i,rfl⟩ := order.surjective x
    exact Finset.mem_image.mpr ⟨pick i,picked i,srcAt i⟩
  · apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨j,rfl⟩ := order.surjective x
    obtain ⟨i,rfl⟩ := rot.surjective j
    exact Finset.mem_image.mpr ⟨pick i,picked i,dstAt i⟩
  · have ordered (i : Fin (n+1)) : Relation.EqvGen (arcRelation src dst S) (order 0) (order i) := by
      induction i using Fin.induction with
      | zero => exact .refl _
      | succ i ih => exact .trans _ _ _ ih (.rel _ _ ⟨pick i.castSucc,picked _,srcAt _,(dstAt _).trans (congrArg order (step i))⟩)
    obtain ⟨j,rfl⟩ := order.surjective root
    intro x
    obtain ⟨k,rfl⟩ := order.surjective x
    exact .trans _ _ _ (.symm _ _ (ordered j)) (ordered k)
