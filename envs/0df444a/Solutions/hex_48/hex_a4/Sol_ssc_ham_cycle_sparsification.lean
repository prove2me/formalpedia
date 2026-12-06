-- Prove2me | solution 1 for ssc_ham_cycle_sparsification
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:39.733509+00:00
-- url     : https://prove2.me/submissions/b89cbb9b-353c-4d7c-951c-cf9432646700

import Definitions.hex_18.hex_52.Def_SscArcLabels
import Theorems.hex_b9.hex_dd.Thm_ssc_ham_boundary_sparsification
import Theorems.hex_fc.hex_de.Thm_ssc_ham_connected_cover_tour
import Theorems.hex_bf.hex_19.Thm_ssc_ham_tour_edge_selection
import Mathlib.Analysis.Complex.ExponentialBounds
open Ssc Ssc.HamCuts

theorem solution {n ell : ℕ} (E : Arcs (n+1)) (pos : 0<ell) (half : ell≤(n+1)/2) :
    let d := 4*(Real.exp 1*(n+1 : ℕ)/ell)^2
    ∃ K : Finset (Arcs (n+1)), (K.card : ℝ)<d^ell ∧
      (∀ C∈K, C⊆E ∧ (C.card : ℝ)<2*ell*d) ∧
      (Hamiltonian E ↔ ∃ C∈K, Hamiltonian C) := by
  classical
  let edges := E.equivFin.symm
  let src := fun i => (edges i).val.1
  let dst := fun i => (edges i).val.2
  let G := (Finset.univ : Finset (Fin E.card))
  have mono {A B : Finset (Fin E.card)} (h : A⊆B) : graphOf src dst A⊆graphOf src dst B := Finset.image_mono _ h
  have complete : graphOf src dst G=E := by
    ext e
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (edges i).property
    · intro h
      obtain ⟨i,hi⟩ := edges.surjective ⟨e,h⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  obtain ⟨bags,num,fits,keep⟩ := ssc_ham_boundary_sparsification src dst 0 G pos half
  let K := bags.image (graphOf src dst)
  have monotour {A B : Arcs (n+1)} (incl : A⊆B) : Hamiltonian A → Hamiltonian B := by
    rintro ⟨order,steps,close⟩
    exact ⟨order,fun i=>incl (steps i),incl close⟩
  have subset {C} (hc : C∈bags) : graphOf src dst C⊆E := (mono (fits C hc).1).trans (le_of_eq complete)
  refine ⟨K,lt_of_le_of_lt (by exact_mod_cast (Finset.card_image_le : K.card≤bags.card)) num,?_,?_⟩
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨subset hc,lt_of_le_of_lt (by exact_mod_cast (Finset.card_image_le : (graphOf src dst C).card≤C.card)) (fits C hc).2⟩
  · constructor
    · intro tour
      obtain ⟨S,sv,st,_,sc⟩ := ssc_ham_tour_edge_selection src dst 0 G ((congrArg (fun H : Arcs (n+1) => Hamiltonian H) complete).mpr tour)
      let empty : EdgeRelation (Fin (n+1)) := fun _ _ => False
      have rest (T) : joined (arcRelation src dst T) empty=arcRelation src dst T := by
        funext u v; simp [joined,empty]
      obtain ⟨C,hc,T,sub,tv,ts,_,tc,_⟩ := keep empty S sv ((rest S).symm ▸ sc)
      exact ⟨graphOf src dst C,Finset.mem_image_of_mem _ hc,monotour (mono sub)
        (ssc_ham_connected_cover_tour src dst 0 G T tv (ts.trans st) ((rest T) ▸ tc))⟩
    · rintro ⟨D,hd,tour⟩
      obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hd
      exact monotour (subset hc) tour
