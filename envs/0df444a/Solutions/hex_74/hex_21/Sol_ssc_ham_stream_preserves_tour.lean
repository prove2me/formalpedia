-- Prove2me | solution 1 for ssc_ham_stream_preserves_tour
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:56.399344+00:00
-- url     : https://prove2.me/submissions/f02f098e-1d75-48a3-85ac-e4c28f6b780e

import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_10.hex_97.Def_SscHamStream
import Theorems.hex_f0.hex_a4.Thm_ssc_ham_stream_capacity
import Theorems.hex_b4.hex_08.Thm_ssc_container_fingerprint_stream
import Theorems.hex_fc.hex_f2.Thm_ssc_ham_boundary_representative
import Theorems.hex_fc.hex_de.Thm_ssc_ham_connected_cover_tour
import Theorems.hex_bf.hex_19.Thm_ssc_ham_tour_edge_selection

open Ssc Ssc.HamCuts Ssc.HamStream

theorem solution {n m : ℕ} (src dst : Fin m→Fin (n+1)) (G : Finset (Fin m)) :
    let v := n+1
    let xs := parts src dst G (ell v) (limit v m)
    xs.length<(d v m)^(ell v) ∧ (∀C∈xs,(C∩G).card<2*ell v*d v m) ∧
      (Hamiltonian (graphOf src dst G) ↔ ∃C∈xs,Hamiltonian (graphOf src dst (C∩G))) := by
  intro v xs
  obtain ⟨down,_,mem,count⟩ := ssc_ham_stream_capacity src dst 0 G
  obtain ⟨_,size,small,keep⟩ := ssc_container_fingerprint_stream (family src dst G) down (dPos v m) count
  have eq : xs=(FamilyCursor.stream (Ssc.small (family src dst G) (ell v))).map (Shrink.output (Ssc.small (family src dst G) (ell v)) (min m (ell v*d v m))) := by
    simp only [xs,parts,clipped]
  rw [eq]
  refine ⟨size,fun C h=>(Finset.card_le_card (Finset.inter_subset_left : C∩G⊆C)).trans_lt (small C h),?_⟩
  constructor
  · intro tour
    obtain ⟨S,okay,allTails,_,conn⟩ := ssc_ham_tour_edge_selection src dst 0 G tour
    let R : EdgeRelation (Fin (n+1)) := fun _ _=>False
    have unionEq (T : Finset (Fin m)) : joined (arcRelation src dst T) R=arcRelation src dst T := by funext i j;simp [joined,R]
    obtain ⟨T,minimum,tails,_,cycle,_⟩ := ssc_ham_boundary_representative src dst 0 G S R okay ((unionEq S).symm ▸ conn)
    obtain ⟨C,hC,sub⟩ := keep T ((mem T).2 minimum)
    have first := ssc_ham_connected_cover_tour src dst 0 G T minimum.1 (tails.trans allTails) ((unionEq T) ▸ cycle)
    have inc : graphOf src dst T⊆graphOf src dst (C∩G) := Finset.image_mono _ (Finset.subset_inter sub minimum.1.1)
    obtain ⟨p,path,close⟩ := first
    exact ⟨C,hC,p,fun i=>inc (path i),inc close⟩
  · rintro ⟨C,_,p,path,close⟩
    have inc : graphOf src dst (C∩G)⊆graphOf src dst G := Finset.image_mono _ Finset.inter_subset_right
    exact ⟨p,fun i=>inc (path i),inc close⟩
