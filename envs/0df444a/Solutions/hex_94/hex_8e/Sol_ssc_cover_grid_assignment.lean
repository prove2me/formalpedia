-- Prove2me | solution 1 for ssc_cover_grid_assignment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:37:30.422524+00:00
-- url     : https://prove2.me/submissions/95b3fc1f-4de3-4187-90a7-02b835ed9f5e

import Definitions.hex_01.hex_20.Def_SscCoverGrid
import Theorems.hex_32.hex_d9.Thm_ssc_polynomial_subset_decoder
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.CoverGrid

theorem solution {n m z : ℕ} (D : CoverGrid.Data n m z) (s : ℕ)
    (allowed : ∀p q : Fin z,D.quota p.val q.val≤D.sizes p.val q.val) :
    0<PredicateNetwork.count CoverGate.gate (network D s) ↔
      ∃T : Selection D,(∀p q,(T p q).card=D.quota p.val q.val) ∧ (∀p,rowOK D T p) ∧ ∀q,colOK D T q := by
  classical
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  rw [PredicateNetwork.positive]
  constructor
  · rintro ⟨x,good⟩
    refine ⟨selected D x,?_,(checks D s x).1 good⟩
    intro p q
    exact BlockChoice.cardinality alu (allowed p q) _ (GridPorts.bitsLength x p.val q.val)
  · rintro ⟨T,cards,L,R⟩
    have codes (p q : Fin z) : ∃w : List Bool,w.length=width D p.val q.val ∧
        BlockChoice.take (D.sizes p.val q.val) (D.quota p.val q.val) w=T p q := by
      let E := D.sizes p.val q.val
      let A := (T p q).image Fin.val
      have sub : A⊆Finset.range E := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr j.isLt
      have card : A.card=D.quota p.val q.val :=
        (Finset.card_image_of_injective _ Fin.val_injective).trans (cards p q)
      obtain ⟨x,len,read⟩ := ssc_polynomial_subset_decoder.2 E (D.quota p.val q.val) A sub card
      exact ⟨x,len,(congrArg (SetMask.read E) read).trans (CoverPiece.readBitmap E (T p q))⟩
    choose word len decoded using codes
    let words (p q : ℕ) := if hp : p<z then (if hq : q<z then word ⟨p,hp⟩ ⟨q,hq⟩ else []) else []
    have atCell (p q : Fin z) : words p.val q.val=word p q := by simp [words,p.isLt,q.isLt]
    let x := GridBits.assignment (z:=z) (f:=width D) words
    have chosen : selected D x=T := by
      funext p q
      have correct := GridBits.cell (f:=width D) words p q ((congrArg List.length (atCell p q)).trans (len p q))
      change GridPorts.bits x p.val q.val=words p.val q.val at correct
      change BlockChoice.take _ _ (GridPorts.bits x p.val q.val)=_
      rw [correct,atCell,decoded]
    exact ⟨x,(checks D s x).2 (chosen ▸ And.intro L R)⟩
