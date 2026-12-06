-- Prove2me | solution 1 for ssc_cover_membership_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:22.886763+00:00
-- url     : https://prove2.me/submissions/032fe7b7-46d4-4ea6-85d1-1375cbb31e3a

import Definitions.hex_39.hex_db.Def_SscCanonicalRun
import Definitions.hex_3f.hex_08.Def_SscWordRequest
import Theorems.hex_e3.hex_11.Thm_ssc_cover_membership_workflow
import Theorems.hex_e7.hex_49.Thm_ssc_cover_oracle_membership
import Theorems.hex_a5.hex_92.Thm_ssc_tm_tape_task
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.TapeTask Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords
open Ssc.CoverQueryTask Ssc.CanonicalTask

theorem solution :
    ∃q,∃M : Machine q,∃d,∀{n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (k ell : ℕ),
      S.card≤ell → (∀j∈S,(sets j).card≤k) →
      let w := WordRequest.encode (context sets) (SetMask.write S)
      let N := w.length+2
      ∃t≤N^d*2^(k*ell),HaltsUsing M w
        (fun bits=>∃b : Bool,bits=[b] ∧ (b=true ↔ canonical sets S)) t (N^d) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  obtain ⟨a,run⟩ := ssc_cover_membership_workflow alu
  obtain ⟨e,wrap⟩ := WordRequest.physical (test alu) a
  obtain ⟨q,M,d,compile⟩ := ssc_tm_tape_task (WordRequest.wrap (test alu)) e
  refine ⟨q,M,d,?_⟩
  intro n m sets S k ell card arity w N
  have frame := WordRequest.wordBound (context sets) (SetMask.write S)
  change w.length=_ at frame
  have dims : n≤(context sets).length ∧ m≤(context sets).length := by
    change _≤(framed (natWord n) (framed (natWord m) (framed (CoverMasks.matrix sets) []))).length ∧
      _≤(framed (natWord n) (framed (natWord m) (framed (CoverMasks.matrix sets) []))).length
    simp only [DirectoryBudget.frameLength,lengthNat,List.length_nil]; omega
  have big : 2≤N := by dsimp [N]; omega
  have size : w.length≤N := by dsimp [N]; omega
  have result := run sets S N big (by omega) (by omega)
  have adapted := wrap (context sets) (SetMask.write S) [CoverOracle.member sets S] big size (by simp; omega) result
  obtain ⟨t,time_,cfg,pos,lo,hi,bits,stop,halt,out,eqBits,loBound,hiBound,space,within⟩ :=
    compile w N (covered sets S).card _ big size (WordRequest.clean (context sets) (SetMask.write S)) adapted
  have bound : (covered sets S).card≤k*ell := calc
    _ ≤ S.sum (fun j=>(sets j).card) := Finset.card_biUnion_le
    _ ≤ S.sum (fun _=>k) := Finset.sum_le_sum arity
    _ = k*S.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ card
  exact ⟨t,time_.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1≤2) bound)),
    cfg,pos,lo,hi,bits,stop,halt,out,⟨_,eqBits,ssc_cover_oracle_membership sets S⟩,loBound,hiBound,space,within⟩
