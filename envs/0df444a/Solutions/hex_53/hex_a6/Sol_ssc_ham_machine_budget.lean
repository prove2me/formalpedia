-- Prove2me | solution 1 for ssc_ham_machine_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:47:17.762189+00:00
-- url     : https://prove2.me/submissions/587b0c40-bbf7-4bda-9fb7-567dc1e07edf

import Definitions.hex_08.hex_a5.Def_SscHamOriginal
import Theorems.hex_c9.hex_e1.Thm_ssc_ham_stream_workflow
import Theorems.hex_23.hex_ec.Thm_ssc_ham_stream_answer
import Theorems.hex_a5.hex_92.Thm_ssc_tm_tape_task

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.HamOriginal
set_option maxHeartbeats 1000000
attribute [local irreducible] HamOriginal.config HamOriginal.result HamOriginal.totalCost

theorem solution :
    ∃q,∃M : Machine q,∃c p : ℕ,0<c ∧ ∀(w : List Symbol) {n : ℕ} (E : Arcs (n+1)),
      Symbol.blank∉w → n+1≤w.length+2 → (n+1)*(n+1)≤w.length+2 →
      HamOriginal.norm (w.flatMap symbolBits)=HamMasks.context (HamExternal.src (n+1)) (HamExternal.dst (n+1)) (HamExternal.labels E) →
      ∃t,HaltsUsing M w (hamAnswer E) t ((w.length+2)^p) ∧ t≤(w.length+2)^p*totalCost E c := by
  obtain ⟨P,e,c,pos,run⟩ := ssc_ham_stream_workflow
  obtain ⟨v,begin_⟩ := transformRun openCode
  obtain ⟨u,end_⟩ := transformRun closeCode
  obtain ⟨h,tail_⟩ := sequenceRun P (transform closeCode) e u
  obtain ⟨j,full⟩ := sequenceRun (transform openCode) (sequence P (transform closeCode)) v h
  obtain ⟨x,firstFit⟩ := NetworkCall.fieldsBound openCode
  let K := 2*(x+2)
  obtain ⟨q,M,D,physical⟩ := ssc_tm_tape_task (sequence (transform openCode) (sequence P (transform closeCode))) j
  refine ⟨q,M,c,K*D+3,pos,?_⟩
  intro w n E clean nbound mbound normalized
  let N := w.length+2
  let B := N^K
  let raw := w.flatMap symbolBits
  let a := threeWords raw [] []
  let cfg := config E
  let fee := totalCost E c
  have big : 2≤N := by dsimp [N];omega
  have Nwide : N≤N^2 := by simpa using Nat.pow_le_pow_right (n:=N) (by omega) (show 1≤2 by decide)
  have ups {t : ℕ} (ht : t≤x+2) : (N^2)^t≤B := by dsimp only [B,K];rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ ht)
  have rawLen : raw.length=2*w.length := VertexProof.stream_length w
  have rawFit : Resources.Fits a (N^2) := RecursiveDriver.fit3 (by nlinarith [show N=w.length+2 from rfl]) (Nat.zero_le _) (Nat.zero_le _)
  have wide : N^2≤B := by simpa using ups (t:=1) (by omega)
  have high := big.trans (Nwide.trans wide)
  have fits := firstFit (N^2) a (big.trans Nwide) rawFit
  have start : opening a=threeWords cfg (SetMask.write (∅:Finset (Fin ((n+1)*(n+1))))) [false] := begins w E normalized
  rw [start] at fits
  have cfgFit : cfg.length≤B := (fits 0).trans (ups (by omega))
  have core := run E high cfgFit (nbound.trans (Nwide.trans wide)) (mbound.trans (Nwide.trans wide))
  have route := begin_ B a high (Resources.fits_mono rawFit wide)
  rw [start] at route
  let endState := threeWords cfg [] [result E]
  have endFit : Resources.Fits endState B := RecursiveDriver.fit3 cfgFit (Nat.zero_le _) (by simp;omega)
  have finish := end_ B endState high endFit
  change Executes (transform closeCode) u B 1 endState (threeWords [result E] [] []) at finish
  have exec := full high (Resources.fits_mono rawFit wide) (Resources.fits_mono fits (ups (by omega))) route
    (tail_ high (Resources.fits_mono fits (ups (by omega))) endFit core finish)
  let L := Nat.clog 2 (1+(fee+1))
  have go := weaken exec (by omega) le_rfl (Nat.le_pow_clog (by decide : 1<2) (1+(fee+1)))
  obtain ⟨t,clock,halt⟩ := physical w B L _ high ((show w.length≤N by dsimp [N];omega).trans (Nwide.trans wide)) clean go
  have fpos : 0<fee := by
    unfold fee HamOriginal.totalCost
    exact Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (HamStream.dPos ..))) (Nat.two_pow_pos _)) _
  have budget : 2^L≤8*fee := (GridBounds.powerClog (c:=1+(fee+1)) (by omega)).trans (by omega)
  have eight : 8≤N^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left big 3)
  have time_ : t≤N^(K*D+3)*fee := calc
    t ≤ B^D*2^L := clock
    _ ≤ B^D*(N^3*fee) := Nat.mul_le_mul_left _ (budget.trans (Nat.mul_le_mul_right _ eight))
    _ = _ := by dsimp only [B];rw [pow_add,←pow_mul];ac_rfl
  have correct : hamAnswer E [result E] := by
    have equiv := ssc_ham_stream_answer E
    cases val : result E
    · exact Or.inr ⟨rfl,fun h=>by have eq := equiv.2 h;rw [val] at eq;contradiction⟩
    · exact Or.inl ⟨rfl,equiv.1 val⟩
  obtain ⟨state,position,lo,hi,bits,path,stop,output,ans,low,high_,space,inside⟩ := halt
  have room : B^D≤N^(K*D+3) := by dsimp only [B];rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨t,⟨state,position,lo,hi,bits,path,stop,output,ans ▸ correct,low,high_,space.trans room,inside⟩,time_⟩
