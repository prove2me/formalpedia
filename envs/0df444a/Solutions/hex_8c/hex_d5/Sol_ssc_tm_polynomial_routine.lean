-- Prove2me | solution 1 for ssc_tm_polynomial_routine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:24.705713+00:00
-- url     : https://prove2.me/submissions/1852f54b-d422-40aa-8946-b8e2d3725e52

import Definitions.hex_77.hex_aa.Def_SscWordResourceBounds
import Theorems.hex_ce.hex_30.Thm_ssc_tm_word_routine

open Ssc Ssc.StackCode Ssc.WordCode Ssc.WordCode.Resources

private theorem inputFits {k : ℕ} (w : List Symbol) :
    Fits (initialBanks k w) (2*w.length) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [initialBanks,← binary_length w,binaryTape] using (Nat.le_refl ((w.flatMap symbolBits).length))
  · simp [initialBanks]

theorem solution {k : ℕ} (p : Proc (k+1)) (poly : PolyProc p) :
    ∃ (q : ℕ) (M : Machine q) (d : ℕ), 0<d ∧
      ∀ (n : ℕ) (w : List Symbol), 2≤n → w.length≤3*n+2 → Symbol.blank∉w →
      ∃ t≤n^d, HaltsUsing M w (fun out => out=p.result (initialBanks k w) 0) t (n^d) := by
  obtain ⟨f,hf⟩ := poly
  obtain ⟨q,M,run⟩ := ssc_tm_word_routine p
  let base := Bound.add (.mul (.const 16) .size)
    (.add (.const (4*(k+4)+100)) (f.substitute (.mul (.const 8) .size)))
  let peak := Bound.mul (.const 100) (.mul base base)
  obtain ⟨d,degree⟩ := peak.power
  refine ⟨q,M,d+1,Nat.succ_pos _,?_⟩
  intro n w hn len clean
  let s := initialBanks k w
  let total := p.bound s+1
  let cells := 2*w.length+(k+4)+total
  let v := 16*n+(4*(k+4)+100)+f.eval (8*n)
  have initial : Fits s (8*n) := fits_mono (inputFits w) (by omega)
  have price := (hf (8*n) s (by omega) initial).1
  have elapsed : total≤v := by dsimp [total,v]; omega
  have width : cells+1≤v := by dsimp [cells,total,v]; omega
  have tape : 2*w.length+cells+3≤v := by dsimp [cells,total,v]; omega
  have small : w.length+1≤v := by dsimp [v]; omega
  have pos : 1≤v := by dsimp [v]; omega
  have sq : v≤v*v := by simpa using Nat.mul_le_mul_left v pos
  have cst : 3*(k+3)+8≤v := by dsimp [v]; omega
  have m1 := Nat.mul_le_mul (show w.length≤v by omega) small
  have m2 := Nat.mul_le_mul width elapsed
  have estimate : 3*w.length*(w.length+1)+8*w.length+3*(k+3)+8+8*(cells+1)*total ≤ 100*(v*v) := by
    simp only [Nat.mul_assoc]
    omega
  have hpower : 100*(v*v) ≤ n^(d+1) := by
    have exactBound : peak.eval n = 100*(v*v) := by simp [v,peak,base,Bound.eval,Nat.add_assoc]
    rw [←exactBound]
    exact (degree n hn).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨t,ht,body⟩ := run w clean
  refine ⟨t,ht.trans (estimate.trans hpower),?_⟩
  obtain ⟨cfg,pos',lo,hi,bits,steps,halt,read,ans,lo0,len0,cap,inside⟩ := body
  refine ⟨cfg,pos',lo,hi,bits,steps,halt,read,ans,lo0,len0,cap.trans ?_,inside⟩
  exact tape.trans (sq.trans ((show v*v≤100*(v*v) by omega).trans hpower))
