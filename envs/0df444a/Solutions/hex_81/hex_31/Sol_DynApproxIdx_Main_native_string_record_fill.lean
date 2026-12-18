-- Prove2me | solution 1 for DynApproxIdx.Main.native_string_record_fill
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T09:31:04.060164+00:00
-- url     : https://prove2.me/submissions/8a65650f-aa6b-4f6f-930b-d89828eb59f1

import Definitions.hex_c8.hex_13.Def_DynApproxIdx_Main_NativeStringRecordFill
namespace DynApproxIdx.Main.StringDrivers.Boot
open RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
variable {R b off stride j n r d : ℕ} {s t : NatState} {f : ℕ → ℕ}

theorem write_run (hb : b < 9) (hd : s.mem b + off = d) (lo : 128 ≤ d)
    (ho : off < R) (hs : stride < R) (hj : j ≤ stride)
    (hf : ∀ a < stride, f a < 9) (sm : ∀ i < 9, s.mem i < R)
    (hn : s.mem 9 = n) (hnR : n < R) :
    ∃ t, BEval R (write b off stride f j) s j t ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀ a < j, t.mem (d+stride*n+a) = s.mem (f a)) ∧
      ∀ i, i < d+stride*n ∨ d+stride*n+j ≤ i → t.mem i = s.mem i := by
  induction j with
  | zero => exact ⟨s,.skip _,rfl,rfl,by simp,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨t,ev,hin,hout,out,fr⟩ := ih (by omega)
    have base := (fr b (.inl (by omega))).trans (rfl : s.mem b = s.mem b)
    have ix := (fr 9 (.inl (by omega))).trans hn
    have fj := hf j (by omega)
    have val := fr (f j) (.inl (by omega))
    let addr := reg b + RangeTree.RAM.Expr.lit off + RangeTree.RAM.Expr.lit stride * reg 9 + RangeTree.RAM.Expr.lit j
    have ea : addr.eval t.mem = d+stride*n+j := by
      change t.mem b + off + stride * t.mem 9 + j = _
      rw [base,hd,ix]
    have sa : addr.small R t.mem :=
      ⟨⟨⟨⟨.inl (by omega),by have := sm b hb;omega⟩,ho⟩,⟨hs,⟨.inl (by decide),by omega⟩⟩⟩,(show j<R by omega)⟩
    have put : BEval R (.store addr (reg (f j))) t 1 (t.put (d+stride*n+j) (s.mem (f j))) := by
      rw [← ea,← val]
      exact .store sa (.inr (by rw [ea];omega)) ⟨.inl (by omega),by have := sm (f j) fj;omega⟩
    refine ⟨_,.seq ev put,hin,hout,?_,?_⟩
    · intro a ha
      by_cases e : a = j
      · subst a; simp [NatState.put]
      · exact (Function.update_of_ne (by omega : d+stride*n+a ≠ d+stride*n+j) _ _).trans (out a (by omega))
    · intro i h
      exact (Function.update_of_ne (by omega : i ≠ d+stride*n+j) _ _).trans (fr i (by omega))

theorem loop_run (hb : b < 9) (lo : 128 ≤ d) (ho : off < R) (hs : stride < R)
    (hf : ∀ a < stride, f a < 9) (big : 1 < R)
    (hd : s.mem b + off = d) (sm : ∀ i < 9, s.mem i < R)
    (hn : s.mem 9 = n) (hnR : n < R) :
    ∃ t, BEval R (loop b off stride f) s ((stride+2)*n+1) t ∧ Written s t d stride n f := by
  induction n generalizing s with
  | zero =>
    exact ⟨s,.stop ⟨(show 0<R by omega),⟨.inl (by decide),by omega⟩⟩
      (show s.mem 9 ≤ 0 by omega),rfl,rfl,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := s.put 9 n
    have dec : BEval R (.set 9 (reg 9-1)) s 1 u := by
      have he : (reg 9-1).eval s.mem = n := by change s.mem 9-1=n;omega
      unfold u;conv_rhs => rw [← he]
      exact .set ⟨⟨.inl (by decide),by omega⟩,big⟩
    have eq (i) (hi : i ≠ 9) : u.mem i=s.mem i := Function.update_of_ne hi _ _
    have usmall (i) (hi : i < 9) : u.mem i < R := (eq i (by omega)).trans_lt (sm i hi)
    have un : u.mem 9 = n := by simp [u,NatState.put]
    obtain ⟨t,ev,hin,hout,out,fr⟩ := write_run hb (by rw [eq b (by omega)];exact hd : u.mem b+off=d)
      lo ho hs le_rfl hf usmall un (by omega)
    have old (i) (hi : i ≠ 9) (sep : i < d+stride*n ∨ d+stride*n+stride ≤ i) :=
      (fr i sep).trans (eq i hi)
    obtain ⟨v,rest,g⟩ := ih (s:=t) (by rw [old b (by omega) (.inl (by omega)),hd])
      (fun i hi => (old i (by omega) (.inl (by omega))).trans_lt (sm i hi))
      ((fr 9 (.inl (by omega))).trans un) (by omega)
    rw [Nat.mul_succ,show (stride+2)*n+(stride+2)+1=1+(1+stride)+((stride+2)*n+1) by omega]
    refine ⟨v,.more ⟨(show 0<R by omega),⟨.inl (by decide),by omega⟩⟩
      (show 0<s.mem 9 by omega) (.seq dec ev) rest,g.input.trans hin,g.output.trans hout,?_,?_⟩
    · intro k hk a ha
      have fa := hf a ha
      by_cases e : k = n
      · subst k
        rw [g.same _ (by omega) (.inr (by omega)),out a ha,eq _ (by omega)]
      · rw [g.atCell k (by omega) a ha,old _ (by omega) (.inl (by omega))]
    · intro i hi sep
      rw [Nat.mul_succ] at sep
      exact (g.same i hi (by omega)).trans (old i hi (by omega))

theorem fill_run (hb : b < 9) (hr : r < 9) (lo : 128 ≤ d) (ho : off < R) (hs : stride < R)
    (hf : ∀ a < stride, f a < 9) (big : 1 < R)
    (hd : s.mem b + off = d) (sm : ∀ i < 9, s.mem i < R)
    (hn : s.mem r = n) (hnR : n + 1 < R) :
    ∃ t, BEval R (fill b off stride f r) s (charge stride n) t ∧ Written s t d stride (n+1) f := by
  let u := s.put 9 (n+1)
  have start : BEval R (.set 9 (reg r+1)) s 1 u := by
    have he : (reg r+1).eval s.mem = n+1 := by change s.mem r+1=_;rw [hn]
    unfold u;conv_rhs => rw [← he]
    exact .set ⟨⟨.inl (by omega),sm r hr⟩,big⟩
  have eq (i) (hi : i ≠ 9) : u.mem i=s.mem i := Function.update_of_ne hi _ _
  obtain ⟨t,ev,g⟩ := loop_run (s:=u) hb lo ho hs hf big (by rw [eq b (by omega),hd])
    (fun i hi => (eq i (by omega)).trans_lt (sm i hi)) (by simp [u,NatState.put]) hnR
  exact ⟨_,.seq start ev,g.input,g.output,
    fun k hk a ha => (g.atCell k hk a ha).trans (eq _ (ne_of_lt (hf a ha))),
    fun i hi sep => (g.same i hi sep).trans (eq i hi)⟩


theorem write_room (b off stride : ℕ) (f : ℕ → ℕ) (j : ℕ) : (write b off stride f j).room := by
  induction j with
  | zero => trivial
  | succ j ih => simp [write,Cmd.room,RangeTree.RAM.Expr.need,ih] <;> decide

theorem fill_room (b off stride : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    (fill b off stride f r).room := by
  simp [fill,loop,Cmd.room,RangeTree.RAM.Expr.need,write_room] <;> decide

end DynApproxIdx.Main.StringDrivers.Boot

theorem solution : DynApproxIdx.Main.StringDrivers.Boot.RecordFill := by
  intro b off stride f r
  refine ⟨DynApproxIdx.Main.StringDrivers.Boot.fill_room _ _ _ _ _, ?_⟩
  intro R n d s
  exact DynApproxIdx.Main.StringDrivers.Boot.fill_run
