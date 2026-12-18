-- Prove2me | solution 1 for DynApproxIdx.Main.native_string_boot
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T09:34:00.947464+00:00
-- url     : https://prove2.me/submissions/f1a03312-d470-4d0a-a94c-4e0d97d55ca5

import Definitions.hex_bc.hex_a1.Def_DynApproxIdx_Main_NativeStringBoot
import Theorems.hex_81.hex_31.Thm_DynApproxIdx_Main_native_string_record_fill
namespace DynApproxIdx.Main.StringDrivers.Boot
open RangeTree.RAM NativeLiteralSliceEqual
open StaticErrataOracleIndex (Corpus wordAt)
theorem size_empty (n : ℕ) : (emptyCorpus n).size = n := by simp [emptyCorpus]

theorem read_empty (n h : ℕ) : wordAt (emptyCorpus n) h = [] := by
  simp [wordAt,emptyCorpus,Array.getElem?_replicate]
  split <;> rfl

theorem schedule_len (masks : List (Finset ParseSymbol)) :
    (schedule masks).length = 2*masks.length := by
  induction masks <;> simp [schedule, *] <;> omega

def blank (op : FragmentPass) : Side :=
  ⟨⟨0,0,half op,0,0⟩,none,ParseSymbol.letter⟩

structure BlankRows (m : ℕ → ℕ) (F D : ℕ) : Prop where
  cells : ∀ k < D+1, ∀ j < 10, m (F+10*k+j) = if j=7 then 1 else 0

variable {R H q F d D B p n : ℕ} {a : Finset ParseSymbol}
  {m : ℕ → ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}

theorem empty_row (op : FragmentPass) (low : 128 ≤ d) (hi : d+5 ≤ q) (big : 0<R)
    (atd : ∀ i < 5, m (d+i) = if i=2 ∧ half op=true then 1 else 0) :
    RowSource R q d name inv op [] (blank op) m := by
  refine ⟨low,hi,?_,big,big,rfl,rfl,rfl,by trivial,by simp [Names]⟩
  rintro ⟨i,hi⟩
  simp only [FixedScaleController.rowAddress,Nat.mul_zero,Nat.add_zero]
  rw [atd _ hi]
  cases op <;> interval_cases i <;> rfl

theorem blank_shelf (masks : List (Finset ParseSymbol)) (lo : 128 ≤ F)
    (hi : F+10*(masks.length+1) ≤ q) (big : 0<R)
    (rows : BlankRows m F masks.length) :
    Shelf F R H q F name inv m F [] (schedule masks) := by
  have tag : Terminal R q F name inv [] m :=
    ⟨lo,by omega,by simp,rows.cells 0 (by omega) 0 (by decide),by simp [Names]⟩
  suffices h : ∀ (ms : List (Finset ParseSymbol)) (i : ℕ), i + ms.length = masks.length →
      Shelf F R H q F name inv m (F+10*i) [] (schedule ms) from h masks 0 (by simp)
  intro ms
  induction ms with
  | nil => intro i _; exact .last le_rfl tag
  | cons a as ih =>
    intro i hlen
    rw [List.length_cons] at hlen
    have r1 : RowSource R q (F+10*i) name inv .runs [] (blank .runs) m := by
      apply empty_row _ (by omega) (by omega) big
      intro j hj
      rw [rows.cells i (by omega) j (by omega)]
      simp [half,show j ≠ 7 by omega]
    have r2 : RowSource R q (F+10*i+5) name inv (.half a) [] (blank (.half a)) m := by
      apply empty_row _ (by omega) (by omega) big
      intro j hj
      rw [Nat.add_assoc,rows.cells i (by omega) (5+j) (by omega)]
      simp [half,show (5+j=7) ↔ j=2 by omega]
    refine .step (by omega) (by simp [Rooted,blank]) r1 (Nat.zero_le _)
      (.step (by omega) (by simp [Rooted,blank]) r2 (Nat.zero_le _) ?_)
    rw [show F+10*i+5+5=F+10*(i+1) by omega]
    exact ih (i+1) (by omega)


end DynApproxIdx.Main.StringDrivers.Boot
namespace DynApproxIdx.Main.StringDrivers.Boot
open RangeTree.RAM NativeLiteralSliceEqual
open StaticErrataOracleIndex (Corpus wordAt)
theorem cost_exact (n D : ℕ) : cost n D = 6*n + 12*D + 30 := by
  unfold cost charge
  omega

variable {R F H q B p n D : ℕ} {s t : NatState}
    {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}

theorem Args.frame (args : Args F q B p n D s) (fr : ∀ j < 9, t.mem j=s.mem j) :
    Args F q B p n D t :=
  ⟨(fr _ (by decide)).trans args.base,(fr _ (by decide)).trans args.count,
    (fr _ (by decide)).trans args.passes,(fr _ (by decide)).trans args.tmp,
    (fr _ (by decide)).trans args.bound,(fr _ (by decide)).trans args.rows,
    (fr _ (by decide)).trans args.rounds,(fr _ (by decide)).trans args.zero,
    (fr _ (by decide)).trans args.one⟩

theorem Args.small (args : Args F q B p n D s) (h : Space R F q B p n D) :
    ∀ j < 9, s.mem j < R := by
  obtain ⟨a,b,c,d,e,f,g,i,l⟩ := args
  obtain ⟨_,hs,_,_,_,_⟩ := h
  unfold slot at hs
  intro j hj
  interval_cases j <;> omega

theorem boot_eval (record : RecordFill) (masks : List (Finset ParseSymbol)) (h : Space R F q B p n masks.length)
    (args : Args F q B p n masks.length s) :
    ∃ t, BEval R boot s (cost n masks.length) t ∧
      Pool F R H q B p (schedule masks) name inv t.mem (emptyCorpus n) ∧
      t.input=s.input ∧ t.output=s.output ∧
      ∀ j, 128 ≤ j → (j < p ∨ q ≤ j) → t.mem j=s.mem j := by
  have fill_run {b off stride : ℕ} {f : ℕ → ℕ} {r R n d : ℕ} {s : NatState} :=
    (record b off stride f r).2 R n d s
  have lo := h.low
  have gap := h.slots
  unfold slot at gap
  have len := h.rows
  have lim := h.fits
  have high : F ≤ q := by omega
  have big : 1 < R := by omega
  obtain ⟨u,h1,g1⟩ := fill_run (b:=0) (off:=0) (stride:=4) (f:=headField)
    (by decide) (by decide) lo (by omega) (by omega)
    (by unfold headField; intros;omega) big (by rw [args.base,Nat.add_zero]) (args.small h)
    args.zero (by omega)
  have au := args.frame (t:=u) (fun j hj => g1.same j (by omega) (.inl (by omega)))
  obtain ⟨v,h2,g2⟩ := fill_run (b:=0) (off:=4) (stride:=4) (f:=descField)
    (by decide) (by decide) (show 128 ≤ p+4 by omega) (by omega) (by omega)
    (by intro j _;unfold descField;split <;> decide) big (by rw [au.base]) (au.small h)
    au.count (by omega)
  have av := au.frame (t:=v) (fun j hj => g2.same j (by omega) (.inl (by omega)))
  obtain ⟨t,h3,g3⟩ := fill_run (b:=5) (off:=0) (stride:=10) (f:=rowField)
    (by decide) (by decide) (show 128 ≤ F by omega) (by omega) (by omega)
    (by intro j _;unfold rowField;split <;> decide) big (by rw [av.rows,Nat.add_zero]) (av.small h)
    av.rounds (by omega)
  have rows : BlankRows t.mem F masks.length := by
    constructor
    intro k hk j hj
    rw [g3.atCell k hk j hj]
    unfold rowField
    split
    · exact av.one
    · exact av.zero
  have head (i : ℕ) (hi : i < 4) : t.mem (p+i) = s.mem (i+1) := by
    rw [g3.same _ (by omega) (.inl (by omega)),g2.same _ (by omega) (.inl (by omega))]
    exact g1.atCell 0 (by decide) i hi
  refine ⟨t,.seq h1 (.seq h2 h3),?_,g3.input.trans (g2.input.trans g1.input),
    g3.output.trans (g2.output.trans g1.output),?_⟩
  · refine ⟨lo,by rw [size_empty];exact h.slots,high,lim,by rw [schedule_len];omega,h.bound,
      by rw [size_empty];exact h.capacity,?_,?_,?_,?_,?_⟩
    · rw [size_empty];exact (head 0 (by decide)).trans args.count
    · rw [schedule_len];exact (head 1 (by decide)).trans args.passes
    · exact (head 2 (by decide)).trans args.tmp
    · exact (head 3 (by decide)).trans args.bound
    intro k hk
    rw [size_empty] at hk
    rw [read_empty]
    have field (j : ℕ) (hj : j < 4) : t.mem (slot p k+j) = u.mem (descField j) := by
      unfold slot
      rw [g3.same _ (by omega) (.inl (by omega))]
      exact g2.atCell k (by omega) j hj
    refine ⟨⟨F,F,F⟩,⟨(field 0 (by decide)).trans au.zero,(field 1 (by decide)).trans au.rows,
      (field 2 (by decide)).trans au.rows,(field 3 (by decide)).trans au.rows⟩,
      Nat.zero_le _,le_rfl,by simp;omega,?_,by simp;omega,by simp;omega,?_⟩
    · intro i hi
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact rows.cells 0 (by omega) 0 (by decide)
    · exact blank_shelf masks (by omega) len (by omega) rows
  · intro j hj sep
    rw [g3.same _ (by omega) (by omega),g2.same _ (by omega) (by omega),
      g1.same _ (by omega) (by omega)]


theorem boot_spec (record : RecordFill) : BootSpec := by
  refine ⟨⟨(record _ _ _ _ _).1,(record _ _ _ _ _).1,(record _ _ _ _ _).1⟩,cost_exact,?_⟩
  intro R F H q B p n s name inv masks
  exact boot_eval record masks

end DynApproxIdx.Main.StringDrivers.Boot

theorem solution : DynApproxIdx.Main.StringDrivers.Boot.BootSpec :=
  DynApproxIdx.Main.StringDrivers.Boot.boot_spec DynApproxIdx.Main.native_string_record_fill
