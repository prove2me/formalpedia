-- Prove2me | solution 1 for TCS7167BinaryISIS.candidate_fp
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:23:48.882278+00:00
-- url     : https://prove2.me/submissions/e7f9fdd5-6e37-4d15-b2b7-30143322c383

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
import Definitions.hex_49.hex_fc.Def_TCS7167_RowFormat
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

/-! ===== Solutions.ISIS_schedule ===== -/

namespace TCS7167ISISFormatter
open Atlas500.B TCS7167BinaryISIS

/-- Unary registers maintained while scanning the input. -/
structure Counters where
  wait : ℕ
  u : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  f : ℕ
  cols : ℕ
  e : ℕ
  deriving DecidableEq, Repr

def origin : Counters := ⟨143, 1, 0, 1, 0, 0, 0, 0⟩

def tick (s : Counters) : Counters :=
  if s.wait = 0 then
    ⟨16*s.b + 48*s.u + 384*s.f + 1792*s.d + 1920*s.c - 1, 2*s.u, 2*s.b + 2*s.u, 4*s.c,
      4*s.d + 4*s.c, 4*s.f + 8*s.d + 4*s.c, 2*s.cols + 16*s.u, s.e + 4⟩
  else { s with wait := s.wait - 1 }

def scanLength : ℕ → Counters
  | 0 => origin
  | N+1 => tick (scanLength N)

def invariant (N j : ℕ) : Counters :=
  ⟨budget (j+1) - (N+1), 2^j, j*2^j, (2^j)^2, j*(2^j)^2, j^2*(2^j)^2, 8*j*2^j, 4*j⟩

theorem budget_eq (j : ℕ) : budget j = 8*j*2^j + 32*j^2*(2^j)^2 := by
  simp only [budget, cols, rows, ebits]; ring

theorem gap_identity (j : ℕ) :
    budget (j+1+1) = budget (j+1) + (16*(j*2^j) + 48*2^j + 384*(j^2*(2^j)^2) +
      1792*(j*(2^j)^2) + 1920*(2^j)^2) := by
  simp only [budget_eq, pow_succ]; push_cast; ring

theorem budget_succ_pos (j : ℕ) : budget j < budget (j+1) := by
  rw [budget_eq, budget_eq]
  have : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2^j := Nat.one_le_two_pow
  have : 8*j*2^j < 8*(j+1)*2^(j+1) := by rw [pow_succ]; nlinarith
  have : 32*j^2*(2^j)^2 ≤ 32*(j+1)^2*(2^(j+1))^2 := by gcongr <;> omega
  omega

theorem budget_mono : StrictMono budget := strictMono_nat_of_lt_succ budget_succ_pos

theorem schedule_invariant (N : ℕ) :
    ∃ j, budget j ≤ N ∧ N < budget (j+1) ∧ scanLength N = invariant N j := by
  induction N with
  | zero => exact ⟨0, by decide, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨j,hl,hh,he⟩ := ih
    rw [scanLength, he]
    by_cases h : N+1 = budget (j+1)
    · refine ⟨j+1, by omega, by rw [h]; exact budget_mono (Nat.lt_succ_self _), ?_⟩
      have hg := gap_identity j
      have hwait : budget (j+1+1) - (N+1+1) = 16*(j*2^j) + 48*2^j + 384*(j^2*(2^j)^2) +
          1792*(j*(2^j)^2) + 1920*(2^j)^2 - 1 := by omega
      have h0 : budget (j+1) - (N+1) = 0 := by omega
      simp only [tick, invariant, h0, if_pos, hwait]
      congr 1 <;> simp only [pow_succ] <;> push_cast <;> ring
    · refine ⟨j, by omega, by omega, ?_⟩
      have hn : budget (j+1) - (N+1) ≠ 0 := by omega
      simp only [tick, invariant, hn, if_false]
      congr 1
      try omega

theorem level_fits (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun j => budget j ≤ N) (Nat.zero_le _) (by simp [budget, cols])

theorem schedule_at (N : ℕ) : scanLength N = invariant N (level N) := by
  obtain ⟨j,hlo,hhi,hk⟩ := schedule_invariant N
  have hjN : j ≤ N := by
    have : j ≤ budget j := by
      rw [budget_eq]
      have : j < 2^j := Nat.lt_two_pow_self
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · nlinarith
    omega
  have hkl : j ≤ level N := Nat.le_findGreatest (P := fun i => budget i ≤ N) hjN hlo
  have eq : j = level N := by
    by_contra h
    have := budget_mono.monotone (show j+1 ≤ level N by omega)
    have := level_fits N
    omega
  simpa only [← eq] using hk

theorem dimensions (N : ℕ) : (scanLength N).u = rows (level N) ∧
    (scanLength N).cols = cols (level N) ∧ (scanLength N).e = ebits (level N) := by
  rw [schedule_at]; exact ⟨rfl, rfl, rfl⟩

def storage (s : Counters) := s.wait + s.u + s.b + s.c + s.d + s.f + s.cols + s.e

theorem storage_bound (N : ℕ) : storage (scanLength N) ≤ 4000*(N+1) := by
  obtain ⟨j,hlo,hhi,hk⟩ := schedule_invariant N
  rw [hk]
  unfold storage invariant
  simp only
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have : budget (0+1) = 144 := by decide
    simp only [this, pow_zero, zero_mul, mul_zero, one_pow, mul_one]
    omega
  · have hu : 1 ≤ 2^j := Nat.one_le_two_pow
    have hjb : j ≤ 2^j := (Nat.lt_two_pow_self).le
    have hb := budget_eq j
    have hb1 : budget (j+1) ≤ 16 * budget j := by
      rw [budget_eq, budget_eq, pow_succ]
      have : j + 1 ≤ 2*j := by omega
      have e1 : 8*(j+1)*(2^j*2) ≤ 32*(j*2^j) := by nlinarith
      have e2 : 32*(j+1)^2*(2^j*2)^2 ≤ 512*(j^2*(2^j)^2) := by
        have : (j+1)^2 ≤ (2*j)^2 := Nat.pow_le_pow_left this 2
        nlinarith
      nlinarith
    have hj2 : j ≤ j^2 := by nlinarith
    generalize hv : 2^j = v at hu hjb hb
    have hv2 : v ≤ v^2 := by nlinarith
    have f3 : v^2 ≤ j^2*v^2 := by nlinarith
    have f4 : j*v^2 ≤ j^2*v^2 := Nat.mul_le_mul_right _ hj2
    have f2 : j*v ≤ j*v^2 := Nat.mul_le_mul_left _ hv2
    have f1 : v ≤ j*v := by nlinarith
    have f5 : 8*j*v ≤ 8*(j^2*v^2) := by nlinarith
    have f6 : 4*j ≤ 4*(j^2*v^2) := by nlinarith
    have f7 : 32*(j^2*v^2) ≤ budget j := by rw [hb]; ring_nf; omega
    subst hv
    omega

end TCS7167ISISFormatter


/-! ===== Solutions.AtlasFP_bit_stacks ===== -/

namespace AtlasBitStacks
open Atlas500.B

private abbrev Phase (Q : Type) (t : ℕ) := Q ⊕ (Q × (Fin (t+1) → Option Bool))

private noncomputable def code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := by
  classical
  haveI : Nonempty (Phase Q t) := ⟨Sum.inl q⟩
  let e : Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := (Fintype.equivFin (Phase Q t)).trans (finCongr (by have := Fintype.card_pos (α := Phase Q t); omega))
  exact e.trans (Equiv.swap (e (Sum.inl q)) 0)

private theorem start_code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    code (t := t) q (Sum.inl q) = 0 := by simp [code]

private def letter : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private def decode (b : Fin 3) : Option Bool :=
  if b = 0 then none else some (b = 2)

private theorem decode_letter (b : Option Bool) : decode (letter b) = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

private def dir : Edit → Move
  | .keep => .stay
  | .pop => .right
  | .push _ => .left

private def pending : Edit → Option Bool
  | .push b => some b
  | _ => none

private def resultCell (b : Option Bool) (old : Fin 3) : Fin 3 :=
  match b with
  | none => old
  | some x => letter (some x)

noncomputable def compile {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) : TM where
  states := Fintype.card (Phase Q t) - 1
  tapes := t
  symbols := 0
  table := fun state read _ =>
    match (code P.start).symm state with
    | .inl q =>
      match P.table q (fun i => decode (read i)) with
      | none => .halt
      | some (next,cmd,out) =>
        .step (code P.start (.inr (next, fun i => pending (cmd i))))
          read (fun i => dir (cmd i)) out
    | .inr (q,writes) =>
      .step (code P.start (.inl q)) (fun i => resultCell (writes i) (read i))
        (fun _ => .stay) none

private def offset (p : ℤ) : Edit → ℤ
  | .keep => p
  | .pop => p+1
  | .push _ => p-1

/-- A stack is read starting at its head and continuing to the right. Cells
strictly to its left are unrestricted, so a push can reuse any such cell. -/
private def Represents (w : Word) (p : ℤ) (cells : ℤ → Fin 3) : Prop :=
  ∀ j : ℕ, cells (p+j) = letter (w[j]?)

private theorem edit_correct (w : Word) (p : ℤ) (c : ℤ → Fin 3)
    (h : Represents w p c) (e : Edit) :
    let p' := offset p e
    Represents (e.apply w) p' (fun x =>
      if x = p' then resultCell (pending e) (c p') else c x) := by
  intro p' j
  cases e with
  | keep =>
    simp only [p', offset, Edit.apply, pending, resultCell]
    split
    · rename_i he
      simpa [he] using h j
    · exact h j
  | pop =>
    simp only [p', offset, Edit.apply, pending, resultCell, List.getElem?_tail]
    have ha : p + 1 + ↑j = p + ↑(j+1) := by omega
    rw [ha]
    split
    · rename_i he
      rw [← he]; exact h (j+1)
    · exact h _
  | push b =>
    cases j with
    | zero => simp [p', offset, Edit.apply, pending, resultCell]
    | succ j =>
      have he : p - 1 + ↑(j+1) ≠ p-1 := by omega
      simpa only [p', offset, Edit.apply, List.getElem?_cons_succ, if_neg (by omega : p + (j:ℤ) ≠ p-1),
        show p-1+↑(j+1) = p+↑j by omega] using h j

private def changeCfg {M : TM} (s : Config M) (q : Fin (M.states+1))
    (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move)
    (out : Option Bool) : Config M :=
  ⟨q, fun i => match mv i with
    | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1,
   fun i j => if j = s.head i then wr i else s.cells i j, out.toList ++ s.revOutput⟩

private theorem step_sim {M : TM} (s : Config M) (fuel : ℕ) {q wr mv out}
    (h : M.table s.q (fun i => s.cells i (s.head i)) false = .step q wr mv out) :
    sim M (fuel+1) (fun _ => false) s =
    sim M fuel (fun _ => false) (changeCfg s q wr mv out) := by
  rw [sim, h]
  rfl

private theorem simulate {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ)
    (q : Q) (bank : Bank t) (s : Config (compile P)) (hq : s.q = code P.start (.inl q))
    (hbank : ∀ i, Represents (bank i) (s.head i) (s.cells i)) :
    sim (compile P) (2*fuel) (fun _ => false) s = run P fuel q bank s.revOutput := by
  induction fuel generalizing q bank s with
  | zero => rfl
  | succ fuel ih =>
    have hread : (fun i : Fin (t+1) => decode (s.cells i (s.head i))) = fun i => (bank i)[0]? := by
      funext i
      rw [show s.cells i (s.head i) = letter ((bank i)[0]?) by change @Eq (Fin 3) _ _; simpa using hbank i 0, decode_letter]
    rw [show 2*(fuel+1) = (2*fuel+1)+1 by omega]
    cases ht : P.table q (fun i => (bank i)[0]?) with
    | none =>
      have hh : (compile P).table s.q (fun i => s.cells i (s.head i)) false = .halt := by
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      simp only [sim, hh, run, ht]
    | some inst =>
      obtain ⟨next,cmd,out⟩ := inst
      let mid := changeCfg s (code P.start (.inr (next, fun i => pending (cmd i))))
        (fun i => s.cells i (s.head i)) (fun i => dir (cmd i)) out
      have first : sim (compile P) (2*fuel+1+1) (fun _ => false) s =
          sim (compile P) (2*fuel+1) (fun _ => false) mid := by
        apply step_sim
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      let finalCfg := changeCfg mid (code P.start (.inl next))
        (fun i => resultCell (pending (cmd i)) (mid.cells i (mid.head i))) (fun _ => .stay) none
      have second : sim (compile P) (2*fuel+1) (fun _ => false) mid =
          sim (compile P) (2*fuel) (fun _ => false) finalCfg := by
        apply step_sim
        simp only [compile, mid, changeCfg, Equiv.symm_apply_apply]
      rw [first, second, run, ht]
      apply ih (s := finalCfg) (hq := rfl)
      intro i
      have hhead : mid.head i = offset (s.head i) (cmd i) := by simp only [mid, changeCfg]; cases cmd i <;> rfl
      have hc (j : ℤ) : mid.cells i j = s.cells i j := by simp [mid, changeCfg]; rintro rfl; rfl
      change Represents _ (mid.head i) (fun j => if j = mid.head i then
        resultCell (pending (cmd i)) (mid.cells i (mid.head i)) else mid.cells i j)
      simp only [hc, hhead]
      exact edit_correct _ _ _ (hbank i) _

theorem compile_det {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ) (w : Word) :
    det (compile P) w (2*fuel) = run P fuel P.start (input t w) [] := by
  apply simulate (s := initial (compile P) w)
  · exact (start_code _).symm
  · intro i j
    change (if i = 0 ∧ (0:ℤ)+↑j ≥ 0 then
        match w[((0:ℤ)+↑j).toNat]? with | none => 0 | some false => 1 | some true => 2
      else 0) = letter ((input t w i)[j]?)
    by_cases hi : i = 0
    · simp [hi, input]
      cases w[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [hi, input, letter]

theorem fp_of_program {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (B k : ℕ)
    (f : Word → Word) (h : ∀ w, run P (polyBound B k w.length) P.start (input t w) [] = some (f w)) :
    FP f := by
  refine ⟨compile P, 2*B, k, fun w => ?_⟩
  simpa only [polyBound, Nat.mul_assoc] using (compile_det P (polyBound B k w.length) w).trans (h w)

end AtlasBitStacks


/-! ===== Solutions.TCS7167_bit_evaluator ===== -/

namespace TCS7167BitEvaluator
open Atlas500.B TCS7167PackedSubsetSum

/-- Add two little-endian rows. Discard the outgoing carry at the fixed
width. The published encoding always supplies rows of equal length. -/
def addRow : Word → Word → Bool → Word
  | a :: as, b :: bs, c =>
    (a ^^ b ^^ c) :: addRow as bs ((a && b) || ((a ^^ b) && c))
  | _, _, _ => []

def number : Word → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * number bs

theorem length_add (a b : Word) (c : Bool) (h : a.length = b.length) :
    (addRow a b c).length = a.length := by
  induction a generalizing b c with
  | nil => simp [addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp only [addRow, List.length_cons]; rw [ih _ _ (by simpa using h)]

private theorem carry_identity (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * ((a && b) || ((a ^^ b) && c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The truncated carry is the only discrepancy from ordinary addition. -/
theorem add_exact (a b : Word) (c : Bool) (h : a.length = b.length) :
    ∃ overflow : Bool, number (addRow a b c) + 2^a.length * overflow.toNat =
      number a + number b + c.toNat := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [number, addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨e, he⟩ := ih ys ((x && y) || ((x ^^ y) && c)) (by simpa using h)
      refine ⟨e, ?_⟩
      simp only [number, addRow, List.length_cons, pow_succ]
      nlinarith [carry_identity x y c]

/-- Consume the selector and weights streams. The accumulator keeps the
same width and each selected row triggers one carry pass. -/
def process (m : ℕ) : Word → Word → Word → Word
  | [], _, acc => acc
  | selected :: xs, rows, acc =>
    process m xs (rows.drop m)
      (if selected then addRow (rows.take m) acc false else acc)

def payload (w : Word) : Word :=
  let k := level w.length
  let n := items k
  let m := width k
  let rows := (w.drop n).take (n*m)
  rows ++ process m (w.take n) rows (List.replicate m false)

private theorem sum_digits {m : ℕ} (x : Cube m) :
    number (List.ofFn x) = ∑ j : Fin m, (x j).toNat * 2^j.val := by
  induction m with
  | zero => simp [number]
  | succ m ih =>
    rw [List.ofFn_succ, number, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

private theorem fin_to_residue {q : ℕ} [NeZero q] (t : Fin q) :
    (ZMod.finEquiv q t) = ((t.val : ℕ) : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    apply Fin.ext
    change t.val = t.val % (q+1)
    exact (Nat.mod_eq_of_lt t.isLt).symm

private theorem residueBits_number (k : ℕ) (x : Cube (width k)) :
    residueBits k x = ((number (List.ofFn x) : ℕ) : Residue k) := by
  rw [sum_digits]
  change ZMod.finEquiv _ (finFunctionFinEquiv (fun j => finTwoEquiv.symm (x j))) = _
  rw [fin_to_residue, finFunctionFinEquiv_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases hx : x j <;> rfl

private theorem zero_number (m : ℕ) : number (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, number, ih]

private theorem add_mod {m : ℕ} {u v : Word} (hu : u.length = m) (hv : v.length = m) :
    (number (addRow u v false) : ZMod (2^m)) = (number u : ZMod (2^m)) + number v := by
  obtain ⟨carry, hc⟩ := add_exact u v false (hu.trans hv.symm)
  simp only [hu, Bool.toNat_false, Nat.add_zero] at hc
  have h := congrArg (fun a : ℕ => (a : ZMod (2^m))) hc
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h

private theorem process_spec {m n : ℕ} (xs : Cube n) (rows : Fin n → Cube m)
    (acc : Word) (ha : acc.length = m) :
    let result := process m (List.ofFn xs) (List.ofFn (fun i => List.ofFn (rows i))).flatten acc
    result.length = m ∧ (number result : ZMod (2^m)) = number acc +
      ∑ i, (if xs i then (number (List.ofFn (rows i)) : ZMod (2^m)) else 0) := by
  induction n generalizing acc with
  | zero => simpa [process] using ha
  | succ n ih =>
    simp only [List.ofFn_succ (f := xs), List.ofFn_succ (f := fun i => List.ofFn (rows i)),
      List.flatten_cons, process, Fin.sum_univ_succ]
    have takeRow (v : Word) : (List.ofFn (rows 0) ++ v).take m = List.ofFn (rows 0) :=
      List.take_left' List.length_ofFn
    have dropRow (v : Word) : (List.ofFn (rows 0) ++ v).drop m = v :=
      List.drop_left' List.length_ofFn
    simp only [takeRow, dropRow]
    split
    · rename_i h
      obtain ⟨hlen,hval⟩ := ih (fun i => xs i.succ) (fun i => rows i.succ)
        (addRow (List.ofFn (rows 0)) acc false) (by rw [length_add]; all_goals simp [ha])
      refine ⟨hlen, ?_⟩
      rw [hval, add_mod List.length_ofFn ha]
      ac_rfl
    · rename_i h
      simpa [h] using ih (fun i => xs i.succ) (fun i => rows i.succ) acc ha

private theorem encode_sum (k : ℕ) (r : Residue k) (bs : Word)
    (hl : bs.length = width k) (hv : (number bs : Residue k) = r) :
    List.ofFn ((residueBits k).symm r) = bs := by
  obtain ⟨x,hx⟩ : ∃ x : Cube (width k), List.ofFn x = bs :=
    ⟨fun i => bs.get (Fin.cast hl.symm i), by
      apply List.ext_getElem (by simpa using hl.symm)
      intro i h _
      simp⟩
  rw [← hx] at hv ⊢
  rw [← residueBits_number] at hv
  rw [← hv, Equiv.symm_apply_apply]

private theorem public_output (k : ℕ) (a : Weights k) (r : Residue k) :
    List.ofFn ((publicBits k).symm (a,r)) =
    List.ofFn ((weightBits k).symm a) ++ List.ofFn ((residueBits k).symm r) := by
  let u := (publicBits k).symm (a,r)
  have h := (publicBits k).apply_symm_apply (a,r)
  have ha := congrArg (fun v => (weightBits k).symm v.1) h
  have hr := congrArg (fun v => (residueBits k).symm v.2) h
  change (weightBits k).symm (weightBits k _) = _ at ha
  change (residueBits k).symm (residueBits k _) = _ at hr
  rw [Equiv.symm_apply_apply] at ha hr
  rw [← ha, ← hr, List.ofFn_add]
  rfl

private theorem row_values (k : ℕ) (raw : Cube (items k * width k)) :
    let rows := fun (i : Fin (items k)) (j : Fin (width k)) =>
      raw (finProdFinEquiv (i,j))
    List.ofFn raw = (List.ofFn fun i => List.ofFn (rows i)).flatten ∧
      ∀ i, weightBits k raw i = (number (List.ofFn (rows i)) : Residue k) := by
  intro rows
  constructor
  · rw [List.ofFn_mul]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    apply congrArg raw
    apply Fin.ext
    change i.val * width k + j.val = j.val + width k * i.val
    ring
  · intro i
    exact residueBits_number k (rows i)

private theorem fields (w : Word) :
    let k := level w.length
    let ax := (layout w.length w.get).1
    w.take (items k) = List.ofFn ax.2 ∧
    (w.drop (items k)).take (items k * width k) = List.ofFn ((weightBits k).symm ax.1) := by
  intro k ax
  have fit : budget k ≤ w.length :=
    Nat.findGreatest_spec (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget, items,width])
  change items k + items k * width k ≤ w.length at fit
  constructor
  · apply List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl
  · apply List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    change _ = ((weightBits k).symm (weightBits k _) _) 
    rw [Equiv.symm_apply_apply]
    rfl

/-- The exact published word function, including all padding and zero-width
cases, is computed by the selector-controlled bit-serial evaluator. -/
theorem candidate_eq (w : Word) :
    candidate w = List.replicate w.length true ++ false :: payload w := by
  let k := level w.length
  let ax := (layout w.length w.get).1
  let raw := (weightBits k).symm ax.1
  let rows := fun (i : Fin (items k)) (j : Fin (width k)) => raw (finProdFinEquiv (i,j))
  obtain ⟨hsel, hraw⟩ := fields w
  change w.take (items k) = List.ofFn ax.2 at hsel
  change (w.drop (items k)).take (items k * width k) = List.ofFn raw at hraw
  let result := process (width k) (List.ofFn ax.2) (List.ofFn raw) (List.replicate (width k) false)
  obtain ⟨flatten, vals⟩ := row_values k raw
  have spec := process_spec ax.2 rows (List.replicate (width k) false) (by simp)
  change _ = (List.ofFn fun i => List.ofFn (rows i)).flatten at flatten
  rw [← flatten] at spec
  obtain ⟨hlen, hval⟩ := spec
  have vs (i : Fin (items k)) : ax.1 i = (number (List.ofFn (rows i)) : Residue k) := by
    simpa only [raw, Equiv.apply_symm_apply] using vals i
  have hv : (number result : Residue k) = value ax.1 ax.2 := by
    simpa only [value, vs, zero_number, Nat.cast_zero, zero_add] using hval
  change List.replicate w.length true ++ false :: List.ofFn ((publicBits k).symm (ax.1, value ax.1 ax.2)) = _
  rw [public_output, encode_sum k _ result hlen hv]
  unfold payload
  change _ = List.replicate w.length true ++ false ::
    ((w.drop (items k)).take (items k * width k) ++ process (width k) (w.take (items k))
      ((w.drop (items k)).take (items k * width k)) (List.replicate (width k) false))
  rw [hsel, hraw]

end TCS7167BitEvaluator


/-! ===== Solutions.TCS7167_row_machine ===== -/

namespace TCS7167RowMachine
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator

/-- Header is one true bit per accumulator cell, then false. Each row
starts with its selector, followed by (true, digit) pairs and a false stop. -/
inductive PC where
  | header | start | flag (selected carry : Bool) | digit (selected carry : Bool)
  | rewind | flush
  deriving DecidableEq, Fintype

private def ops (input acc tmp : Edit) (i : Fin 3) : Edit :=
  if i = 0 then input else if i = 1 then acc else tmp

private def bank (input acc tmp : Word) (i : Fin 3) : Word :=
  if i = 0 then input else if i = 1 then acc else tmp

def program : Program PC 2 where
  start := .header
  table q top :=
    match q with
    | .header => match top 0 with
      | none => none
      | some true => some (.header, ops .pop (.push false) .keep, none)
      | some false => some (.start, ops .pop .keep .keep, none)
    | .start => match top 0 with
      | none => some (.flush, ops .keep .keep .keep, none)
      | some s => some (.flag s false, ops .pop .keep .keep, none)
    | .flag s c => match top 0 with
      | none => none
      | some false => some (.rewind, ops .pop .keep .keep, none)
      | some true => some (.digit s c, ops .pop .keep .keep, none)
    | .digit s c => match top 0 with
      | none => none
      | some b =>
        let a := (top 1).getD false
        let v := if s then b ^^ a ^^ c else a
        let nextCarry := s && ((b && a) || ((b ^^ a) && c))
        some (.flag s nextCarry, ops .pop .pop (.push v), some b)
    | .rewind => match top 2 with
      | none => some (.start, ops .keep .keep .keep, none)
      | some b => some (.rewind, ops .keep (.push b) .pop, none)
    | .flush => match top 1 with
      | none => none
      | some b => some (.flush, ops .keep .pop .keep, some b)

/-- A polynomial clock on all words, including malformed packets. -/
private def rank : PC → ℕ
  | .rewind => 2
  | .start => 1
  | _ => 0

private def measure (q : PC) (st : Bank 2) :=
  6*(st 0).length + (st 1).length + 2*(st 2).length + rank q

private theorem decrease {q q' : PC} {st : Bank 2} {edits out}
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    measure q' (fun i => (edits i).apply (st i)) < measure q st := by
  cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> cases q <;>
    simp [program, h0, h1, h2] at h <;>
    (repeat' split at h)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals simp [ops, measure, Edit.apply, rank, h0, h1, h2] <;> omega

private theorem run_mono {Q : Type} {t : ℕ} (P : Program Q t) (f g : ℕ)
    (hfg : f ≤ g) (q : Q) (st : Bank t) (rev ans : Word)
    (h : run P f q st rev = some ans) : run P g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem halts (fuel : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (enough : measure q st < fuel) : ∃ ans, run program fuel q st rev = some ans := by
  induction fuel generalizing q st rev with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases he : program.table q (fun i => (st i)[0]?) with
    | none => exact ⟨_,rfl⟩
    | some inst =>
      obtain ⟨next,edits,out⟩ := inst
      exact ih _ _ _ (by have := decrease he; omega)

private def eval (q : PC) (st : Bank 2) (rev : Word) : Word :=
  (run program (measure q st+1) q st rev).getD []

private theorem eval_at (f : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (hf : measure q st < f) : run program f q st rev = some (eval q st rev) := by
  obtain ⟨ans,ha⟩ := halts (measure q st+1) q st rev (by omega)
  simpa [eval,ha] using run_mono program _ f (by omega) _ _ _ _ ha

private theorem eval_step {q q' : PC} {st : Bank 2} {edits out} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    eval q st rev = eval q' (fun i => (edits i).apply (st i)) (out.toList ++ rev) := by
  conv_lhs => unfold eval
  simp only [run, h]
  rw [eval_at _ _ _ _ (decrease h)]
  rfl

private theorem eval_halt {q : PC} {st : Bank 2} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = none) : eval q st rev = rev.reverse := by
  simp [eval, run, h]

def transduce (w : Word) := eval .header (input 2 w) []

theorem transduce_clock (w : Word) : run program (polyBound 6 1 w.length) program.start (input 2 w) [] = some (transduce w) := by
  exact eval_at _ _ _ _ (by simp [measure, rank, program, input, polyBound])

theorem transduce_fp : FP transduce := fp_of_program program 6 1 transduce transduce_clock

private theorem bank_step (q q' : PC) (x a b rev : Word) (u v z : Edit) (o : Option Bool)
    (h : program.table q (fun i => (bank x a b i)[0]?) = some (q',ops u v z,o)) :
    eval q (bank x a b) rev = eval q' (bank (u.apply x) (v.apply a) (z.apply b)) (o.toList ++ rev) := by
  rw [eval_step rev h]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem header_ok (m : ℕ) (tail acc rev : Word) :
    eval .header (bank (List.replicate m true ++ false :: tail) acc []) rev =
    eval .start (bank tail (List.replicate m false ++ acc) []) rev := by
  induction m generalizing acc with
  | zero =>
    exact bank_step .header .start _ _ _ _ .pop .keep .keep none rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine (bank_step .header .header _ _ _ _ .pop (.push false) .keep none rfl).trans ?_
    simpa [Edit.apply, List.replicate_succ' (n := m), List.append_assoc] using ih (false::acc)

private theorem rewind_ok (x acc tmp rev : Word) :
    eval .rewind (bank x acc tmp) rev = eval .start (bank x (tmp.reverse ++ acc) []) rev := by
  induction tmp generalizing acc with
  | nil => exact bank_step .rewind .start _ _ _ _ .keep .keep .keep none rfl
  | cons b tmp ih =>
    refine (bank_step .rewind .rewind _ _ _ _ .keep (.push b) .pop none rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::acc)

private theorem flush_ok (acc rev : Word) :
    eval .flush (bank [] acc []) rev = rev.reverse ++ acc := by
  induction acc generalizing rev with
  | nil => simpa using eval_halt (q := .flush) (st := bank [] [] []) rev rfl
  | cons b tail ih =>
    refine (bank_step .flush .flush _ _ _ _ .keep .pop .keep (some b) rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::rev)

private theorem digits_ok (s c : Bool) (row acc rest tmp rev : Word) (hl : row.length = acc.length) :
    eval (.flag s c) (bank (digits row ++ rest) acc tmp) rev =
    eval .start (bank rest (tmp.reverse ++ (if s then addRow row acc c else acc)) [])
      (row.reverse ++ rev) := by
  induction row generalizing c acc tmp rev with
  | nil =>
    cases acc with
    | nil =>
      refine (bank_step (.flag s c) .rewind _ _ _ _ .pop .keep .keep none rfl).trans ?_
      simpa [Edit.apply, digits, addRow] using rewind_ok rest [] tmp rev
    | cons => simp at hl
  | cons b row ih =>
    cases acc with
    | nil => simp at hl
    | cons a acc =>
      let new := if s then b ^^ a ^^ c else a
      let carry := s && ((b && a) || ((b ^^ a) && c))
      refine (bank_step (.flag s c) (.digit s c) _ _ _ _ .pop .keep .keep none rfl).trans ?_
      refine (bank_step (.digit s c) (.flag s carry) _ _ _ _ .pop .pop (.push new) (some b) rfl).trans ?_
      have step := ih carry acc (new::tmp) (b::rev) (by simpa using hl)
      cases s <;> simpa [Edit.apply, digits, new, carry, addRow, List.reverse_cons, List.append_assoc] using step

def foldRows : List (Bool × Word) → Word → Word
  | [], acc => acc
  | (s,row)::xs, acc => foldRows xs (if s then addRow row acc false else acc)

private theorem rows_ok (m : ℕ) (rows : List (Bool × Word)) (acc rev : Word)
    (ha : acc.length = m) (hrows : ∀ p ∈ rows, p.2.length = m) :
    eval .start (bank (packets rows) acc []) rev =
    rev.reverse ++ (rows.map Prod.snd).flatten ++ foldRows rows acc := by
  induction rows generalizing acc rev with
  | nil =>
    refine (bank_step .start .flush _ _ _ _ .keep .keep .keep none rfl).trans ?_
    simpa [Edit.apply, packets, foldRows] using flush_ok acc rev
  | cons pair rows ih =>
    obtain ⟨s,row⟩ := pair
    have hr : row.length = m := hrows _ List.mem_cons_self
    have hl : (if s then addRow row acc false else acc).length = m := by
      split
      · exact (by rw [TCS7167BitEvaluator.length_add row acc false (hr.trans ha.symm), hr])
      · exact ha
    refine (bank_step .start (.flag s false) _ _ _ _ .pop .keep .keep none rfl).trans ?_
    rw [show Edit.pop.apply (packets ((s,row)::rows)) = digits row ++ packets rows by rfl]
    simp only [Edit.apply, Option.toList_none, List.nil_append]
    rw [digits_ok _ _ _ _ _ _ _ (hr.trans ha.symm)]
    simpa [foldRows, List.reverse_append, List.append_assoc] using
      ih _ (row.reverse ++ rev) hl (fun p hp => hrows p (List.mem_cons_of_mem _ hp))

theorem transduce_encode (m : ℕ) (rows : List (Bool × Word))
    (hw : ∀ p ∈ rows, p.2.length = m) :
    transduce (encode m rows) = (rows.map Prod.snd).flatten ++ foldRows rows (List.replicate m false) := by
  have hb (w : Word) : input 2 w = bank w [] [] := by funext i; fin_cases i <;> rfl
  unfold transduce encode
  rw [hb, header_ok]
  simpa using rows_ok m rows (List.replicate m false) [] (by simp) hw

end TCS7167RowMachine


/-! ===== Solutions.ISIS_format_spec ===== -/

/-! Interface for `TCS7167BinaryISIS.candidate_fp`.
The formatter produces one subset-sum instance per matrix row. The
multi-instance transducer evaluates them in order. -/

namespace TCS7167ISISFormat
open Atlas500.B TCS7167BinaryISIS TCS7167RowMachine

/-- Packets with an explicit continuation marker: `true, selector, digits row`,
then a final `false` that closes the instance. -/
def packetsM : List (Bool × Word) → Word
  | [] => [false]
  | (s,r)::xs => true :: s :: (digits r ++ packetsM xs)

/-- One instance: accumulator width in unary, delimiter, then the packets. -/
def instanceWord (e : ℕ) (rs : List (Bool × Word)) : Word :=
  List.replicate e true ++ false :: packetsM rs

/-- The `m` consecutive `e`-bit entries at the start of `data`. -/
def entries (e m : ℕ) (data : Word) : List Word :=
  (List.range m).map fun l => (data.drop (l*e)).take e

/-- Row `i`: selectors are the plant bits, rows are the entries `A i l`. -/
def rowPairs (w : Word) (i : ℕ) : List (Bool × Word) :=
  let j := level w.length
  (w.take (cols j)).zip (entries (ebits j) (cols j) (w.drop (cols j + i * (cols j * ebits j))))

def formatISIS (w : Word) : Word :=
  ((List.range (rows (level w.length))).map fun i =>
    instanceWord (ebits (level w.length)) (rowPairs w i)).flatten

/-- Expected output of one instance: copied entries, then the little-endian
truncated sum of the selected entries. -/
def rowOut (e : ℕ) (rs : List (Bool × Word)) : Word :=
  (rs.map Prod.snd).flatten ++ foldRows rs (List.replicate e false)

def payloadISIS (w : Word) : Word :=
  ((List.range (rows (level w.length))).map fun i =>
    rowOut (ebits (level w.length)) (rowPairs w i)).flatten

end TCS7167ISISFormat


/-! ===== Solutions.ISIS_formatter_program ===== -/

namespace TCS7167ISISFormatter
open Atlas500.B AtlasBitStacks

inductive Slot where
  | pw | jpw | sq | jsq | jjsq | cols | bits
  deriving DecidableEq, Repr

instance : Fintype Slot where
  elems := {.pw, .jpw, .sq, .jsq, .jjsq, .cols, .bits}
  complete f := by cases f <;> decide

inductive Reg where
  | raw | saved | bw | xs | xs2 | wait
  | counter (side : Bool) (field : Slot)
  deriving Fintype, DecidableEq, Repr

inductive Control where
  | init (index : Fin 144)
  | scan (s : Bool)
  | drain (s : Bool) (field : Slot) (phase : Fin 1920)
  | bonus (s : Bool) (index : Fin 5)
  | restore (s : Bool)
  | takeX (sR sM sE : Bool)
  | restoreX (sR sM sE : Bool)
  | row (sR sM sE : Bool)
  | header (sR sM sE : Bool)
  | col (sR sM sE : Bool)
  | sel (sR sM sE : Bool)
  | bit (sR sM sE : Bool)
  | lit (sR sM sE : Bool)
  | back (sR sM sE : Bool)
  deriving Fintype, DecidableEq, Repr

def initialCount : Reg → ℕ
  | .wait => 143
  | .counter false .pw => 1
  | .counter false .sq => 1
  | _ => 0

def successor : Slot → Option Slot
  | .pw => some .jpw
  | .jpw => some .sq
  | .sq => some .jsq
  | .jsq => some .jjsq
  | .jjsq => some .cols
  | .cols => some .bits
  | .bits => none

/-- Units of the destination field produced by one unit of the source field. -/
def mult : Slot → Slot → ℕ
  | .pw, .pw => 2 | .pw, .jpw => 2 | .pw, .cols => 16
  | .jpw, .jpw => 2
  | .sq, .sq => 4 | .sq, .jsq => 4 | .sq, .jjsq => 4
  | .jsq, .jsq => 4 | .jsq, .jjsq => 8
  | .jjsq, .jjsq => 4
  | .cols, .cols => 2
  | .bits, .bits => 1
  | _, _ => 0

/-- Units of the next countdown produced by one unit of the source field. -/
def waitMult : Slot → ℕ
  | .pw => 48 | .jpw => 16 | .sq => 1920 | .jsq => 1792 | .jjsq => 384 | _ => 0

/-- Pushes made in phase `p` of draining one unit of `src` from bank `s`. -/
def drainPush (s : Bool) (src : Slot) (p : ℕ) : Reg → Edit
  | .wait => if p < waitMult src then .push true else .keep
  | .counter bank dst =>
    if bank = s then (if p = 0 ∧ dst = src then .pop else .keep)
    else if p < mult src dst then .push true else .keep
  | _ => .keep

def moveBit (src dst : Reg) (b : Bool) (i : Reg) : Edit :=
  if i = src then .pop else if i = dst then .push b else .keep

def moveUnit (s : Bool) (fld : Slot) : Reg → Edit :=
  moveBit (.counter s fld) (.counter (!s) fld) true

abbrev Step := Control × (Reg → Edit) × Option Bool

def table (pc : Control) (top : Reg → Option Bool) : Option Step :=
  let stay := fun _ : Reg => Edit.keep
  let has := fun (s : Bool) (fld : Slot) => (top (.counter s fld)).isSome
  match pc with
  | .init j =>
    if j.val = 143 then some (.scan false, stay, none)
    else some (.init (j+1), fun i => if j.val < initialCount i then .push true else .keep, none)
  | .scan s =>
    match top .raw with
    | none => some (.restore s, stay, none)
    | some b =>
      some (if (top .wait).isNone then .drain s .pw 0 else .scan s,
        fun i => if i = .wait then .pop else moveBit .raw .saved b i, none)
  | .drain s fld p =>
    if p.val = 0 ∧ ¬ has s fld then
      some (match successor fld with | some g => .drain s g 0 | none => .bonus s 0, stay, none)
    else some (.drain s fld (if p.val = 1919 then 0 else p+1), drainPush s fld p.val, none)
  | .bonus s j =>
    if j.val = 4 then some (.scan (!s), fun i => if i = .wait then .pop else .keep, none)
    else some (.bonus s (j+1), fun i => if i = .counter (!s) .bits then .push true else .keep, none)
  | .restore s =>
    match top .saved with
    | some b => some (.restore s, moveBit .saved .raw b, none)
    | none => some (.takeX s s s, stay, none)
  | .takeX sR sM sE =>
    if has sM .cols then
      some (.takeX sR sM sE, fun i => if i = .raw then .pop else if i = .bw then
        .push ((top .raw).getD false) else moveUnit sM .cols i, none)
    else some (.restoreX sR (!sM) sE, stay, none)
  | .restoreX sR sM sE =>
    match top .bw with
    | some b => some (.restoreX sR sM sE, moveBit .bw .xs b, none)
    | none => some (.row sR sM sE, stay, none)
  | .row sR sM sE =>
    if has sR .pw then some (.header sR sM sE, moveUnit sR .pw, none) else none
  | .header sR sM sE =>
    if has sE .bits then some (.header sR sM sE, moveUnit sE .bits, some true)
    else some (.col sR sM (!sE), stay, some false)
  | .col sR sM sE =>
    if has sM .cols then some (.sel sR sM sE, moveUnit sM .cols, some true)
    else some (.back sR (!sM) sE, stay, some false)
  | .sel sR sM sE =>
    match top .xs with
    | some b => some (.bit sR sM sE, moveBit .xs .xs2 b, some b)
    | none => none
  | .bit sR sM sE =>
    if has sE .bits then some (.lit sR sM sE, moveUnit sE .bits, some true)
    else some (.col sR sM (!sE), stay, some false)
  | .lit sR sM sE =>
    some (.bit sR sM sE, fun i => if i = .raw then .pop else .keep, some ((top .raw).getD false))
  | .back sR sM sE =>
    match top .xs2 with
    | some b => some (.back sR sM sE, moveBit .xs2 .xs b, none)
    | none => some (.row sR sM sE, stay, none)

def namedRun : ℕ → Control → (Reg → Word) → Word → Option Word
  | 0, _, _, _ => none
  | fuel+1, pc, bank, rev =>
    match table pc (fun r => (bank r)[0]?) with
    | none => some rev.reverse
    | some (pc',edits,out) =>
      namedRun fuel pc' (fun r => (edits r).apply (bank r)) (out.toList ++ rev)

noncomputable def numbering {α : Type} [Fintype α] (start : α) :
    α ≃ Fin (Fintype.card α-1+1) := by
  classical
  haveI : Nonempty α := ⟨start⟩
  let e : α ≃ Fin (Fintype.card α-1+1) := (Fintype.equivFin α).trans
    (finCongr (by have := Fintype.card_pos (α := α); omega))
  exact e.trans (Equiv.swap (e start) 0)

noncomputable def program :
    Program (Fin (Fintype.card Control-1+1)) (Fintype.card Reg-1) where
  start := numbering (Control.init 0) (.init 0)
  table q read :=
    let regs := numbering Reg.raw
    (table ((numbering (Control.init 0)).symm q) (fun r => read (regs r))).map
      (fun (q',e,out) => (numbering (Control.init 0) q', fun i => e (regs.symm i), out))

theorem numbered_run (t : ℕ) (pc : Control) (bank : Reg → Word) (rev : Word) :
    run program t (numbering (Control.init 0) pc) (fun i => bank ((numbering Reg.raw).symm i)) rev =
      namedRun t pc bank rev := by
  induction t generalizing pc bank rev with
  | zero => rfl
  | succ t ih =>
    simp only [run, namedRun, program, Equiv.symm_apply_apply]
    cases he : table pc (fun r => (bank r)[0]?) with
    | none => rfl
    | some inst =>
      obtain ⟨next,e,o⟩ := inst
      exact ih next (fun r => (e r).apply (bank r)) _

theorem formatter_of_clock (B k : ℕ) (g : Word → Word)
    (h : ∀ w, namedRun (polyBound B k w.length) (.init 0)
      (fun r => if r = .raw then w else []) [] = some (g w)) :
    StackFP g := by
  refine ⟨_,_,B,k,program,fun w => ?_⟩
  have h0 : numbering Reg.raw .raw = 0 := by simp [numbering]
  have hb : input (Fintype.card Reg-1) w = fun i =>
      if (numbering Reg.raw).symm i = Reg.raw then w else [] := by
    funext i
    have hiff : (numbering Reg.raw).symm i = Reg.raw ↔ i = 0 := by
      rw [Equiv.symm_apply_eq,h0]
    simp [input,hiff]
  rw [hb]
  exact (numbered_run _ (.init 0) (fun r => if r = .raw then w else []) []).trans (h w)

end TCS7167ISISFormatter


/-! ===== Solutions.ISIS_formatter_run ===== -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace TCS7167ISISFormatter
open Atlas500.B AtlasBitStacks TCS7167BinaryISIS

abbrev Cfg := Control × (Reg → Word) × Word

def Leads (c c' : Cfg) (t : ℕ) : Prop :=
  ∀ fuel, namedRun (t+fuel) c.1 c.2.1 c.2.2 = namedRun fuel c'.1 c'.2.1 c'.2.2

theorem Leads.refl (c : Cfg) : Leads c c 0 := fun _ => by simp

theorem Leads.trans {a b c : Cfg} {t t' : ℕ} (h : Leads a b t) (h' : Leads b c t') :
    Leads a c (t+t') := fun f => by rw [Nat.add_assoc, h, h']

theorem Leads.congr_right {a b b' : Cfg} {t : ℕ} (h : Leads a b t) (e : b = b') : Leads a b' t :=
  e ▸ h

theorem Leads.step {pc pc' : Control} {B B' : Reg → Word} {rev rev' : Word}
    {e : Reg → Edit} {o : Option Bool}
    (h : table pc (fun r => (B r)[0]?) = some (pc',e,o))
    (hB : (fun r => (e r).apply (B r)) = B') (hr : o.toList ++ rev = rev') :
    Leads (pc,B,rev) (pc',B',rev') 1 := by
  intro f
  rw [Nat.add_comm]
  simp only [namedRun, h, hB, hr]

theorem run_halt {pc : Control} {B : Reg → Word} {rev : Word}
    (h : table pc (fun r => (B r)[0]?) = none) (f : ℕ) :
    namedRun (f+1) pc B rev = some rev.reverse := by
  simp only [namedRun, h]

theorem run_mono {f : ℕ} {pc : Control} {B : Reg → Word} {rev o : Word}
    (h : namedRun f pc B rev = some o) (g : ℕ) : namedRun (f+g) pc B rev = some o := by
  induction f generalizing pc B rev with
  | zero => simp [namedRun] at h
  | succ f ih =>
    rw [Nat.add_right_comm]
    simp only [namedRun] at h ⊢
    cases he : table pc (fun r => (B r)[0]?) with
    | none => rw [he] at h; exact h
    | some x => obtain ⟨a,b,c⟩ := x; rw [he] at h; exact ih h

def mk (raw saved bw xs xs2 : Word) (wt : ℕ) (cnt : Bool → Slot → ℕ) : Reg → Word
  | .raw => raw
  | .saved => saved
  | .bw => bw
  | .xs => xs
  | .xs2 => xs2
  | .wait => List.replicate wt true
  | .counter b f => List.replicate (cnt b f) true

theorem mk_congr {R S Bw X X2 : Word} {W W' : ℕ} {c c' : Bool → Slot → ℕ}
    (hW : W = W') (hc : ∀ b g, c b g = c' b g) : mk R S Bw X X2 W c = mk R S Bw X X2 W' c' := by
  subst hW; have : c = c' := funext fun b => funext fun g => hc b g
  subst this; rfl

theorem rep_cons {X Y : ℕ} (h : Y = X + 1) :
    true :: List.replicate X true = List.replicate Y true := by subst h; rfl

/-! ### Scan phase -/

def get : Slot → Counters → ℕ
  | .pw, c => c.u
  | .jpw, c => c.b
  | .sq, c => c.c
  | .jsq, c => c.d
  | .jjsq, c => c.f
  | .cols, c => c.cols
  | .bits, c => c.e

def cntOf (s : Bool) (c : Counters) : Bool → Slot → ℕ := fun b f => if b = s then get f c else 0

def side : ℕ → Bool
  | 0 => false
  | i+1 => if (scanLength i).wait = 0 then !side i else side i

def scanCfg (w : Word) (i : ℕ) : Cfg :=
  (.scan (side i), mk (w.drop i) (w.take i).reverse [] [] [] (scanLength i).wait
    (cntOf (side i) (scanLength i)), [])

def initBank (w : Word) (j : ℕ) : Reg → Word :=
  fun r => if r = .raw then w else List.replicate (min j (initialCount r)) true

theorem init_loop (w : Word) : ∀ j (hj : j ≤ 143),
    Leads (.init 0, initBank w 0, []) (.init ⟨j, by omega⟩, initBank w j, []) j := by
  intro j
  induction j with
  | zero => intro _; exact Leads.refl _
  | succ j ih =>
    intro hj
    refine (ih (by omega)).trans (Leads.step (pc' := .init ⟨j+1, by omega⟩) (o := none)
      (e := fun i => if j < initialCount i then .push true else .keep) ?_ ?_ rfl)
    · have h1 : ((⟨j, by omega⟩ : Fin 144) + 1) = ⟨j+1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add]; omega)
      have h2 : j ≠ 143 := by omega
      simp [table, h1, h2]
    · funext r
      by_cases hr : r = .raw
      · subst hr; simp [initBank, initialCount, Edit.apply]
      · simp only [initBank, hr, if_false]
        split_ifs with hc
        · rw [show min (j+1) (initialCount r) = min j (initialCount r) + 1 by omega,
            List.replicate_succ]; rfl
        · rw [show min (j+1) (initialCount r) = min j (initialCount r) by omega]; rfl

theorem init_phase (w : Word) : Leads (.init 0, fun r => if r = .raw then w else [], [])
    (scanCfg w 0) 144 := by
  have h0 : (fun r : Reg => if r = .raw then w else []) = initBank w 0 := by
    funext r; simp [initBank]
  rw [h0]
  show Leads _ (Control.scan false, _, []) (143+1)
  refine (init_loop w 143 le_rfl).trans (Leads.step (pc' := .scan false) (o := none)
    (e := fun _ => .keep) ?_ ?_ rfl)
  · simp [table]
  · funext r
    cases r with
    | counter b f => cases b <;> cases f <;> simp [initBank, initialCount, Edit.apply, mk, cntOf, get, side, scanLength, origin]
    | _ => simp [initBank, initialCount, Edit.apply, mk, cntOf, get, side, scanLength, origin]

def nextPc (s : Bool) (f : Slot) : Control :=
  match successor f with
  | some g => .drain s g 0
  | none => .bonus s 0

theorem mult_le (f g : Slot) : mult f g ≤ 1920 := by cases f <;> cases g <;> decide
theorem waitMult_le (f : Slot) : waitMult f ≤ 1920 := by cases f <;> decide

/-- State after `p` phases of draining one unit. -/
def unitCnt (s : Bool) (fld : Slot) (p : ℕ) (cnt : Bool → Slot → ℕ) : Bool → Slot → ℕ :=
  fun b g => if b = s then (if g = fld then cnt b g - 1 else cnt b g)
    else cnt b g + min p (mult fld g)

theorem unit_loop (s : Bool) (fld : Slot) (R S Bw X X2 rev : Word) (W : ℕ)
    (cnt : Bool → Slot → ℕ) (hpos : 0 < cnt s fld) :
    ∀ p (hp1 : 1 ≤ p) (hp : p ≤ 1919),
      Leads (.drain s fld 0, mk R S Bw X X2 W cnt, rev)
        (.drain s fld ⟨p, by omega⟩, mk R S Bw X X2 (W + min p (waitMult fld))
          (unitCnt s fld p cnt), rev) p := by
  intro p hp1
  induction p with
  | zero => omega
  | succ p ih =>
    intro hp
    rcases Nat.eq_zero_or_pos p with h0 | hppos
    · subst h0
      refine Leads.step (o := none) (e := drainPush s fld 0) ?_ ?_ rfl
      · have : (top : Bool) → True := fun _ => trivial
        simp only [table]
        have hs : ((mk R S Bw X X2 W cnt (.counter s fld))[0]?).isSome := by
          simp [mk]; omega
        simp [hs]
      · funext r
        cases r with
        | counter b g =>
          simp only [mk, drainPush, unitCnt]
          by_cases hb : b = s
          · subst hb; by_cases hg : g = fld
            · subst hg; simp [Edit.apply]
            · simp [Edit.apply, hg]
          · by_cases hm : 0 < mult fld g
            · simp [Edit.apply, hb, hm]; exact rep_cons (by omega)
            · simp [Edit.apply, hb, hm]; omega
        | wait =>
          simp only [mk, drainPush]
          by_cases hm : 0 < waitMult fld
          · simp [hm, Edit.apply]; exact rep_cons (by omega)
          · simp [hm, Edit.apply]; omega
        | _ => simp [mk, drainPush, Edit.apply]
    · have h1 : ((⟨p, by omega⟩ : Fin 1920) + 1) = ⟨p+1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add]; omega)
      have h2 : p ≠ 1919 := by omega
      refine (ih hppos (by omega)).trans (Leads.step (o := none) (e := drainPush s fld p) ?_ ?_ rfl)
      · simp [table, h1, h2, show p ≠ 0 by omega]
      · funext r
        cases r with
        | counter b g =>
          simp only [mk, drainPush, unitCnt]
          by_cases hb : b = s
          · subst hb; simp [Edit.apply, show p ≠ 0 by omega]
          · by_cases hm : p < mult fld g
            · simp [Edit.apply, hb, hm]; exact rep_cons (by omega)
            · simp [Edit.apply, hb, hm]; omega
        | wait =>
          simp only [mk, drainPush]
          by_cases hm : p < waitMult fld
          · simp [hm, Edit.apply]; exact rep_cons (by omega)
          · simp [hm, Edit.apply]; omega
        | _ => simp [mk, drainPush, Edit.apply]

/-- One full unit: 1920 steps from phase 0 back to phase 0. -/
theorem unit_drain (s : Bool) (fld : Slot) (R S Bw X X2 rev : Word) (W : ℕ)
    (cnt : Bool → Slot → ℕ) (hpos : 0 < cnt s fld) :
    Leads (.drain s fld 0, mk R S Bw X X2 W cnt, rev)
      (.drain s fld 0, mk R S Bw X X2 (W + waitMult fld)
        (fun b g => if b = s then (if g = fld then cnt b g - 1 else cnt b g)
          else cnt b g + mult fld g), rev) 1920 := by
  refine (unit_loop s fld R S Bw X X2 rev W cnt hpos 1919 (by omega) le_rfl).trans
    (Leads.step (o := none) (e := drainPush s fld 1919) ?_ ?_ rfl)
  · simp [table]
  · funext r
    cases r with
    | counter b g =>
      simp only [mk, drainPush, unitCnt]
      by_cases hb : b = s
      · subst hb; simp [Edit.apply]
      · have := mult_le fld g
        by_cases hm : 1919 < mult fld g
        · simp [Edit.apply, hb, hm]; exact rep_cons (by omega)
        · simp [Edit.apply, hb, hm]; omega
    | wait =>
      simp only [mk, drainPush]
      have := waitMult_le fld
      by_cases hm : 1919 < waitMult fld
      · simp [hm, Edit.apply]; exact rep_cons (by omega)
      · simp [hm, Edit.apply]; omega
    | _ => simp [mk, drainPush, Edit.apply]

def drainRes (s : Bool) (fld : Slot) (a : ℕ) (cnt : Bool → Slot → ℕ) : Bool → Slot → ℕ :=
  fun b g => if b = s then (if g = fld then 0 else cnt b g) else cnt b g + mult fld g * a

theorem drain_field (s : Bool) (fld : Slot) (R S Bw X X2 rev : Word) : ∀ a W cnt, cnt s fld = a →
    Leads (.drain s fld 0, mk R S Bw X X2 W cnt, rev)
      (nextPc s fld, mk R S Bw X X2 (W + waitMult fld * a) (drainRes s fld a cnt), rev)
      (1920*a+1) := by
  intro a
  induction a with
  | zero =>
    intro W cnt ha
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · cases fld <;> simp [table, mk, ha, successor, nextPc]
    · show mk _ _ _ _ _ _ _ = _
      apply mk_congr (by simp)
      intro b g; simp only [drainRes]
      split_ifs <;> simp_all
  | succ a ih =>
    intro W cnt ha
    have h1 := ih (W + waitMult fld) (fun b g => if b = s then (if g = fld then cnt b g - 1 else cnt b g)
          else cnt b g + mult fld g) (by simp [ha])
    rw [show 1920*(a+1)+1 = 1920 + (1920*a+1) by ring]
    refine (unit_drain s fld R S Bw X X2 rev W cnt (by omega)).trans (h1.congr_right ?_)
    congr 2
    apply mk_congr (by ring)
    intro b g; simp only [drainRes]
    split_ifs <;> simp_all <;> ring

theorem bonus_loop (s : Bool) (R S Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ j (hj : j ≤ 4), Leads (.bonus s 0, mk R S Bw X X2 W cnt, rev)
      (.bonus s ⟨j, by omega⟩, mk R S Bw X X2 W
        (fun b g => cnt b g + if b = !s ∧ g = .bits then j else 0), rev) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have : (fun b g => cnt b g + if b = !s ∧ g = Slot.bits then 0 else 0) = cnt := by
      funext b g; simp
    rw [this]; exact Leads.refl _
  | succ j ih =>
    intro hj
    have h1 : ((⟨j, by omega⟩ : Fin 5) + 1) = ⟨j+1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_add]; omega)
    have h2 : j ≠ 4 := by omega
    refine (ih (by omega)).trans (Leads.step (pc' := .bonus s ⟨j+1, by omega⟩) (o := none)
      (e := fun i => if i = .counter (!s) .bits then .push true else .keep) ?_ ?_ rfl)
    · simp [table, h1, h2]
    · funext r
      cases r with
      | counter b g =>
        simp only [mk]
        by_cases h : b = !s ∧ g = .bits
        · obtain ⟨rfl, rfl⟩ := h; simp [Edit.apply]; exact rep_cons (by omega)
        · have h' : Reg.counter b g ≠ Reg.counter (!s) .bits := by
            intro e; injection e with e1 e2; exact h ⟨e1, e2⟩
          simp [Edit.apply, h, h']
      | _ => simp [mk, Edit.apply]

theorem bonus_phase (s : Bool) (R S Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    Leads (.bonus s 0, mk R S Bw X X2 W cnt, rev)
      (.scan (!s), mk R S Bw X X2 (W - 1)
        (fun b g => cnt b g + if b = !s ∧ g = .bits then 4 else 0), rev) 5 := by
  refine (bonus_loop s R S Bw X X2 rev W cnt 4 le_rfl).trans
    (Leads.step (o := none) (e := fun i => if i = .wait then .pop else .keep) ?_ ?_ rfl)
  · simp [table]
  · funext r; cases r <;> simp [mk, Edit.apply]

theorem drop_cons (w : Word) (i : ℕ) (hi : i < w.length) : w.drop i = w[i] :: w.drop (i+1) :=
  List.drop_eq_getElem_cons hi

theorem take_succ_rev (w : Word) (i : ℕ) (hi : i < w.length) :
    (w.take (i+1)).reverse = w[i] :: (w.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp

theorem scan_cross (w : Word) (i : ℕ) (hi : i < w.length) (hz : (scanLength i).wait = 0) :
    ∃ t ≤ 1920 * storage (scanLength i) + 13, Leads (scanCfg w i) (scanCfg w (i+1)) t := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz ⊢
  have hside : side (i+1) = !s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = tick c := by simp [scanLength, hcdef]
  have hsc : scanCfg w (i+1) = (.scan (!s), mk (w.drop (i+1)) (w.take (i+1)).reverse [] [] []
      (tick c).wait (cntOf (!s) (tick c)), []) := by
    simp only [scanCfg, hside, htick]
  have hstep : Leads (scanCfg w i) (.drain s .pw 0,
      mk (w.drop (i+1)) (w.take (i+1)).reverse [] [] [] 0 (cntOf s c), []) 1 := by
    simp only [scanCfg, hcdef, hsdef]
    rw [drop_cons w i hi, take_succ_rev w i hi]
    refine Leads.step (o := none)
      (e := fun r => if r = .wait then .pop else moveBit .raw .saved w[i] r) ?_ ?_ rfl
    · simp only [table, mk, hz]; simp [List.getElem?_eq_getElem hi]
    · funext r
      cases r <;> simp [mk, moveBit, Edit.apply, hz]
  rw [hsc]
  clear hsc
  generalize w.drop (i+1) = R at hstep ⊢
  generalize (w.take (i+1)).reverse = S at hstep ⊢
  have h := (((((((hstep.trans (drain_field s .pw R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .jpw R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .sq R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .jsq R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .jjsq R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .cols R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .bits R S [] [] [] [] _ _ _ rfl)).trans (bonus_phase s R S [] [] [] [] _ _)
  refine ⟨_, ?_, h.congr_right ?_⟩
  · cases s <;> simp [drainRes, cntOf, get, storage, hz] <;> omega
  · congr 2
    apply mk_congr
    · cases s <;> simp [waitMult, tick, hz, drainRes, cntOf, get] <;> omega
    · intro b g
      cases s <;> cases b <;> cases g <;>
        simp [drainRes, cntOf, get, tick, hz, mult] <;> omega

theorem scan_plain (w : Word) (i : ℕ) (hi : i < w.length) (a : ℕ)
    (hz : (scanLength i).wait = a+1) : Leads (scanCfg w i) (scanCfg w (i+1)) 1 := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz
  have hside : side (i+1) = s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = { c with wait := a } := by
    simp [scanLength, hcdef, tick, hz]
  simp only [scanCfg, hcdef, hsdef, hside, htick]
  rw [drop_cons w i hi, take_succ_rev w i hi]
  refine Leads.step (o := none)
    (e := fun r => if r = .wait then .pop else moveBit .raw .saved w[i] r) ?_ ?_ rfl
  · simp only [table, mk, hz]; simp [List.getElem?_eq_getElem hi]
  · funext r
    cases r with
    | counter b g => cases g <;> simp [mk, moveBit, Edit.apply, cntOf, get]
    | _ => simp [mk, moveBit, Edit.apply, hz]

def scanCost (N : ℕ) := 1920 * (4000 * (N+1)) + 13

theorem scan_phase (w : Word) : ∀ i ≤ w.length,
    ∃ t ≤ i * scanCost w.length, Leads (scanCfg w 0) (scanCfg w i) t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨0, Nat.zero_le _, Leads.refl _⟩
  | succ i ih =>
    intro hi
    obtain ⟨t, ht, h⟩ := ih (by omega)
    have hsb := storage_bound i
    rcases hz : (scanLength i).wait with _ | a
    · obtain ⟨t', ht', h'⟩ := scan_cross w i (by omega) hz
      refine ⟨t+t', ?_, h.trans h'⟩
      have : 1920 * storage (scanLength i) + 13 ≤ scanCost w.length := by
        unfold scanCost; have : storage (scanLength i) ≤ 4000*(w.length+1) := by omega
        omega
      rw [Nat.add_mul]; omega
    · refine ⟨t+1, ?_, h.trans (scan_plain w i (by omega) a hz)⟩
      have : 1 ≤ scanCost w.length := by unfold scanCost; omega
      rw [Nat.add_mul]; omega

/-! ### Output phase -/

def mv (s : Bool) (g : Slot) (a : ℕ) (cnt : Bool → Slot → ℕ) : Bool → Slot → ℕ :=
  fun b h => if h = g then (if b = s then cnt b h - a else cnt b h + a) else cnt b h

theorem mv_step (s : Bool) (g : Slot) (a : ℕ) (cnt : Bool → Slot → ℕ) (ha : cnt s g = a+1) :
    mv s g (a+1) cnt = mv s g a (mv s g 1 cnt) := by
  funext b h; simp only [mv]; split_ifs <;> simp_all <;> omega

theorem mv_zero (s : Bool) (g : Slot) (cnt : Bool → Slot → ℕ) : mv s g 0 cnt = cnt := by
  funext b h; simp only [mv]; split_ifs <;> simp

theorem moveUnit_bank (s : Bool) (g : Slot) (R S Bw X X2 : Word) (W : ℕ)
    (cnt : Bool → Slot → ℕ) (ha : 0 < cnt s g) :
    (fun r => (moveUnit s g r).apply (mk R S Bw X X2 W cnt r)) = mk R S Bw X X2 W (mv s g 1 cnt) := by
  funext r
  cases r with
  | counter b h =>
    simp only [mk, moveUnit, moveBit, mv]
    by_cases hb : b = s
    · subst hb
      by_cases hh : h = g
      · subst hh; simp [Edit.apply]
      · have : Reg.counter b h ≠ Reg.counter b g := by intro e; injection e with _ e2; exact hh e2
        simp [Edit.apply, hh, this]
    · by_cases hh : h = g
      · subst hh
        have hb' : b = !s := by cases b <;> cases s <;> simp_all
        subst hb'
        simp [Edit.apply]; exact rep_cons rfl
      · have h1 : Reg.counter b h ≠ Reg.counter s g := by intro e; injection e with e1 _; exact hb e1
        have h2 : Reg.counter b h ≠ Reg.counter (!s) g := by intro e; injection e with _ e2; exact hh e2
        simp [Edit.apply, hh, h1, h2]
  | _ => simp [mk, moveUnit, moveBit, Edit.apply]

theorem restore_loop (s : Bool) (Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ L R : Word, Leads (.restore s, mk R L Bw X X2 W cnt, rev)
      (.restore s, mk (L.reverse ++ R) [] Bw X X2 W cnt, rev) L.length := by
  intro L
  induction L with
  | nil => intro R; exact Leads.refl _
  | cons x L ih =>
    intro R
    rw [List.length_cons, Nat.add_comm]
    refine (Leads.step (pc' := .restore s) (o := none) (e := moveBit .saved .raw x)
      (B' := mk (x::R) L Bw X X2 W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::R)

theorem restore_done (s : Bool) (R Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    Leads (.restore s, mk R [] Bw X X2 W cnt, rev) (.takeX s s s, mk R [] Bw X X2 W cnt, rev) 1 :=
  Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl

theorem takeX_loop (sR sM sE : Bool) (S X X2 rev : Word) (W : ℕ) : ∀ a L Bw cnt,
    cnt sM .cols = a → a ≤ L.length →
    Leads (.takeX sR sM sE, mk L S Bw X X2 W cnt, rev)
      (.restoreX sR (!sM) sE, mk (L.drop a) S ((L.take a).reverse ++ Bw) X X2 W
        (mv sM .cols a cnt), rev) (a+1) := by
  intro a
  induction a with
  | zero =>
    intro L Bw cnt ha _
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ _ = _
      rw [mv_zero]; simp
  | succ a ih =>
    intro L Bw cnt ha hL
    obtain ⟨x, L, rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hL
      | cons x L => exact ⟨x, L, rfl⟩
    rw [show a+1+1 = 1+(a+1) by omega, mv_step sM .cols a cnt ha]
    refine (Leads.step (pc' := .takeX sR sM sE) (o := none)
      (e := fun i => if i = .raw then .pop else if i = .bw then .push x else moveUnit sM .cols i)
      (B' := mk L S (x::Bw) X X2 W (mv sM .cols 1 cnt)) ?_ ?_ rfl).trans ?_
    · simp [table, mk, ha]
    · have hm := moveUnit_bank sM .cols (x::L) S Bw X X2 W cnt (by omega)
      funext r
      have hr := congrFun hm r
      cases r <;> simp_all [mk, Edit.apply, moveUnit, moveBit]
    · have := ih L (x::Bw) (mv sM .cols 1 cnt) (by simp [mv, ha]) (by simp at hL; omega)
      simpa using this

theorem restoreX_loop (sR sM sE : Bool) (R S X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ Bw X : Word, Leads (.restoreX sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.row sR sM sE, mk R S [] (Bw.reverse ++ X) X2 W cnt, rev) (Bw.length + 1) := by
  intro Bw
  induction Bw with
  | nil => intro X; exact Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  | cons x Bw ih =>
    intro X
    rw [List.length_cons, show Bw.length + 1 + 1 = 1 + (Bw.length + 1) by omega]
    refine (Leads.step (pc' := .restoreX sR sM sE) (o := none) (e := moveBit .bw .xs x)
      (B' := mk R S Bw (x::X) X2 W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::X)

theorem back_loop (sR sM sE : Bool) (R S Bw rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ X2 X : Word, Leads (.back sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.row sR sM sE, mk R S Bw (X2.reverse ++ X) [] W cnt, rev) (X2.length + 1) := by
  intro X2
  induction X2 with
  | nil => intro X; exact Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  | cons x X2 ih =>
    intro X
    rw [List.length_cons, show X2.length + 1 + 1 = 1 + (X2.length + 1) by omega]
    refine (Leads.step (pc' := .back sR sM sE) (o := none) (e := moveBit .xs2 .xs x)
      (B' := mk R S Bw (x::X) X2 W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::X)

theorem header_loop (sR sM sE : Bool) (R S Bw X X2 : Word) (W : ℕ) : ∀ a cnt rev,
    cnt sE .bits = a →
    Leads (.header sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.col sR sM (!sE), mk R S Bw X X2 W (mv sE .bits a cnt), false :: (List.replicate a true ++ rev))
      (a+1) := by
  intro a
  induction a with
  | zero =>
    intro cnt rev ha
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ _ = _
      rw [mv_zero]
  | succ a ih =>
    intro cnt rev ha
    rw [show a+1+1 = 1+(a+1) by omega, mv_step sE .bits a cnt ha]
    refine (Leads.step (pc' := .header sR sM sE) (o := some true) (e := moveUnit sE .bits) ?_
      (moveUnit_bank sE .bits R S Bw X X2 W cnt (by omega)) rfl).trans ?_
    · simp [table, mk, ha]
    · have := ih (mv sE .bits 1 cnt) (true :: rev) (by simp [mv, ha])
      simpa [List.replicate_succ'] using this

open TCS7167RowMachine in
theorem bit_loop (sR sM sE : Bool) (S Bw X X2 : Word) (W : ℕ) : ∀ a R cnt rev,
    cnt sE .bits = a → a ≤ R.length →
    Leads (.bit sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.col sR sM (!sE), mk (R.drop a) S Bw X X2 W (mv sE .bits a cnt),
        (digits (R.take a)).reverse ++ rev) (2*a+1) := by
  intro a
  induction a with
  | zero =>
    intro R cnt rev ha _
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ (by simp [digits])
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ _ = _
      rw [mv_zero]; simp
  | succ a ih =>
    intro R cnt rev ha hR
    obtain ⟨x, R, rfl⟩ : ∃ x R', R = x :: R' := by
      cases R with
      | nil => simp at hR
      | cons x R => exact ⟨x, R, rfl⟩
    rw [show 2*(a+1)+1 = 1 + (1 + (2*a+1)) by omega, mv_step sE .bits a cnt ha]
    refine (Leads.step (pc' := .lit sR sM sE) (o := some true) (e := moveUnit sE .bits) ?_
      (moveUnit_bank sE .bits (x::R) S Bw X X2 W cnt (by omega)) rfl).trans
      ((Leads.step (pc' := .bit sR sM sE) (o := some x)
      (e := fun i => if i = .raw then .pop else .keep)
      (B' := mk R S Bw X X2 W (mv sE .bits 1 cnt)) ?_ ?_ rfl).trans ?_)
    · simp [table, mk, ha]
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, Edit.apply]
    · have := ih R (mv sE .bits 1 cnt) (x :: true :: rev) (by simp [mv, ha]) (by simp at hR; omega)
      simpa [digits] using this

theorem row_halt (sR sM sE : Bool) (R S Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ)
    (h : cnt sR .pw = 0) (fuel : ℕ) :
    namedRun (fuel+1) (.row sR sM sE) (mk R S Bw X X2 W cnt) rev = some rev.reverse :=
  run_halt (by simp [table, mk, h]) fuel

open TCS7167ISISFormat TCS7167RowMachine

theorem entries_succ (e m : ℕ) (d : Word) :
    entries e (m+1) d = d.take e :: entries e m (d.drop e) := by
  simp only [entries, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro l _
    simp only [Function.comp, List.drop_drop]
    congr 2; rw [Nat.succ_mul]; ring

theorem column_one (sR sM sE : Bool) (S Bw X X2 rev : Word) (W : ℕ) (x : Bool) (R : Word)
    (cnt : Bool → Slot → ℕ) (E : ℕ) (hc : 0 < cnt sM .cols) (hE : cnt sE .bits = E)
    (hR : E ≤ R.length) :
    Leads (.col sR sM sE, mk R S Bw (x::X) X2 W cnt, rev)
      (.col sR sM (!sE), mk (R.drop E) S Bw X (x::X2) W (mv sE .bits E (mv sM .cols 1 cnt)),
        (digits (R.take E)).reverse ++ (x :: true :: rev)) (2 + (2*E+1)) := by
  have h1 := Leads.step (pc := .col sR sM sE) (pc' := .sel sR sM sE) (o := some true)
    (e := moveUnit sM .cols) (rev := rev) (by simp [table, mk]; omega)
    (moveUnit_bank sM .cols R S Bw (x::X) X2 W cnt hc) rfl
  have h2 := Leads.step (pc := .sel sR sM sE) (pc' := .bit sR sM sE) (o := some x)
    (e := moveBit .xs .xs2 x) (B := mk R S Bw (x::X) X2 W (mv sM .cols 1 cnt))
    (B' := mk R S Bw X (x::X2) W (mv sM .cols 1 cnt)) (rev := true :: rev)
    (by simp [table, mk]) (by funext r; cases r <;> simp [mk, moveBit, Edit.apply]) rfl
  have h3 := bit_loop sR sM sE S Bw X (x::X2) W E R (mv sM .cols 1 cnt) (x :: true :: rev)
    (by simp [mv, hE]) hR
  exact (h1.trans h2).trans h3

theorem columns_loop (sR sM : Bool) (S Bw Xr : Word) (W E : ℕ) : ∀ (xsL : Word) sE R X2 cnt rev,
    cnt sM .cols = xsL.length → cnt sE .bits = E → cnt (!sE) .bits = 0 →
    xsL.length * E ≤ R.length → sM ≠ sE ∨ True →
    ∃ sE' cnt', Leads (.col sR sM sE, mk R S Bw (xsL ++ Xr) X2 W cnt, rev)
      (.back sR (!sM) sE', mk (R.drop (xsL.length*E)) S Bw Xr (xsL.reverse ++ X2) W cnt',
        (packetsM (xsL.zip (entries E xsL.length R))).reverse ++ rev)
      (xsL.length*(2*E+3) + 1) ∧
      cnt' sE' .bits = E ∧ cnt' (!sE') .bits = 0 ∧
      cnt' (!sM) .cols = cnt (!sM) .cols + xsL.length ∧ cnt' sM .cols = 0 ∧
      ∀ b, cnt' b .pw = cnt b .pw := by
  intro xsL
  induction xsL with
  | nil =>
    intro sE R X2 cnt rev hc hE hE' _ _
    refine ⟨sE, cnt, ?_, hE, hE', by simp, by simpa using hc, fun _ => rfl⟩
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, List.drop_zero, List.reverse_nil,
      List.zip_nil_left, Nat.zero_add]
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ ?_
    · simp [table, mk, hc]
    · show mk _ _ _ _ _ _ _ = _; simp
    · simp [packetsM]
  | cons x xsL ih =>
    intro sE R X2 cnt rev hc hE hE' hR _
    simp only [List.length_cons] at hc hR
    have hER : E ≤ R.length := by nlinarith
    have h1 := column_one sR sM sE S Bw (xsL ++ Xr) X2 rev W x R cnt E (by omega) hE hER
    let cnt1 := mv sE .bits E (mv sM .cols 1 cnt)
    have c1 : cnt1 sM .cols = xsL.length := by simp [cnt1, mv, hc]
    have c2 : cnt1 (!sE) .bits = E := by simp [cnt1, mv, hE']
    have c3 : cnt1 (!!sE) .bits = 0 := by simp [cnt1, mv, hE]
    obtain ⟨sE', cnt', h2, d1, d2, d3, d4, d5⟩ := ih (!sE) (R.drop E) (x::X2) cnt1
      ((digits (R.take E)).reverse ++ (x :: true :: rev)) c1 c2 c3
      (by simp; rw [Nat.succ_mul] at hR; omega) (Or.inr trivial)
    refine ⟨sE', cnt', ?_, d1, d2, ?_, d4, ?_⟩
    · have := h1.trans h2
      rw [show (x :: xsL).length * (2*E+3) + 1 = 2 + (2*E+1) + (xsL.length*(2*E+3)+1) by
        simp [Nat.succ_mul]; ring]
      refine this.congr_right ?_
      have hp : packetsM ((x :: xsL).zip (entries E (x :: xsL).length R)) =
          true :: x :: (digits (R.take E) ++ packetsM (xsL.zip (entries E xsL.length (R.drop E)))) := by
        rw [List.length_cons, entries_succ]; rfl
      have e1 : (R.drop E).drop (xsL.length*E) = R.drop ((x :: xsL).length*E) := by
        rw [List.drop_drop, List.length_cons]; congr 1; ring
      have e2 : xsL.reverse ++ x :: X2 = (x::xsL).reverse ++ X2 := by simp
      have e3 : (packetsM (xsL.zip (entries E xsL.length (R.drop E)))).reverse ++
          ((digits (R.take E)).reverse ++ x :: true :: rev) =
          (packetsM ((x::xsL).zip (entries E (x :: xsL).length R))).reverse ++ rev := by
        rw [hp]; simp
      rw [e1, e2, e3]
    · rw [d3]; simp [cnt1, mv]; omega
    · intro b; rw [d5]; simp [cnt1, mv]

def rowsOut (E M : ℕ) (xsL : Word) : ℕ → Word → Word
  | 0, _ => []
  | r+1, D => instanceWord E (xsL.zip (entries E M D)) ++ rowsOut E M xsL r (D.drop (M*E))

theorem rows_loop (S Bw : Word) (W E M : ℕ) (xsL : Word) (hx : xsL.length = M) :
    ∀ r sR sM sE D cnt rev, cnt sR .pw = r → cnt sM .cols = M → cnt (!sM) .cols = 0 →
      cnt sE .bits = E → cnt (!sE) .bits = 0 → r * (M*E) ≤ D.length →
      ∃ sM' sE' D' cnt', Leads (.row sR sM sE, mk D S Bw xsL [] W cnt, rev)
        (.row sR sM' sE', mk D' S Bw xsL [] W cnt', (rowsOut E M xsL r D).reverse ++ rev)
        (r * (E + M*(2*E+3) + M + 4)) ∧ cnt' sR .pw = 0 := by
  intro r
  induction r with
  | zero =>
    intro sR sM sE D cnt rev h0 _ _ _ _ _
    exact ⟨sM, sE, D, cnt, by simpa [rowsOut] using Leads.refl _, h0⟩
  | succ r ih =>
    intro sR sM sE D cnt rev hr hM hM' hE hE' hD
    have hME : M*E ≤ D.length := by rw [Nat.succ_mul] at hD; omega
    -- row step
    have s1 := Leads.step (pc := .row sR sM sE) (pc' := .header sR sM sE) (o := none)
      (e := moveUnit sR .pw) (rev := rev) (by simp [table, mk, hr])
      (moveUnit_bank sR .pw D S Bw xsL [] W cnt (by omega)) rfl
    let c1 := mv sR .pw 1 cnt
    have s2 := header_loop sR sM sE D S Bw xsL [] W E c1 rev (by simp [c1, mv, hE])
    let c2 := mv sE .bits E c1
    obtain ⟨sE', c3, s3, e1, e2, e3, e4, e5⟩ := columns_loop sR sM S Bw [] W E xsL (!sE) D []
      c2 _ (by simp [c2, c1, mv, hM, hx]) (by simp [c2, c1, mv, hE']) (by simp [c2, c1, mv, hE])
      (by rw [hx]; exact hME) (Or.inr trivial)
    simp only [List.append_nil] at s3
    have s4 := back_loop sR (!sM) sE' (D.drop (xsL.length*E)) S Bw
      ((packetsM (xsL.zip (entries E xsL.length D))).reverse ++
        false :: (List.replicate E true ++ rev)) W c3 xsL.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at s4
    obtain ⟨sM', sE'', D', cnt', s5, z⟩ := ih sR (!sM) sE' (D.drop (M*E)) c3
      ((packetsM (xsL.zip (entries E xsL.length D))).reverse ++
        false :: (List.replicate E true ++ rev))
      (by rw [e5]; simp [c2, c1, mv, hr])
      (by rw [e3]; simp [c2, c1, mv, hM', hx])
      (by simpa using e4) e1 e2
      (by simp; rw [Nat.succ_mul] at hD; omega)
    refine ⟨sM', sE'', D', cnt', ?_, z⟩
    rw [hx] at s3 s4 s5
    have := (((s1.trans s2).trans s3).trans s4).trans s5
    rw [show (r+1) * (E + M*(2*E+3) + M + 4) =
      1 + (E+1) + (M*(2*E+3)+1) + (M+1) + r * (E + M*(2*E+3) + M + 4) by ring]
    convert this using 3
    simp [rowsOut, instanceWord, List.reverse_append, hx]

theorem rowsOut_eq (E M : ℕ) (xs : Word) : ∀ r D, rowsOut E M xs r D =
    ((List.range r).map fun i => instanceWord E (xs.zip (entries E M (D.drop (i*(M*E)))))).flatten := by
  intro r
  induction r with
  | zero => intro D; rfl
  | succ r ih =>
    intro D
    rw [rowsOut, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.flatten_cons, Nat.zero_mul, List.drop_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop]
    congr 4
    rw [Nat.succ_mul]; ring

theorem dims_bounds (N : ℕ) :
    rows (level N) * (cols (level N) * ebits (level N)) ≤ N ∧ rows (level N) * cols (level N) ≤ N ∧
      rows (level N) * ebits (level N) ≤ N ∧ cols (level N) ≤ N ∧
      cols (level N) + rows (level N) * cols (level N) * ebits (level N) ≤ N ∧
      rows (level N) ≤ N + 1 := by
  have hb := level_fits N
  unfold budget at hb
  simp only [rows, cols, ebits] at hb ⊢
  generalize level N = j at hb ⊢
  generalize hu : 2^j = u at hb ⊢
  have hu1 : 1 ≤ u := by rw [← hu]; exact Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos j with h0 | hj
  · subst h0
    have : u = 1 := by rw [← hu]; rfl
    subst this; simp
  · have a1 : u * (8*j*u * (4*j)) = 8*j*u*u*(4*j) := by ring
    have hj4 : 1 ≤ 4*j := by omega
    have a2 : u * (8*j*u) ≤ u * (8*j*u) * (4*j) := Nat.le_mul_of_pos_right _ hj4
    have a3 : u * (4*j) ≤ u * (8*j*u) := by
      have : 4*j ≤ 8*j*u := by nlinarith
      exact Nat.mul_le_mul_left _ this
    have a4 : u ≤ 8*j*u := by nlinarith
    have a5 : u * (8*j*u) * (4*j) = 8*j*u*u*(4*j) := by ring
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem formatter_clock (w : Word) :
    namedRun (polyBound 7700000 2 w.length) (.init 0) (fun r => if r = .raw then w else []) [] =
      some (formatISIS w) := by
  obtain ⟨c, hc⟩ : ∃ c, scanLength w.length = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, side w.length = s := ⟨_, rfl⟩
  have hdim := dimensions w.length
  rw [hc] at hdim
  obtain ⟨hR, hMc, hEc⟩ := hdim
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dims_bounds w.length
  have b7 : rows (level w.length) * (cols (level w.length) * ebits (level w.length)) =
    rows (level w.length) * cols (level w.length) * ebits (level w.length) := by ring
  set j := level w.length
  obtain ⟨t1, ht1, hscan⟩ := scan_phase w w.length le_rfl
  have hend : scanCfg w w.length = (.scan s, mk [] w.reverse [] [] [] c.wait (cntOf s c), []) := by
    unfold scanCfg; rw [hc, hs]; simp
  rw [hend] at hscan
  have h1 : Leads (.scan s, mk [] w.reverse [] [] [] c.wait (cntOf s c), [])
      (.restore s, mk [] w.reverse [] [] [] c.wait (cntOf s c), []) 1 :=
    Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  have h2 := restore_loop s [] [] [] [] c.wait (cntOf s c) w.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := restore_done s w [] [] [] [] c.wait (cntOf s c)
  have h4 := takeX_loop s s s [] [] [] [] c.wait (cols j) w [] (cntOf s c)
    (by simp [cntOf, get, hMc]) (by omega)
  simp only [List.append_nil] at h4
  have h5 := restoreX_loop s (!s) s (w.drop (cols j)) [] [] [] c.wait
    (mv s .cols (cols j) (cntOf s c)) (w.take (cols j)).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_take,
    Nat.min_eq_left b4] at h5
  have hxl : (w.take (cols j)).length = cols j := by simp; omega
  obtain ⟨sM', sE', D', cnt', h6, hz⟩ := rows_loop [] [] c.wait (ebits j) (cols j)
    (w.take (cols j)) hxl (rows j) s (!s) s (w.drop (cols j)) (mv s .cols (cols j) (cntOf s c)) []
    (by simp [mv, cntOf, get, hR]) (by simp [mv, cntOf, get, hMc]) (by simp [mv, cntOf, get, hMc])
    (by simp [mv, cntOf, get, hEc]) (by simp [mv, cntOf, get])
    (by simp; omega)
  have hall := ((((((init_phase w).trans hscan).trans h1).trans h2).trans h3).trans h4).trans h5
    |>.trans h6
  have hT : 144 + t1 + 1 + w.length + 1 + (cols j + 1) + (cols j + 1) +
      rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) + 1 ≤
      polyBound 7700000 2 w.length := by
    have hsc : t1 ≤ w.length * (1920 * (4000 * (w.length+1)) + 13) := ht1
    have e1 : rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) =
        rows j * ebits j + 2 * (rows j * (cols j * ebits j)) + 4 * (rows j * cols j) + 4 * rows j := by
      ring
    rw [e1]
    unfold polyBound
    generalize w.length = n at *
    have p1 : n + 1 ≤ (n+1)^2 := by nlinarith
    have p2 : n * (1920 * (4000 * (n+1)) + 13) ≤ 7680013 * (n+1)^2 := by nlinarith
    omega
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hT
  rw [hg, show 144 + t1 + 1 + w.length + 1 + (cols j + 1) + (cols j + 1) +
      rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) + 1 + g =
      144 + t1 + 1 + w.length + 1 + (cols j + 1) + (cols j + 1) +
      rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) + (g + 1) by omega]
  have := hall (g+1)
  simp only [List.append_nil] at this
  rw [this, row_halt s sM' sE' D' [] [] (w.take (cols j)) [] _ c.wait cnt' hz]
  rw [List.reverse_reverse, rowsOut_eq]
  unfold formatISIS rowPairs
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [List.drop_drop]
  rfl

theorem format_stackfp : StackFP formatISIS :=
  formatter_of_clock 7700000 2 formatISIS formatter_clock

end TCS7167ISISFormatter


/-! ===== Solutions.ISIS_multi_transducer ===== -/

namespace TCS7167ISISMulti
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator TCS7167RowMachine TCS7167ISISFormat

inductive PC where
  | header | start | sel | flag (selected carry : Bool) | digit (selected carry : Bool)
  | rewind | flush
  deriving DecidableEq, Fintype

def ops (input acc tmp : Edit) (i : Fin 3) : Edit :=
  if i = 0 then input else if i = 1 then acc else tmp

def bank (input acc tmp : Word) (i : Fin 3) : Word :=
  if i = 0 then input else if i = 1 then acc else tmp

def program : Program PC 2 where
  start := .header
  table q top :=
    match q with
    | .header => match top 0 with
      | none => none
      | some true => some (.header, ops .pop (.push false) .keep, none)
      | some false => some (.start, ops .pop .keep .keep, none)
    | .start => match top 0 with
      | none => none
      | some true => some (.sel, ops .pop .keep .keep, none)
      | some false => some (.flush, ops .pop .keep .keep, none)
    | .sel => match top 0 with
      | none => none
      | some s => some (.flag s false, ops .pop .keep .keep, none)
    | .flag s c => match top 0 with
      | none => none
      | some false => some (.rewind, ops .pop .keep .keep, none)
      | some true => some (.digit s c, ops .pop .keep .keep, none)
    | .digit s c => match top 0 with
      | none => none
      | some b =>
        let a := (top 1).getD false
        let v := if s then b ^^ a ^^ c else a
        let nextCarry := s && ((b && a) || ((b ^^ a) && c))
        some (.flag s nextCarry, ops .pop .pop (.push v), some b)
    | .rewind => match top 2 with
      | none => some (.start, ops .keep .keep .keep, none)
      | some b => some (.rewind, ops .keep (.push b) .pop, none)
    | .flush => match top 1 with
      | none => some (.header, ops .keep .keep .keep, none)
      | some b => some (.flush, ops .keep .pop .keep, some b)

def rank : PC → ℕ
  | .rewind => 3
  | .start => 2
  | .flush => 1
  | _ => 0

def measure (q : PC) (st : Bank 2) :=
  6*(st 0).length + (st 1).length + 2*(st 2).length + rank q

theorem decrease {q q' : PC} {st : Bank 2} {edits out}
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    measure q' (fun i => (edits i).apply (st i)) < measure q st := by
  cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> cases q <;>
    simp [program, h0, h1, h2] at h <;>
    (repeat' split at h)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals simp [ops, measure, Edit.apply, rank, h0, h1, h2] <;> omega

theorem run_mono' {Q : Type} {t : ℕ} (P : Program Q t) (f g : ℕ)
    (hfg : f ≤ g) (q : Q) (st : Bank t) (rev ans : Word)
    (h : run P f q st rev = some ans) : run P g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

theorem halts (fuel : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (enough : measure q st < fuel) : ∃ ans, run program fuel q st rev = some ans := by
  induction fuel generalizing q st rev with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases he : program.table q (fun i => (st i)[0]?) with
    | none => exact ⟨_,rfl⟩
    | some inst =>
      obtain ⟨next,edits,out⟩ := inst
      exact ih _ _ _ (by have := decrease he; omega)

def eval (q : PC) (st : Bank 2) (rev : Word) : Word :=
  (run program (measure q st+1) q st rev).getD []

theorem eval_at (f : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (hf : measure q st < f) : run program f q st rev = some (eval q st rev) := by
  obtain ⟨ans,ha⟩ := halts (measure q st+1) q st rev (by omega)
  simpa [eval,ha] using run_mono' program _ f (by omega) _ _ _ _ ha

theorem eval_step {q q' : PC} {st : Bank 2} {edits out} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    eval q st rev = eval q' (fun i => (edits i).apply (st i)) (out.toList ++ rev) := by
  conv_lhs => unfold eval
  simp only [run, h]
  rw [eval_at _ _ _ _ (decrease h)]
  rfl

theorem eval_halt {q : PC} {st : Bank 2} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = none) : eval q st rev = rev.reverse := by
  simp [eval, run, h]

def transduce (w : Word) := eval .header (input 2 w) []

theorem transduce_clock (w : Word) :
    run program (polyBound 6 1 w.length) program.start (input 2 w) [] = some (transduce w) := by
  exact eval_at _ _ _ _ (by simp [measure, rank, program, input, polyBound])

theorem bank_step (q q' : PC) (x a b rev : Word) (u v z : Edit) (o : Option Bool)
    (h : program.table q (fun i => (bank x a b i)[0]?) = some (q',ops u v z,o)) :
    eval q (bank x a b) rev = eval q' (bank (u.apply x) (v.apply a) (z.apply b)) (o.toList ++ rev) := by
  rw [eval_step rev h]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem header_ok (m : ℕ) (tail acc rev : Word) :
    eval .header (bank (List.replicate m true ++ false :: tail) acc []) rev =
    eval .start (bank tail (List.replicate m false ++ acc) []) rev := by
  induction m generalizing acc with
  | zero =>
    exact bank_step .header .start _ _ _ _ .pop .keep .keep none rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine (bank_step .header .header _ _ _ _ .pop (.push false) .keep none rfl).trans ?_
    simpa [Edit.apply, List.replicate_succ' (n := m), List.append_assoc] using ih (false::acc)

theorem rewind_ok (x acc tmp rev : Word) :
    eval .rewind (bank x acc tmp) rev = eval .start (bank x (tmp.reverse ++ acc) []) rev := by
  induction tmp generalizing acc with
  | nil => exact bank_step .rewind .start _ _ _ _ .keep .keep .keep none rfl
  | cons b tmp ih =>
    refine (bank_step .rewind .rewind _ _ _ _ .keep (.push b) .pop none rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::acc)

theorem flush_ok (tail acc rev : Word) :
    eval .flush (bank tail acc []) rev = eval .header (bank tail [] []) (acc.reverse ++ rev) := by
  induction acc generalizing rev with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    exact bank_step .flush .header tail [] [] rev .keep .keep .keep none rfl
  | cons b acc ih =>
    refine (bank_step .flush .flush _ _ _ _ .keep .pop .keep (some b) rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::rev)

theorem digits_ok (s c : Bool) (row acc rest tmp rev : Word) (hl : row.length = acc.length) :
    eval (.flag s c) (bank (digits row ++ rest) acc tmp) rev =
    eval .start (bank rest (tmp.reverse ++ (if s then addRow row acc c else acc)) [])
      (row.reverse ++ rev) := by
  induction row generalizing c acc tmp rev with
  | nil =>
    cases acc with
    | nil =>
      refine (bank_step (.flag s c) .rewind _ _ _ _ .pop .keep .keep none rfl).trans ?_
      simpa [Edit.apply, digits, addRow] using rewind_ok rest [] tmp rev
    | cons => simp at hl
  | cons b row ih =>
    cases acc with
    | nil => simp at hl
    | cons a acc =>
      let new := if s then b ^^ a ^^ c else a
      let carry := s && ((b && a) || ((b ^^ a) && c))
      refine (bank_step (.flag s c) (.digit s c) _ _ _ _ .pop .keep .keep none rfl).trans ?_
      refine (bank_step (.digit s c) (.flag s carry) _ _ _ _ .pop .pop (.push new) (some b) rfl).trans ?_
      have step := ih carry acc (new::tmp) (b::rev) (by simpa using hl)
      cases s <;> simpa [Edit.apply, digits, new, carry, addRow, List.reverse_cons, List.append_assoc] using step

theorem rows_ok (m : ℕ) (rs : List (Bool × Word)) (tail acc rev : Word)
    (ha : acc.length = m) (hrows : ∀ p ∈ rs, p.2.length = m) :
    eval .start (bank (packetsM rs ++ tail) acc []) rev =
    eval .header (bank tail [] [])
      (((rs.map Prod.snd).flatten ++ foldRows rs acc).reverse ++ rev) := by
  induction rs generalizing acc rev with
  | nil =>
    refine (bank_step .start .flush _ _ _ _ .pop .keep .keep none rfl).trans ?_
    simpa [Edit.apply, packetsM, foldRows] using flush_ok tail acc rev
  | cons pair rs ih =>
    obtain ⟨s,row⟩ := pair
    have hr : row.length = m := hrows _ List.mem_cons_self
    have hl : (if s then addRow row acc false else acc).length = m := by
      split
      · exact (by rw [TCS7167BitEvaluator.length_add row acc false (hr.trans ha.symm), hr])
      · exact ha
    refine (bank_step .start .sel _ _ _ _ .pop .keep .keep none rfl).trans ?_
    refine (bank_step .sel (.flag s false) _ _ _ _ .pop .keep .keep none
      (by simp [program, bank, packetsM, Edit.apply])).trans ?_
    rw [show Edit.pop.apply (Edit.pop.apply (packetsM ((s,row)::rs) ++ tail)) =
      digits row ++ (packetsM rs ++ tail) by simp [packetsM, Edit.apply]]
    simp only [Edit.apply, Option.toList_none, List.nil_append]
    rw [digits_ok _ _ _ _ _ _ _ (hr.trans ha.symm)]
    simpa [foldRows, List.reverse_append, List.append_assoc] using
      ih _ (row.reverse ++ rev) hl (fun p hp => hrows p (List.mem_cons_of_mem _ hp))

theorem instance_ok (e : ℕ) (rs : List (Bool × Word)) (tail rev : Word)
    (hrows : ∀ p ∈ rs, p.2.length = e) :
    eval .header (bank (instanceWord e rs ++ tail) [] []) rev =
    eval .header (bank tail [] []) ((rowOut e rs).reverse ++ rev) := by
  unfold instanceWord
  rw [List.append_assoc, List.cons_append, header_ok]
  simpa [rowOut] using rows_ok e rs tail (List.replicate e false) rev (by simp) hrows

theorem multi_ok (e : ℕ) (insts : List (List (Bool × Word))) (rev : Word)
    (h : ∀ rs ∈ insts, ∀ p ∈ rs, p.2.length = e) :
    eval .header (bank ((insts.map (instanceWord e)).flatten) [] []) rev =
    rev.reverse ++ (insts.map (rowOut e)).flatten := by
  induction insts generalizing rev with
  | nil => simpa using eval_halt (q := .header) (st := bank [] [] []) rev rfl
  | cons rs insts ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [instance_ok e rs _ rev (h rs List.mem_cons_self),
      ih _ (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    simp

theorem multi_spec : ∃ (B : Type) (_ : Fintype B) (q : ℕ) (Q : Program B q) (C d : ℕ) (g : Word → Word),
    (∀ y, run Q (polyBound C d y.length) Q.start (input q y) [] = some (g y)) ∧
    ∀ (e : ℕ) (insts : List (List (Bool × Word))), (∀ rs ∈ insts, ∀ p ∈ rs, p.2.length = e) →
      g ((insts.map (instanceWord e)).flatten) = (insts.map (rowOut e)).flatten := by
  refine ⟨PC, inferInstance, 2, program, 6, 1, transduce, transduce_clock, ?_⟩
  intro e insts h
  have hb (w : Word) : input 2 w = bank w [] [] := by funext i; fin_cases i <;> rfl
  unfold transduce
  rw [hb]
  simpa using multi_ok e insts [] h

end TCS7167ISISMulti


/-! ===== Solutions.ISIS_payload_eq ===== -/

namespace TCS7167ISISPayload
open Atlas500.B TCS7167BinaryISIS TCS7167ISISFormat TCS7167RowMachine TCS7167BitEvaluator
open scoped BigOperators

theorem ofFn_blocks {r L : ℕ} {β : Type} (E : Cube L ≃ β) (a : Fin r → β) :
    List.ofFn ((((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => E)).symm a) =
    (List.ofFn fun i => List.ofFn (E.symm (a i))).flatten := by
  rw [List.ofFn_mul]
  congr 1; congr 1; funext i; congr 1; funext l
  have hk : (⟨i * L + l, by
      calc ↑i * L + ↑l < (↑i + 1) * L := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left l.prop _
        _ ≤ r * L := Nat.mul_le_mul_right _ i.prop⟩ : Fin (r*L)) = finProdFinEquiv (i,l) :=
    Fin.ext (by simp [finProdFinEquiv]; ring)
  rw [hk]
  simp [Equiv.arrowCongr, Equiv.curry, Equiv.piCongrRight]

theorem ofFn_split {p q : ℕ} (u : Cube p) (v : Cube q) :
    List.ofFn ((split p q).symm (u,v)) = List.ofFn u ++ List.ofFn v := by
  rw [List.ofFn_add]
  congr 1
  · congr 1; funext i
    show (split p q).symm (u,v) (Fin.castAdd q i) = u i
    simp only [split, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.refl_symm, Equiv.refl_apply]
  · congr 1; funext i
    simp only [split, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr, Equiv.refl_symm, Equiv.refl_apply]

theorem sum_digits {m : ℕ} (x : Cube m) :
    number (List.ofFn x) = ∑ j : Fin m, (x j).toNat * 2^j.val := by
  induction m with
  | zero => simp [number]
  | succ m ih =>
    rw [List.ofFn_succ, number, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

theorem fin_to_residue {q : ℕ} [NeZero q] (t : Fin q) :
    (ZMod.finEquiv q t) = ((t.val : ℕ) : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    apply Fin.ext
    change t.val = t.val % (q+1)
    exact (Nat.mod_eq_of_lt t.isLt).symm

theorem residueBits_number (j : ℕ) (x : Cube (ebits j)) :
    residueBits j x = ((number (List.ofFn x) : ℕ) : Residue j) := by
  rw [sum_digits]
  change ZMod.finEquiv _ (finFunctionFinEquiv (fun i => finTwoEquiv.symm (x i))) = _
  rw [fin_to_residue, finFunctionFinEquiv_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> rfl

theorem zero_number (m : ℕ) : number (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, number, ih]

theorem add_mod {m : ℕ} {u v : Word} (hu : u.length = m) (hv : v.length = m) :
    (number (addRow u v false) : ZMod (2^m)) = (number u : ZMod (2^m)) + number v := by
  obtain ⟨carry, hc⟩ := add_exact u v false (hu.trans hv.symm)
  simp only [hu, Bool.toNat_false, Nat.add_zero] at hc
  have h := congrArg (fun a : ℕ => (a : ZMod (2^m))) hc
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h

theorem encode_sum (j : ℕ) (r : Residue j) (bs : Word)
    (hl : bs.length = ebits j) (hv : (number bs : Residue j) = r) :
    List.ofFn ((residueBits j).symm r) = bs := by
  obtain ⟨x,hx⟩ : ∃ x : Cube (ebits j), List.ofFn x = bs :=
    ⟨fun i => bs.get (Fin.cast hl.symm i), by
      apply List.ext_getElem (by simpa using hl.symm)
      intro i h _
      simp⟩
  rw [← hx] at hv ⊢
  rw [← residueBits_number] at hv
  rw [← hv, Equiv.symm_apply_apply]

theorem foldRows_spec {m n : ℕ} (s : Fin n → Bool) (r : Fin n → Word)
    (hr : ∀ l, (r l).length = m) (acc : Word) (ha : acc.length = m) :
    (foldRows (List.ofFn fun l => (s l, r l)) acc).length = m ∧
    (number (foldRows (List.ofFn fun l => (s l, r l)) acc) : ZMod (2^m)) =
      number acc + ∑ l, (if s l then (number (r l) : ZMod (2^m)) else 0) := by
  induction n generalizing acc with
  | zero => simpa [foldRows] using ha
  | succ n ih =>
    rw [List.ofFn_succ, foldRows, Fin.sum_univ_succ]
    have hacc : (if s 0 then addRow (r 0) acc false else acc).length = m := by
      split
      · rw [length_add _ _ _ ((hr 0).trans ha.symm), hr 0]
      · exact ha
    obtain ⟨hl, hv⟩ := ih (fun l => s l.succ) (fun l => r l.succ) (fun l => hr l.succ) _ hacc
    refine ⟨hl, ?_⟩
    rw [hv]
    by_cases h : s 0
    · simp only [h, if_true]; rw [add_mod (hr 0) ha]; ring
    · simp [h]

theorem ofFn_eq_range {α : Type} {n : ℕ} (f : Fin n → α) (g : ℕ → α) (h : ∀ i : Fin n, f i = g i) :
    List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨k, by simpa using h1⟩

theorem fits_len (w : Word) :
    cols (level w.length) + rows (level w.length) * cols (level w.length) * ebits (level w.length)
      ≤ w.length :=
  Nat.findGreatest_spec (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget, cols])

theorem plant_bit (w : Word) (l : Fin (cols (level w.length))) :
    (layout w.length w.get).1.1 l = w.getD l.val false := by
  have hl : l.val < w.length := by have := fits_len w; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rfl

theorem entry_bound {m e n i l b : ℕ} (hi : i < n) (hl : l < m) (hb : b < e) :
    b + e * (l + m * i) < e * m * n := by
  have h1 : b + e * l + 1 ≤ e * m := by
    calc b + e * l + 1 ≤ e * (l+1) := by rw [Nat.mul_succ]; omega
      _ ≤ e * m := Nat.mul_le_mul_left _ hl
  have h2 : e * m * (i+1) ≤ e * m * n := Nat.mul_le_mul_left _ hi
  have e3 : b + e * (l + m * i) = (b + e * l) + e * m * i := by ring
  rw [e3]
  nlinarith

theorem row_bound {m e n i k : ℕ} (hi : i < n) (hk : k < m) :
    i * (m * e) + k * e + e ≤ n * m * e := by
  have h1 : e * (k+1) ≤ e * m := Nat.mul_le_mul_left _ hk
  have h2 : (i+1) * (m * e) ≤ n * (m * e) := Nat.mul_le_mul_right _ hi
  have e1 : i * (m * e) + k * e + e = e * (k+1) + i * (m * e) := by ring
  have e2 : n * m * e = n * (m * e) := by ring
  rw [e1, e2]
  have e3 : (i+1) * (m * e) = e * m + i * (m * e) := by ring
  omega

theorem matrix_entry (w : Word) (i : Fin (rows (level w.length))) (l : Fin (cols (level w.length))) :
    (layout w.length w.get).1.2 i l = residueBits (level w.length) (fun b =>
      w.getD (cols (level w.length) + (b.val + ebits (level w.length) *
        (l.val + cols (level w.length) * i.val))) false) := by
  show residueBits _ _ = residueBits _ _
  congr 1; funext b
  have hb : cols (level w.length) + (b.val + ebits (level w.length) *
      (l.val + cols (level w.length) * i.val)) < w.length := by
    have := entry_bound i.isLt l.isLt b.isLt
    have := fits_len w
    nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rfl

theorem candidate_eq (w : Word) :
    candidate w = List.replicate w.length true ++ false :: payloadISIS w := by
  have hfit := fits_len w
  set j := level w.length with hj
  set m := cols j
  set e := ebits j
  set n := rows j
  have hmc : cols (level w.length) = m := rfl
  have hmc' : cols j = m := rfl
  let x := (layout w.length w.get).1.1
  let A := (layout w.length w.get).1.2
  let E : ℕ → Fin m → Word := fun i l =>
    List.ofFn fun b : Fin e => w.getD (m + (b.val + e * (l.val + m * i))) false
  have hrow : ∀ i : Fin n, rowPairs w i = List.ofFn fun l => (x l, E i l) := by
    intro i
    show (w.take m).zip (entries e m (w.drop (m + i.val * (m * e)))) = _
    have hmN : m ≤ w.length := by omega
    apply List.ext_getElem
    · simp only [List.length_zip, List.length_take, entries, List.length_map, List.length_range,
        List.length_ofFn]
      omega
    intro k h1 h2
    have hk : k < m := by simpa using h2
    simp only [List.getElem_zip, List.getElem_ofFn, List.getElem_take]
    refine Prod.ext ?_ ?_
    · show w[k] = (layout w.length w.get).1.1 ⟨k, hk⟩
      rw [plant_bit]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · show (entries e m (w.drop (m + i.val * (m * e))))[k]'_ = E i ⟨k, hk⟩
      simp only [entries, List.getElem_map, List.getElem_range, E]
      apply List.ext_getElem
      · have hb := row_bound (e := e) i.isLt hk
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      intro b hb1 hb2
      have hbe : b < e := by simpa using hb2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      have hidx : m + (b + e * (k + m * i.val)) < w.length := by
        have := entry_bound i.isLt hk hbe; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      congr 1
      ring
  show tag w.length (List.ofFn ((publicBits j).symm fun i => (A i, syndrome A x i))) = _
  unfold tag
  congr 2
  have h1 : List.ofFn ((publicBits j).symm fun i => (A i, syndrome A x i)) =
      (List.ofFn fun i => List.ofFn ((rowBits j).symm (A i, syndrome A x i))).flatten :=
    ofFn_blocks (rowBits j) _
  rw [h1]
  show _ = ((List.range n).map fun i => rowOut e (rowPairs w i)).flatten
  congr 1
  apply ofFn_eq_range
  intro i
  have h2 : List.ofFn ((rowBits j).symm (A i, syndrome A x i)) =
      List.ofFn ((blocks j m).symm (A i)) ++ List.ofFn ((residueBits j).symm (syndrome A x i)) :=
    ofFn_split _ _
  have h3 : List.ofFn ((blocks j m).symm (A i)) =
      (List.ofFn fun l => List.ofFn ((residueBits j).symm (A i l))).flatten :=
    ofFn_blocks (residueBits j) _
  have hAE : ∀ l, List.ofFn ((residueBits j).symm (A i l)) = E i l := by
    intro l
    show List.ofFn ((residueBits j).symm ((layout w.length w.get).1.2 i l)) = _
    rw [matrix_entry, Equiv.symm_apply_apply]
  rw [h2, h3, rowOut, hrow i, List.map_ofFn]
  congr 1
  · exact congrArg (fun L => (List.ofFn L).flatten) (funext fun l => hAE l)
  · have hE : ∀ l, (E i l).length = e := fun l => by simp [E]
    obtain ⟨hl, hv⟩ := foldRows_spec (fun l => x l) (fun l => E i l) hE
      (List.replicate e false) (by simp)
    refine encode_sum j _ _ hl ?_
    rw [hv, zero_number, Nat.cast_zero, zero_add]
    show _ = ∑ l, if x l then A i l else 0
    refine Finset.sum_congr rfl fun l _ => ?_
    have : A i l = (number (E i l) : Residue j) := by
      rw [← hAE l, ← residueBits_number, Equiv.apply_symm_apply]
    rw [this]

end TCS7167ISISPayload


/-! ===== Solutions.Atlas_bit_stack_composition ===== -/

namespace AtlasBitStacks
open Atlas500.B

private def pack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    Fin ((p+1)+(q+1)+1) → α := Fin.append (Fin.append a b) (fun _ => c)

private def lhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (p+1)) :=
  x (Fin.castAdd 1 (Fin.castAdd (q+1) i))
private def rhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (q+1)) :=
  x (Fin.castAdd 1 (Fin.natAdd (p+1) i))
private def buf {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) :=
  x (Fin.natAdd ((p+1)+(q+1)) 0)

private theorem observe {p q : ℕ} {α β : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α)
    (f : α → β) : (fun i => f (pack a b c i)) = pack (fun i => f (a i)) (fun i => f (b i)) (f c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem effect {p q : ℕ} (a : Bank p) (b : Bank q) (c : Word)
    (u : Fin (p+1) → Edit) (v : Fin (q+1) → Edit) (e : Edit) :
    (fun i => (pack u v e i).apply (pack a b c i)) =
    pack (fun i => (u i).apply (a i)) (fun i => (v i).apply (b i)) (e.apply c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem keep (w : Word) : Edit.keep.apply w = w := rfl
private theorem pop (b : Bool) (w : Word) : Edit.pop.apply (b::w) = w := rfl

private abbrev Phase' (A B : Type) := A ⊕ (Unit ⊕ B)

private def emitToStack : Option Bool → Edit
  | none => .keep
  | some v => .push v

private def joinPrograms {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q) :
    Program (Phase' A B) (p+1+(q+1)) where
  start := .inl P.start
  table pc top :=
    match pc with
    | .inl a =>
      match P.table a (lhs top) with
      | none => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some (a',ed,o) => some (.inl a', pack ed (fun _ => .keep) (emitToStack o), none)
    | .inr (.inl _) =>
      match buf top with
      | none => some (.inr (.inr Q.start), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some v => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep)
        (fun i => if i = 0 then .push v else .keep) .pop, none)
    | .inr (.inr b) =>
      match Q.table b (rhs top) with
      | none => none
      | some (b',ed,o) => some (.inr (.inr b'), pack (fun _ => .keep) ed .keep, o)

private theorem lpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    lhs (pack a b c) = a := by funext i; simp [lhs,pack]

private theorem rpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    rhs (pack a b c) = b := by funext i; simp [rhs,pack]

private theorem bpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    buf (pack a b c) = c := by simp [buf,pack]

private theorem right_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (current : B) (a : Bank p) (b : Bank q) (rev : Word) :
    run (joinPrograms P Q) fuel (.inr (.inr current)) (pack a b []) rev = run Q fuel current b rev := by
  induction fuel generalizing current b rev with
  | zero => rfl
  | succ fuel ih =>
    simp only [run]
    rw [observe a b [] (fun w : Word => w[0]?)]
    simp only [joinPrograms, rpack]
    cases h : Q.table current (fun i => (b i)[0]?) with
    | none => rfl
    | some instr =>
      obtain ⟨b',ed,out⟩ := instr
      simp only [effect (p := p) (q := q), keep]
      exact ih _ _ _

private theorem transfer {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (a : Bank p) (w stash : Word) :
    run (joinPrograms P Q) (fuel+1+stash.length) (.inr (.inl ())) (pack a (input q w) stash) [] =
      run Q fuel Q.start (input q (stash.reverse ++ w)) [] := by
  induction stash generalizing w with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,run,observe a (input q w) [] (fun w : Word => w[0]?),
      joinPrograms,bpack,List.getElem?_nil,effect (p := p) (q := q),keep,Option.toList_none,List.nil_append,List.reverse_nil]
    exact right_run P Q _ _ _ _ _
  | cons b stash ih =>
    rw [List.length_cons, ← Nat.add_assoc (fuel+1) stash.length 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,bpack,List.getElem?_cons_zero,effect (p := p) (q := q),keep,pop,Option.toList_none,List.nil_append]
    have hb : (fun i : Fin (q+1) => (if i = 0 then Edit.push b else .keep).apply (input q w i)) =
        input q (b::w) := by funext i; by_cases h : i = 0 <;> simp [input,h,Edit.apply]
    rw [hb]
    change run (joinPrograms P Q) _ (.inr (.inl ())) (pack a (input q (b::w)) stash) [] = _
    simpa [List.reverse_cons, List.append_assoc] using ih (b::w)

private theorem run_more {A : Type} {p : ℕ} (P : Program A p) (f g : ℕ) (hfg : f ≤ g)
    (a : A) (st : Bank p) (rev ans : Word) (h : run P f a st rev = some ans) :
    run P g a st rev = some ans := by
  induction f generalizing g a st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem left_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (qt : ℕ) (a : A) (st : Bank p) (rev y ans : Word)
    (hP : run P fuel a st rev = some y)
    (hQ : run Q qt Q.start (input q y) [] = some ans) :
    run (joinPrograms P Q) (qt+1+y.length+fuel) (.inl a) (pack st (input q []) rev) [] = some ans := by
  induction fuel generalizing a st rev with
  | zero => simp [run] at hP
  | succ fuel ih =>
    rw [← Nat.add_assoc (qt+1+y.length) fuel 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,lpack]
    rw [run] at hP
    cases ht : P.table a (fun i => (st i)[0]?) with
    | none =>
      simp only [ht,Option.some.injEq] at hP
      subst y
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      apply run_more (f := qt+1+rev.length) (hfg := by simp)
      exact (transfer P Q qt st [] rev).trans (by simpa using hQ)
    | some instr =>
      obtain ⟨a',ed,out⟩ := instr
      simp only [ht] at hP
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      have ho : (emitToStack out).apply rev = out.toList ++ rev := by cases out <;> rfl
      rw [ho]
      exact ih _ _ _ hP

private theorem run_length {A : Type} {p : ℕ} (P : Program A p) (fuel : ℕ) (q : A) (st : Bank p)
    (rev y : Word) (h : run P fuel q st rev = some y) : y.length ≤ rev.length + fuel := by
  induction fuel generalizing q st rev with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [run] at h
    split at h
    · simp only [Option.some.injEq] at h; subst y; simp
    · rename_i next cmd out ht
      have h' := ih _ _ _ h
      cases out <;> simp_all <;> omega

private theorem initial_packed (p q : ℕ) (w : Word) :
    input (p+1+(q+1)) w = pack (input p w) (input q []) [] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j
    · have he : Fin.castAdd 1 (Fin.castAdd (q+1) h) = 0 ↔ h = 0 := by
        simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_zero]
      simp [pack, input, he]
    · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this
  · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this

/-- Compile the two-stage pipeline with the specified stack-step budget.
The extra steps copy the output of the first program onto the next input. -/
theorem compile_pipeline {A B : Type} [Fintype A] [Fintype B] {p q : ℕ}
    (P : Program A p) (Q : Program B q) :
    ∃ M : TM, ∀ (w y z : Word) (t u budget : ℕ),
      run P t P.start (input p w) [] = some y →
      run Q u Q.start (input q y) [] = some z →
      u + 1 + y.length + t ≤ budget → det M w (2 * budget) = some z := by
  refine ⟨compile (joinPrograms P Q), fun w y z t u budget hp hq hb => ?_⟩
  rw [compile_det, initial_packed]
  exact run_more _ _ _ hb _ _ _ _ (left_run P Q _ _ _ _ _ _ _ hp hq)

theorem fp_after_stack_formatter {B : Type} [Fintype B] {q : ℕ} (Q : Program B q)
    (f g : Word → Word) (hf : StackFP f) (C d : ℕ)
    (hg : ∀ y, run Q (polyBound C d y.length) Q.start (input q y) [] = some (g y)) :
    FP (fun w => g (f w)) := by
  obtain ⟨n,p,D,k,P,hP⟩ := hf
  apply fp_of_program (joinPrograms P Q) (C*(D+1)^d+1+2*D) (k*d+k)
  intro w
  let X := w.length+1
  let cost := D*X^k
  have hlen : (f w).length ≤ cost := by simpa [cost,X,polyBound] using run_length P _ _ _ _ _ (hP w)
  have h1 : 1 ≤ X^k := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hbound : (f w).length+1 ≤ (D+1)*X^k := by dsimp [cost] at hlen; rw [Nat.add_mul]; omega
  have h := left_run P Q _ _ _ _ _ _ _ (hP w) (hg (f w))
  rw [initial_packed]
  apply run_more _ _ _ _ _ _ _ _ h
  change C*((f w).length+1)^d + 1 + (f w).length + cost ≤ (C*(D+1)^d+1+2*D)*X^(k*d+k)
  have hd : 1 ≤ X^(k*d) := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have h2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound d)
  rw [mul_pow, ← pow_mul] at h2
  rw [pow_add]
  dsimp [cost] at *
  nlinarith [Nat.mul_le_mul_left (C*(D+1)^d*X^(k*d)) h1,
    Nat.mul_le_mul_left (D*X^k) hd, Nat.mul_le_mul_left (X^(k*d)) h1]

end AtlasBitStacks


/-! ===== Solutions.AtlasFP_length_prefix ===== -/

namespace AtlasLengthPrefix
open Atlas500.B

private abbrev State (M : TM) := Fin (M.states + 1)
private abbrev Tape (M : TM) := Fin (M.tapes + 1)
private abbrev Cell (M : TM) := Fin (M.symbols + 3)

private def liftQ {M : TM} (q : State M) : Fin (M.states + 2 + 1) :=
  ⟨q.val + 2, by have := q.isLt; omega⟩

private def liftAction {M : TM} :
    Action (State M) (Cell M) (Tape M) →
    Action (Fin (M.states + 2 + 1)) (Cell M) (Tape M)
  | .halt => .halt
  | .step q wr mv out => .step (liftQ q) wr mv out

private def onInput {M : TM} (mv : Move) (i : Tape M) : Move :=
  if i = 0 then mv else .stay

/-- Two fresh states read the input without altering any tape, emit its unary
length and a delimiter, and rewind before transferring control. -/
def wrap (M : TM) : TM where
  states := M.states + 2
  symbols := M.symbols
  tapes := M.tapes
  table q read coin :=
    if q.val = 0 then
      if read 0 = 0 then .step 1 read (onInput (M := M) .left) (some false)
      else .step 0 read (onInput (M := M) .right) (some true)
    else if q.val = 1 then
      if read 0 = 0 then .step (liftQ (M := M) 0) read (onInput (M := M) .right) none
      else .step 1 read (onInput (M := M) .left) none
    else liftAction (M.table ⟨q.val-2, by have := q.isLt; omega⟩ read coin)

private def lifted {M : TM} (s : Config M) (rev : Word) : Config (wrap M) where
  q := liftQ s.q
  head := s.head
  cells := s.cells
  revOutput := s.revOutput ++ rev

private theorem relay (M : TM) (t : ℕ) (r : ℕ → Bool) (s : Config M) (rev : Word) :
    sim (wrap M) t r (lifted s rev) =
      (sim M t r s).map (fun w => rev.reverse ++ w) := by
  induction t generalizing r s with
  | zero => rfl
  | succ t ih =>
    unfold sim
    simp only [lifted, wrap, liftQ, Nat.add_eq_zero_iff, and_false, Nat.reduceEqDiff,
      ↓reduceIte, Nat.add_sub_cancel]
    cases h : M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | halt => simp [liftAction, List.reverse_append]
    | step q wr mv out =>
      simp only [liftAction]
      rw [← List.append_assoc]
      exact ih (fun j => r (j+1)) ⟨q, (fun i => match mv i with
        | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1),
        (fun i j => if j = s.head i then wr i else s.cells i j), out.toList ++ s.revOutput⟩

private def pos {M : TM} (j : ℤ) (i : Tape M) : ℤ := if i = 0 then j else 0
private def scanCfg (M : TM) (w : Word) (q : Fin (M.states+2+1)) (j : ℤ) (rev : Word) :
    Config (wrap M) := ⟨q, pos (M := M) j, (initial M w).cells, rev⟩

private theorem sameWrite {M : TM} (cells : Tape M → ℤ → Cell M) (head : Tape M → ℤ) :
    (fun i j => if j = head i then cells i (head i) else cells i j) = cells := by
  funext i j
  split <;> simp_all

private theorem seek_right {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .right i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j+1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem seek_left {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .left i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j-1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem activeCell (M : TM) (w : Word) (j : ℕ) (hj : j < w.length) :
    (initial M w).cells 0 (pos (M := M) j 0) ≠ 0 := by
  simp [initial, pos, List.getElem?_eq_getElem hj]
  cases w[j] <;> intro h <;> have hv := congrArg Fin.val h <;> simp [Nat.mod_eq_of_lt (by omega : 2 < M.symbols+3)] at hv

private theorem scanOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 0 (j+1 : ℤ) (true :: rev)) := by
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_right (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem scanEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 w.length rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((w.length:ℤ)-1) (false :: rev)) := by
  have hz : (initial M w).cells 0 (pos (M := M) w.length 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, hz, Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) w.length
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 (-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  have hz : (initial M w).cells 0 (pos (M := M) (-1) 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, hz,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  change Config.mk _ _ _ _ = Config.mk _ _ _ _
  congr 1
  · exact (seek_right (M := M) (-1)).trans (by funext i; simp [pos, initial])
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewind (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j ≤ w.length) :
    sim (wrap M) (t+1+j) (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  induction j with
  | zero => simpa using rewindEnd M w t rev
  | succ j ih =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact (rewindOne M w j (t+1+j) rev (by omega)).trans (ih (by omega))

private theorem scan (M : TM) (w : Word) (j left t : ℕ) (rev : Word) (hj : j+left = w.length) :
    sim (wrap M) (t+left) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 w.length (List.replicate left true ++ rev)) := by
  induction left generalizing j rev with
  | zero => simpa using congrArg (fun (a : ℕ) => sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 a rev)) hj
  | succ left ih =>
    rw [← Nat.add_assoc, scanOne M w j (t+left) rev (by omega)]
    simpa [List.replicate_succ', List.append_assoc] using
      ih (j+1) (true::rev) (by omega)

/-- Exact overhead, including the empty input case and timeouts. -/
theorem wrap_det (M : TM) (w : Word) (t : ℕ) :
    det (wrap M) w (t + 2*(w.length+1)) =
      (det M w t).map (fun y => List.replicate w.length true ++ false :: y) := by
  let n := w.length
  have hi : initial (wrap M) w = scanCfg M w 0 0 [] := by
    unfold initial scanCfg
    congr 1
    funext i
    simp [pos]
  unfold det
  rw [hi, show t+2*(w.length+1) = (t+1+w.length+1)+w.length by omega]
  rw [show (0:ℤ) = (↑(0:ℕ):ℤ) by rfl,
    scan M w 0 w.length (t+1+w.length+1) [] (by omega)]
  rw [scanEnd, rewind M w w.length t _ le_rfl, relay]
  simp [List.reverse_cons, List.append_assoc]

private theorem sim_more (M : TM) (t u : ℕ) (htu : t ≤ u) (r : ℕ → Bool)
    (s : Config M) (y : Word) (h : sim M t r s = some y) : sim M u r s = some y := by
  induction t generalizing u r s with
  | zero => simp [sim] at h
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      simp only [sim] at h ⊢
      split at h
      · exact h
      · exact ih u (by omega) _ _ h

theorem fp_length_prefix (f : Word → Word) (hf : FP f) :
    FP (fun w => List.replicate w.length true ++ false :: f w) := by
  obtain ⟨M,B,k,hM⟩ := hf
  refine ⟨wrap M, B+2, k+1, fun w => ?_⟩
  have enough : polyBound B k w.length + 2*(w.length+1) ≤ polyBound (B+2) (k+1) w.length := by
    unfold polyBound
    rw [pow_succ, Nat.add_mul]
    have hpow : 1 ≤ (w.length+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (B*(w.length+1)^k) (Nat.le_add_left 1 w.length),
      Nat.mul_le_mul_right (w.length+1) hpow]
  apply sim_more _ _ _ enough
  change det (wrap M) w _ = _
  rw [wrap_det, hM]
  rfl

end AtlasLengthPrefix


/-! ===== Solutions.ISIS_candidate_fp ===== -/

namespace TCS7167ISISCandidate
open Atlas500.B AtlasBitStacks TCS7167BinaryISIS TCS7167ISISFormat

theorem pair_lengths (w : Word) (i : ℕ) (hi : i < rows (level w.length)) :
    ∀ p ∈ rowPairs w i, p.2.length = ebits (level w.length) := by
  intro p hp
  obtain ⟨_, _, _, _, b5, _⟩ := TCS7167ISISFormatter.dims_bounds w.length
  unfold rowPairs at hp
  have hz := List.of_mem_zip hp
  obtain ⟨_, h2⟩ := hz
  unfold entries at h2
  obtain ⟨l, hl, hl2⟩ := List.mem_map.mp h2
  rw [← hl2]
  rw [List.mem_range] at hl
  clear hl2 h2 hp
  generalize hj : level w.length = j at *
  simp only [List.length_take, List.length_drop]
  have h3 : (i+1) * (cols j * ebits j) ≤ rows j * (cols j * ebits j) :=
    Nat.mul_le_mul_right _ hi
  have h4 : (l+1) * ebits j ≤ cols j * ebits j := Nat.mul_le_mul_right _ hl
  have e1 : rows j * (cols j * ebits j) = rows j * cols j * ebits j := by ring
  rw [Nat.add_mul, Nat.one_mul] at h3 h4
  apply Nat.min_eq_left
  omega

theorem format_eq (w : Word) : formatISIS w =
    ((((List.range (rows (level w.length))).map (rowPairs w)).map
      (instanceWord (ebits (level w.length))))).flatten := by
  unfold formatISIS; simp [List.map_map, Function.comp_def]

theorem payload_eq (w : Word) : payloadISIS w =
    ((((List.range (rows (level w.length))).map (rowPairs w)).map
      (rowOut (ebits (level w.length))))).flatten := by
  unfold payloadISIS; simp [List.map_map, Function.comp_def]

theorem solution : FP TCS7167BinaryISIS.candidate := by
  obtain ⟨B, hB, q, Q, C, d, g, hclock, hspec⟩ := TCS7167ISISMulti.multi_spec
  haveI := hB
  have hfp := fp_after_stack_formatter Q formatISIS g TCS7167ISISFormatter.format_stackfp C d hclock
  have hgf : (fun w => g (formatISIS w)) = payloadISIS := by
    funext w
    rw [format_eq, payload_eq]
    apply hspec
    intro rs hrs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrs
    exact pair_lengths w i (List.mem_range.mp hi)
  rw [hgf] at hfp
  have := AtlasLengthPrefix.fp_length_prefix payloadISIS hfp
  have hc : TCS7167BinaryISIS.candidate =
      fun w => List.replicate w.length true ++ false :: payloadISIS w :=
    funext TCS7167ISISPayload.candidate_eq
  rw [hc]; exact this

end TCS7167ISISCandidate

theorem solution : Atlas500.B.FP TCS7167BinaryISIS.candidate :=
  TCS7167ISISCandidate.solution
