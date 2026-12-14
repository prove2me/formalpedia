-- Prove2me | solution 1 for TCS7167Packing.format_stackfp
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:40:00.779581+00:00
-- url     : https://prove2.me/submissions/a6371ebb-7b5d-43e0-b0d8-64a382ee4d0a

import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
import Definitions.hex_49.hex_fc.Def_TCS7167_RowFormat


namespace TCS7167Packing
open Atlas500.B TCS7167PackedSubsetSum

/-- Unary-register schedule. A zero countdown means that reading one more
input bit will reach the next fitting level. All updates are additions of
old counters and fixed constants, or one decrement. -/
structure Counters where
  wait : ℕ
  gap : ℕ
  first : ℕ
  second : ℕ
  oddStep : ℕ
  count : ℕ
  rowWidth : ℕ
  deriving DecidableEq, Repr

def origin : Counters := ⟨2,2,22,42,1,0,0⟩

def tick (s : Counters) : Counters :=
  if s.wait = 0 then
    ⟨s.gap+s.first, s.gap+s.first, s.first+s.second, s.second+24,
      s.oddStep+2, s.count+s.oddStep, s.rowWidth+s.oddStep+1⟩
  else { s with wait := s.wait-1 }

def scanLength : ℕ → Counters
  | 0 => origin
  | N+1 => tick (scanLength N)

private def invariant (N k : ℕ) : Counters :=
  ⟨budget (k+1) - (N+1), 4*k^3+9*k^2+9*k+2, 12*k^2+30*k+22,
    24*k+42, 2*k+1, items k, width k⟩

private theorem gap_identity (k : ℕ) :
    budget (k+1) = budget k + (4*k^3+9*k^2+9*k+3) := by
  simp [budget,width,items]
  ring

private theorem budget_mono : StrictMono budget :=
  strictMono_nat_of_lt_succ fun k => by rw [gap_identity]; omega

private theorem schedule_invariant (N : ℕ) :
    ∃ k, budget k ≤ N ∧ N < budget (k+1) ∧ scanLength N = invariant N k := by
  induction N with
  | zero => exact ⟨0,by decide,by decide,rfl⟩
  | succ N ih =>
    obtain ⟨k,hl,hh,he⟩ := ih
    rw [scanLength, he]
    by_cases h : N+1 = budget (k+1)
    · refine ⟨k+1, by omega, by rw [h]; exact budget_mono (Nat.lt_succ_self _), ?_⟩
      have hg := gap_identity (k+1)
      have hwait : budget ((k+1)+1) - ((N+1)+1) =
          4*(k+1)^3+9*(k+1)^2+9*(k+1)+2 := by omega
      rw [h] at hwait
      simp only [tick,invariant,hwait,h,Nat.sub_self,if_pos,items,width]
      congr 1 <;> ring
    · refine ⟨k,by omega,by omega,?_⟩
      have hn : budget (k+1) - (N+1) ≠ 0 := by omega
      simp only [tick,invariant,hn]
      congr 1

theorem schedule_at (N : ℕ) : scanLength N = invariant N (level N) := by
  obtain ⟨k,hlo,hhi,hk⟩ := schedule_invariant N
  have hkn : k ≤ N := ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
    (Nat.le_add_right _ _)).trans hlo
  have hkl : k ≤ level N := Nat.le_findGreatest (P := fun i => budget i ≤ N) hkn hlo
  have fits : budget (level N) ≤ N := Nat.findGreatest_spec
    (P := fun j => budget j ≤ N) (Nat.zero_le _) (by simp [budget,width,items])
  have eq : k = level N := by
    by_contra h
    have := budget_mono.monotone (show k+1 ≤ level N by omega)
    omega
  simpa only [← eq] using hk

theorem dimensions (N : ℕ) :
    (scanLength N).count = items (level N) ∧ (scanLength N).rowWidth = width (level N) := by
  rw [schedule_at]; exact ⟨rfl,rfl⟩

/-- Total number of unary counter symbols after reading N bits. The bound
also controls a literal copy-and-add implementation of each update. -/
def storage (s : Counters) :=
  s.wait+s.gap+s.first+s.second+s.oddStep+s.count+s.rowWidth

theorem storage_bound (N : ℕ) : storage (scanLength N) ≤ 100*(N+1) := by
  obtain ⟨k,hlo,hhi,hk⟩ := schedule_invariant N
  have hg := gap_identity k
  rw [hk]
  unfold storage invariant
  simp only
  have hw : budget (k+1)-(N+1) ≤ 4*k^3+9*k^2+9*k+2 := by omega
  have hpoly : 2*(4*k^3+9*k^2+9*k+2)+(12*k^2+30*k+22)+(24*k+42)+
      (2*k+1)+items k+width k ≤ 100*(budget k+1) := by
    cases k with
    | zero => decide
    | succ k => simp only [items,width,budget]; ring_nf; omega
  omega

def formatByScan (w : Word) : Word :=
  let s := scanLength w.length
  TCS7167RowMachine.encode s.rowWidth (pairRows s.rowWidth (w.take s.count)
    ((w.drop s.count).take (s.count*s.rowWidth)))

theorem formatByScan_eq (w : Word) : formatByScan w = formatInput w := by
  simp only [formatByScan,formatInput,(dimensions w.length).1,(dimensions w.length).2]

/-- Six end-of-register transitions, 24 bonus ticks and a bank switch. -/
def crossingCharge (s : Counters) : ℕ :=
  s.gap+s.first+s.second+s.oddStep+s.count+s.rowWidth+31

/-- Extra ticks beyond the single scan transition per input bit. -/
def crossingTicks : ℕ → ℕ
  | 0 => 0
  | N+1 => crossingTicks N + if (scanLength N).wait = 0 then crossingCharge (scanLength N) else 0

private theorem crossing_charge_le (N k : ℕ) :
    crossingCharge (invariant N k) + 34*budget k ≤ 34*budget (k+1) := by
  rw [gap_identity]
  simp only [crossingCharge,invariant,items,width]
  ring_nf
  omega

private theorem amortization (N : ℕ) :
    ∃ k, budget k ≤ N ∧ N < budget (k+1) ∧ crossingTicks N ≤ 34*budget k := by
  induction N with
  | zero => exact ⟨0,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨k,hlo,hhi,hcost⟩ := ih
    obtain ⟨j,hjl,hjh,hs⟩ := schedule_invariant N
    have hjk : j = k := by
      rcases lt_trichotomy j k with h|h|h
      · have := budget_mono.monotone (show j+1 ≤ k by omega); omega
      · exact h
      · have := budget_mono.monotone (show k+1 ≤ j by omega); omega
    subst j
    rw [crossingTicks,hs]
    by_cases h : N+1 = budget (k+1)
    · refine ⟨k+1,by omega,by rw [h]; exact budget_mono (Nat.lt_succ_self _),?_⟩
      have hz : (invariant N k).wait = 0 := by simp [invariant,h]
      rw [if_pos hz]
      have := crossing_charge_le N k
      omega
    · refine ⟨k,by omega,by omega,?_⟩
      have hn : (invariant N k).wait ≠ 0 := by simp only [invariant]; omega
      simpa [hn] using hcost

/-- Fuel allocated to the controller phases, including the final halt inspection. -/
def formatterFuel (N : ℕ) : ℕ :=
  let n := items (level N)
  let m := width (level N)
  43 + N + crossingTicks N + 1 + N + 1 + m + 1 + n + 1 + n + 1 + n*(2*m+2) + 1

theorem formatterFuel_le (N : ℕ) : formatterFuel N ≤ polyBound 50 1 N := by
  obtain ⟨j,hjl,_,hj⟩ := amortization N
  have hcost : crossingTicks N ≤ 34*N := by omega
  have hf : budget (level N) ≤ N := Nat.findGreatest_spec
    (P := fun j => budget j ≤ N) (Nat.zero_le _) (by simp [budget,items,width])
  let k := level N
  let n := items k
  let m := width k
  change n+n*m ≤ N at hf
  have hm : m ≤ N := by
    by_cases h : k = 0
    · simp [m,width,h,items]
    · have hp : 0 < n := by simpa [n,items] using (Nat.pow_pos (Nat.pos_of_ne_zero h) (n := 2))
      have := Nat.mul_le_mul_right m hp
      omega
  change 43+N+crossingTicks N+1+N+1+m+1+n+1+n+1+n*(2*m+2)+1 ≤ 50*(N+1)^1
  have he : n*(2*m+2) = 2*(n*m)+2*n := by ring
  rw [he,pow_one]; omega

end TCS7167Packing


namespace TCS7167Formatter
open Atlas500.B AtlasBitStacks TCS7167Packing

inductive Field where
  | gap | first | second | oddStep | count | rowWidth
  deriving DecidableEq, Repr

instance : Fintype Field where
  elems := {.gap, .first, .second, .oddStep, .count, .rowWidth}
  complete f := by cases f <;> decide

inductive Reg where
  | raw | saved | backwards | selectors | wait
  | counter (side : Bool) (field : Field)
  deriving Fintype, DecidableEq, Repr

inductive Control where
  | init (index : Fin 43)
  | scan (side : Bool)
  | drain (side : Bool) (field : Field)
  | bonus (side : Bool) (index : Fin 25)
  | restore (side : Bool)
  | header (side : Bool)
  | takeSelectors (side : Bool)
  | restoreSelectors (side : Bool)
  | row (side : Bool)
  | coordinate (side : Bool)
  | literal (side : Bool)
  deriving Fintype, DecidableEq, Repr

def initialCount : Reg → ℕ
  | .wait | .counter false .gap => 2
  | .counter false .first => 22
  | .counter false .second => 42
  | .counter false .oddStep => 1
  | _ => 0

def successor : Field → Option Field
  | .gap => some .first
  | .first => some .second
  | .second => some .oddStep
  | .oddStep => some .count
  | .count => some .rowWidth
  | .rowWidth => none

/-- Transfer one unary unit of the source field to every destination
containing that summand in the next-level recurrence. -/
def contributes : Field → Field → Bool
  | .gap, .gap | .first, .gap | .first, .first | .second, .first
  | .second, .second | .oddStep, .oddStep | .oddStep, .count
  | .oddStep, .rowWidth | .count, .count | .rowWidth, .rowWidth => true
  | _, _ => false

def drainEdit (side : Bool) (src : Field) : Reg → Edit
  | .wait => if src = .gap ∨ src = .first then .push true else .keep
  | .counter bank dst =>
    if bank = side then (if src = dst then .pop else .keep)
    else if contributes src dst then .push true else .keep
  | _ => .keep

def bonusCount : Field → ℕ
  | .second => 24
  | .oddStep => 2
  | .rowWidth => 1
  | _ => 0

def moveBit (src dst : Reg) (b : Bool) (i : Reg) : Edit :=
  if i = src then .pop else if i = dst then .push b else .keep

abbrev Step := Control × (Reg → Edit) × Option Bool

/-- Explicit finite controller. The two counter banks alternate between
levels. A crossing consumes each old bank and builds its successor in
the empty bank. The formatter then reuses the width counters to delimit rows. -/
def table (pc : Control) (top : Reg → Option Bool) : Option Step :=
  let stay := fun _ : Reg => Edit.keep
  match pc with
  | .init j =>
    if j.val = 42 then some (.scan false, stay, none)
    else some (.init (j+1), fun i => if j.val < initialCount i then .push true else .keep, none)
  | .scan s =>
    match top .raw with
    | none => some (.restore s, stay, none)
    | some b =>
      let crossing := (top .wait).isNone
      some (if crossing then .drain s .gap else .scan s,
        fun i => if i = .wait then .pop else moveBit .raw .saved b i, none)
  | .drain s f =>
    if (top (.counter s f)).isSome then some (.drain s f,drainEdit s f,none)
    else some (match successor f with | some g => .drain s g | none => .bonus s 0, stay,none)
  | .bonus s j =>
    if j.val = 24 then some (.scan (!s),stay,none)
    else some (.bonus s (j+1), fun i => match i with
      | .counter b f => if b != s && j.val < bonusCount f then .push true else .keep
      | _ => .keep, none)
  | .restore s =>
    match top .saved with
    | some b => some (.restore s,moveBit .saved .raw b,none)
    | none => some (.header s,stay,none)
  | .header s =>
    if (top (.counter s .rowWidth)).isSome then
      some (.header s,moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true, some true)
    else some (.takeSelectors s,stay,some false)
  | .takeSelectors s =>
    if (top (.counter s .count)).isSome then
      some (.takeSelectors s,fun i => if i = .counter s .count then .pop
        else moveBit .raw .backwards ((top .raw).getD false) i,none)
    else some (.restoreSelectors s,stay,none)
  | .restoreSelectors s =>
    match top .backwards with
    | some b => some (.restoreSelectors s,moveBit .backwards .selectors b,none)
    | none => some (.row (!s),stay,none)
  | .row s =>
    match top .selectors with
    | none => none
    | some b => some (.coordinate s,fun i => if i = .selectors then .pop else .keep,some b)
  | .coordinate s =>
    if (top (.counter s .rowWidth)).isSome then
      some (.literal s,moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true,some true)
    else some (.row (!s),stay,some false)
  | .literal s =>
    some (.coordinate s,fun i => if i = .raw then .pop else .keep, some ((top .raw).getD false))

/-- Use an equivalence taking the distinguished input or start element to
index zero. The transition table itself uses only named finite controls. -/
noncomputable def numbering {α : Type} [Fintype α] (start : α) :
    α ≃ Fin (Fintype.card α-1+1) := by
  classical
  haveI : Nonempty α := ⟨start⟩
  let e : α ≃ Fin (Fintype.card α-1+1) := (Fintype.equivFin α).trans
    (finCongr (by have := Fintype.card_pos (α := α); omega))
  exact e.trans (Equiv.swap (e start) 0)

def namedRun : ℕ → Control → (Reg → Word) → Word → Option Word
  | 0, _, _, _ => none
  | fuel+1, pc, bank, rev =>
    match table pc (fun r => (bank r)[0]?) with
    | none => some rev.reverse
    | some (pc',edits,out) =>
      namedRun fuel pc' (fun r => (edits r).apply (bank r)) (out.toList ++ rev)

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

/-- The remaining certificate for this particular controller can be stated
directly in its named semantics. Renumbering the finite bank is verified. -/
theorem formatter_of_clock (B k : ℕ)
    (h : ∀ w, namedRun (polyBound B k w.length) (.init 0)
      (fun r => if r = .raw then w else []) [] = some (formatInput w)) :
    StackFP formatInput := by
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

private theorem namedRun_mono (small large : ℕ) (hle : small ≤ large)
    (q : Control) (v : Reg → Word) (rev result : Word)
    (h : namedRun small q v rev = some result) : namedRun large q v rev = some result := by
  induction small generalizing large q v rev with
  | zero => simp [namedRun] at h
  | succ small ih =>
    obtain ⟨large,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show large ≠ 0 by omega)
    simp only [namedRun] at h ⊢
    split at h
    · exact h
    · exact ih large (by omega) _ _ _ h

theorem formatter_of_exact_execution
    (h : ∀ w, namedRun (formatterFuel w.length) (.init 0)
      (fun r => if r = .raw then w else []) [] = some (formatInput w)) :
    StackFP formatInput := by
  apply formatter_of_clock 50 1
  intro w
  exact namedRun_mono _ _ (formatterFuel_le w.length) _ _ _ _ (h w)

end TCS7167Formatter


set_option linter.unusedSimpArgs false

namespace TCS7167Formatter
open Atlas500.B AtlasBitStacks TCS7167Packing TCS7167PackedSubsetSum

abbrev Cfg := Control × (Reg → Word) × Word

def Leads (c c' : Cfg) (t : ℕ) : Prop :=
  ∀ f, namedRun (t+f) c.1 c.2.1 c.2.2 = namedRun f c'.1 c'.2.1 c'.2.2

theorem Leads.refl (c : Cfg) : Leads c c 0 := fun f => by simp

theorem Leads.trans {a b c : Cfg} {t t' : ℕ} (h : Leads a b t) (h' : Leads b c t') :
    Leads a c (t+t') := fun f => by rw [Nat.add_assoc, h, h']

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

def mk (raw saved bw sel : Word) (wt : ℕ) (cnt : Bool → Field → ℕ) : Reg → Word
  | .raw => raw
  | .saved => saved
  | .backwards => bw
  | .selectors => sel
  | .wait => List.replicate wt true
  | .counter b f => List.replicate (cnt b f) true


def get : Field → Counters → ℕ
  | .gap, c => c.gap
  | .first, c => c.first
  | .second, c => c.second
  | .oddStep, c => c.oddStep
  | .count, c => c.count
  | .rowWidth, c => c.rowWidth

def cntOf (s : Bool) (c : Counters) : Bool → Field → ℕ := fun b f => if b = s then get f c else 0

def side : ℕ → Bool
  | 0 => false
  | i+1 => if (scanLength i).wait = 0 then !side i else side i

def scanCfg (w : Word) (i : ℕ) : Cfg :=
  (.scan (side i), mk (w.drop i) (w.take i).reverse [] [] (scanLength i).wait
    (cntOf (side i) (scanLength i)), [])

def initBank (w : Word) (j : ℕ) : Reg → Word :=
  fun r => if r = .raw then w else List.replicate (min j (initialCount r)) true

theorem init_loop (w : Word) : ∀ j (hj : j ≤ 42),
    Leads (.init 0, initBank w 0, []) (.init ⟨j, by omega⟩, initBank w j, []) j := by
  intro j
  induction j with
  | zero => intro _; exact Leads.refl _
  | succ j ih =>
    intro hj
    refine (ih (by omega)).trans (Leads.step (pc' := .init ⟨j+1, by omega⟩) (o := none) (e := fun i => if j < initialCount i then .push true else .keep) ?_ ?_ rfl)
    · have h1 : ((⟨j, by omega⟩ : Fin 43) + 1) = ⟨j+1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add]; omega)
      have h2 : j ≠ 42 := by omega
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
    (scanCfg w 0) 43 := by
  have h0 : (fun r : Reg => if r = .raw then w else []) = initBank w 0 := by
    funext r; simp [initBank]
  rw [h0]
  show Leads _ (Control.scan false, _, []) (42+1)
  refine (init_loop w 42 le_rfl).trans (Leads.step (pc' := .scan false) (o := none) (e := fun _ => .keep) ?_ ?_ rfl)
  · simp [table]
  · funext r
    cases r with
    | counter b f => cases b <;> cases f <;> simp [initBank, initialCount, Edit.apply, scanCfg, mk, cntOf, get, side, scanLength, origin]
    | _ => simp [initBank, initialCount, Edit.apply, scanCfg, mk, cntOf, get, side, scanLength, origin]

theorem mk_congr {R S Bw Sel : Word} {W W' : ℕ} {c c' : Bool → Field → ℕ}
    (hW : W = W') (hc : ∀ b g, c b g = c' b g) : mk R S Bw Sel W c = mk R S Bw Sel W' c' := by
  subst hW; have : c = c' := funext fun b => funext fun g => hc b g
  subst this; rfl

def nextPc (s : Bool) (f : Field) : Control :=
  match successor f with
  | some g => .drain s g
  | none => .bonus s 0

def drainRes (s : Bool) (f : Field) (a : ℕ) (cnt : Bool → Field → ℕ) : Bool → Field → ℕ :=
  fun b g => if b = s then (if g = f then 0 else cnt b g)
    else cnt b g + if contributes f g then a else 0

def waitAdd (f : Field) (a : ℕ) : ℕ := if f = .gap ∨ f = .first then a else 0

theorem drain_field (s : Bool) (f : Field) (R S Bw Sel rev : Word) : ∀ a W cnt, cnt s f = a →
    Leads (.drain s f, mk R S Bw Sel W cnt, rev)
      (nextPc s f, mk R S Bw Sel (W + waitAdd f a) (drainRes s f a cnt), rev) (a+1) := by
  intro a
  induction a with
  | zero =>
    intro W cnt ha
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · cases f <;> simp [table, mk, ha, successor, nextPc]
    · show mk R S Bw Sel W cnt = _
      apply mk_congr (by simp [waitAdd])
      intro b g; simp only [drainRes]
      split_ifs <;> simp_all
  | succ a ih =>
    intro W cnt ha
    let cnt1 : Bool → Field → ℕ := fun b g => if b = s then (if g = f then a else cnt b g)
      else cnt b g + if contributes f g then 1 else 0
    have h1 := ih (W + if f = .gap ∨ f = .first then 1 else 0) cnt1 (by simp [cnt1])
    rw [show a+1+1 = 1 + (a+1) by omega]
    refine (Leads.step (pc' := .drain s f) (o := none) (e := drainEdit s f)
      (B' := mk R S Bw Sel (W + if f = .gap ∨ f = .first then 1 else 0) cnt1) ?_ ?_ rfl).trans
      ?_
    · simp [table, mk, ha]
    · funext r
      cases r with
      | counter b g =>
        simp only [mk, drainEdit, cnt1]
        by_cases hb : b = s
        · subst hb; by_cases hg : f = g
          · subst hg; simp [Edit.apply, ha]
          · simp [Edit.apply, hg, Ne.symm hg]
        · by_cases hc : contributes f g <;> simp [Edit.apply, hb, hc, List.replicate_succ]
      | wait =>
        simp only [mk, drainEdit]
        by_cases hf : f = .gap ∨ f = .first
        · simp [hf, Edit.apply, List.replicate_succ]
        · simp [hf, Edit.apply]
      | _ => simp [mk, drainEdit, Edit.apply]
    · have e : mk R S Bw Sel (W + waitAdd f (a+1)) (drainRes s f (a+1) cnt) =
          mk R S Bw Sel ((W + if f = .gap ∨ f = .first then 1 else 0) + waitAdd f a)
            (drainRes s f a cnt1) := by
        apply mk_congr
        · simp only [waitAdd]; split_ifs <;> omega
        · intro b g; simp only [drainRes, cnt1]
          split_ifs <;> (try simp_all) <;> omega
      rw [e]; exact h1

theorem bonus_loop (s : Bool) (R S Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    ∀ j (hj : j ≤ 24), Leads (.bonus s 0, mk R S Bw Sel W cnt, rev)
      (.bonus s ⟨j, by omega⟩, mk R S Bw Sel W
        (fun b f => cnt b f + if b ≠ s then min j (bonusCount f) else 0), rev) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have : (fun b f => cnt b f + if b ≠ s then min 0 (bonusCount f) else 0) = cnt := by
      funext b f; simp
    rw [this]; exact Leads.refl _
  | succ j ih =>
    intro hj
    have h1 : ((⟨j, by omega⟩ : Fin 25) + 1) = ⟨j+1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_add]; omega)
    have h2 : j ≠ 24 := by omega
    refine (ih (by omega)).trans (Leads.step (pc' := .bonus s ⟨j+1, by omega⟩) (o := none)
      (e := fun i => match i with
        | .counter b f => if b != s && j < bonusCount f then .push true else .keep
        | _ => .keep) ?_ ?_ rfl)
    · simp [table, h1, h2]
      try (funext i; cases i <;> simp)
    · funext r
      cases r with
      | counter b g =>
        simp only [mk]
        by_cases hb : b = s
        · subst hb; simp [Edit.apply]
        · by_cases hc : j < bonusCount g
          · simp [Edit.apply, hb, hc]
            rw [show cnt b g + (j+1) = (cnt b g + min j (bonusCount g)) + 1 by omega,
              List.replicate_succ]
          · simp [Edit.apply, hb, hc]
            omega
      | _ => simp [mk, Edit.apply]

theorem bonus_phase (s : Bool) (R S Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    Leads (.bonus s 0, mk R S Bw Sel W cnt, rev)
      (.scan (!s), mk R S Bw Sel W
        (fun b f => cnt b f + if b ≠ s then bonusCount f else 0), rev) 25 := by
  refine (bonus_loop s R S Bw Sel rev W cnt 24 le_rfl).trans
    (Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl)
  · simp [table]
  · show mk _ _ _ _ _ _ = _
    apply mk_congr rfl
    intro b g
    have : bonusCount g ≤ 24 := by cases g <;> simp [bonusCount]
    simp [Nat.min_eq_right this]

theorem Leads.congr_right {a b b' : Cfg} {t : ℕ} (h : Leads a b t) (e : b = b') : Leads a b' t :=
  e ▸ h

theorem drop_cons (w : Word) (i : ℕ) (hi : i < w.length) : w.drop i = w[i] :: w.drop (i+1) :=
  List.drop_eq_getElem_cons hi

theorem take_succ_rev (w : Word) (i : ℕ) (hi : i < w.length) :
    (w.take (i+1)).reverse = w[i] :: (w.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp

theorem scan_cross (w : Word) (i : ℕ) (hi : i < w.length) (hz : (scanLength i).wait = 0) :
    ∃ t ≤ storage (scanLength i) + 32, Leads (scanCfg w i) (scanCfg w (i+1)) t := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz ⊢
  have hside : side (i+1) = !s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = tick c := by simp [scanLength, hcdef]
  have hsc : scanCfg w (i+1) = (.scan (!s), mk (w.drop (i+1)) (w.take (i+1)).reverse [] []
      (tick c).wait (cntOf (!s) (tick c)), []) := by
    simp only [scanCfg, hside, htick]
  have hstep : Leads (scanCfg w i) (.drain s .gap,
      mk (w.drop (i+1)) (w.take (i+1)).reverse [] [] 0 (cntOf s c), []) 1 := by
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
  have h := ((((((hstep.trans (drain_field s .gap R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .first R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .second R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .oddStep R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .count R S [] [] [] _ _ _ rfl)).trans
    (drain_field s .rowWidth R S [] [] [] _ _ _ rfl)).trans (bonus_phase s R S [] [] [] _ _)
  refine ⟨_, ?_, h.congr_right ?_⟩
  · cases s <;> simp [drainRes, cntOf, get, storage] <;> omega
  · congr 2
    apply mk_congr
    · cases s <;> simp [waitAdd, tick, hz, drainRes, cntOf, get]
    · intro b g
      cases s <;> cases b <;> cases g <;>
        simp [drainRes, cntOf, get, tick, hz, contributes, bonusCount] <;> omega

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

theorem scan_phase (w : Word) : ∀ i ≤ w.length,
    ∃ t ≤ i * (100*(w.length+1)+32), Leads (scanCfg w 0) (scanCfg w i) t := by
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
      have : storage (scanLength i) + 32 ≤ 100*(w.length+1)+32 := by omega
      rw [Nat.add_mul]; omega
    · exact ⟨t+1, by rw [Nat.add_mul]; omega, h.trans (scan_plain w i (by omega) a hz)⟩

theorem restore_loop (s : Bool) (Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    ∀ L R : Word, Leads (.restore s, mk R L Bw Sel W cnt, rev)
      (.restore s, mk (L.reverse ++ R) [] Bw Sel W cnt, rev) L.length := by
  intro L
  induction L with
  | nil => intro R; exact Leads.refl _
  | cons x L ih =>
    intro R
    rw [List.length_cons, Nat.add_comm]
    refine (Leads.step (pc' := .restore s) (o := none) (e := moveBit .saved .raw x)
      (B' := mk (x::R) L Bw Sel W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::R)

theorem restore_done (s : Bool) (R Bw Sel rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    Leads (.restore s, mk R [] Bw Sel W cnt, rev) (.header s, mk R [] Bw Sel W cnt, rev) 1 :=
  Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl

def mvW (s : Bool) (a : ℕ) (cnt : Bool → Field → ℕ) : Bool → Field → ℕ :=
  fun b g => if g = .rowWidth then (if b = s then cnt b g - a else cnt b g + a) else cnt b g

theorem mvW_step (s : Bool) (a : ℕ) (cnt : Bool → Field → ℕ) (ha : cnt s .rowWidth = a+1) :
    mvW s (a+1) cnt = mvW s a (mvW s 1 cnt) := by
  funext b g; simp only [mvW]; split_ifs <;> simp_all <;> omega

theorem moveW_bank (s : Bool) (R S Bw Sel : Word) (W : ℕ) (cnt : Bool → Field → ℕ) (a : ℕ)
    (ha : cnt s .rowWidth = a+1) :
    (fun r => (moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true r).apply
      (mk R S Bw Sel W cnt r)) = mk R S Bw Sel W (mvW s 1 cnt) := by
  funext r
  cases r with
  | counter b g =>
    cases b <;> cases g <;> cases s <;> simp_all [mk, moveBit, Edit.apply, mvW, List.replicate_succ]
  | _ => simp [mk, moveBit, Edit.apply]

theorem header_loop (s : Bool) (R S Bw Sel : Word) (W : ℕ) : ∀ a cnt rev, cnt s .rowWidth = a →
    Leads (.header s, mk R S Bw Sel W cnt, rev)
      (.takeSelectors s, mk R S Bw Sel W (mvW s a cnt), false :: (List.replicate a true ++ rev))
      (a+1) := by
  intro a
  induction a with
  | zero =>
    intro cnt rev ha
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ = _
      apply mk_congr rfl; intro b g; simp [mvW]
  | succ a ih =>
    intro cnt rev ha
    rw [show a+1+1 = 1+(a+1) by omega, mvW_step s a cnt ha]
    refine (Leads.step (pc' := .header s) (o := some true)
      (e := moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true) ?_
      (moveW_bank s R S Bw Sel W cnt a ha) rfl).trans ?_
    · simp [table, mk, ha]
    · have := ih (mvW s 1 cnt) (true :: rev) (by simp [mvW, ha])
      simpa [List.replicate_succ'] using this

theorem take_loop (s : Bool) (S Sel rev : Word) (W : ℕ) : ∀ a L Bw cnt, cnt s .count = a →
    a ≤ L.length →
    Leads (.takeSelectors s, mk L S Bw Sel W cnt, rev)
      (.restoreSelectors s, mk (L.drop a) S ((L.take a).reverse ++ Bw) Sel W
        (fun b g => if b = s ∧ g = .count then 0 else cnt b g), rev) (a+1) := by
  intro a
  induction a with
  | zero =>
    intro L Bw cnt ha _
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ = _
      apply mk_congr rfl; intro b g; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact ha
      · rfl
  | succ a ih =>
    intro L Bw cnt ha hL
    obtain ⟨x, L, rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hL
      | cons x L => exact ⟨x, L, rfl⟩
    let cnt1 : Bool → Field → ℕ := fun b g => if b = s ∧ g = .count then a else cnt b g
    rw [show a+1+1 = 1+(a+1) by omega]
    refine (Leads.step (pc' := .takeSelectors s) (o := none)
      (e := fun i => if i = .counter s .count then .pop else moveBit .raw .backwards x i)
      (B' := mk L S (x::Bw) Sel W cnt1) ?_ ?_ rfl).trans ?_
    · simp [table, mk, ha]
    · funext r
      cases r with
      | counter b g =>
        by_cases h : b = s ∧ g = .count
        · obtain ⟨rfl, rfl⟩ := h; simp [mk, Edit.apply, ha, cnt1]
        · have h' : Reg.counter b g ≠ Reg.counter s .count := by
            intro e; injection e with e1 e2; exact h ⟨e1, e2⟩
          simp [mk, Edit.apply, moveBit, cnt1, h, h']
      | _ => simp [mk, Edit.apply, moveBit]
    · have := ih L (x::Bw) cnt1 (by simp [cnt1]) (by simp at hL; omega)
      convert this using 4
      all_goals first
        | simp
        | (funext b g; simp only [cnt1]; split_ifs <;> rfl)

theorem restoreSel_loop (s : Bool) (R S rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) :
    ∀ Bw Sel : Word, Leads (.restoreSelectors s, mk R S Bw Sel W cnt, rev)
      (.row (!s), mk R S [] (Bw.reverse ++ Sel) W cnt, rev) (Bw.length + 1) := by
  intro Bw
  induction Bw with
  | nil => intro Sel; exact Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  | cons x Bw ih =>
    intro Sel
    rw [List.length_cons, show Bw.length + 1 + 1 = 1 + (Bw.length + 1) by omega]
    refine (Leads.step (pc' := .restoreSelectors s) (o := none) (e := moveBit .backwards .selectors x)
      (B' := mk R S Bw (x::Sel) W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::Sel)

open TCS7167RowMachine in
theorem coord_loop (s : Bool) (S Bw Sel : Word) (W : ℕ) : ∀ a R cnt rev,
    cnt s .rowWidth = a → a ≤ R.length →
    Leads (.coordinate s, mk R S Bw Sel W cnt, rev)
      (.row (!s), mk (R.drop a) S Bw Sel W (mvW s a cnt), (digits (R.take a)).reverse ++ rev)
      (2*a+1) := by
  intro a
  induction a with
  | zero =>
    intro R cnt rev ha _
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ (by simp [digits])
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ = _
      apply mk_congr rfl; intro b g; simp [mvW]
  | succ a ih =>
    intro R cnt rev ha hR
    obtain ⟨x, R, rfl⟩ : ∃ x R', R = x :: R' := by
      cases R with
      | nil => simp at hR
      | cons x R => exact ⟨x, R, rfl⟩
    rw [show 2*(a+1)+1 = 1 + (1 + (2*a+1)) by omega, mvW_step s a cnt ha]
    refine (Leads.step (pc' := .literal s) (o := some true)
      (e := moveBit (.counter s .rowWidth) (.counter (!s) .rowWidth) true) ?_
      (moveW_bank s (x::R) S Bw Sel W cnt a ha) rfl).trans
      ((Leads.step (pc' := .coordinate s) (o := some x)
      (e := fun i => if i = .raw then .pop else .keep)
      (B' := mk R S Bw Sel W (mvW s 1 cnt)) ?_ ?_ rfl).trans ?_)
    · simp [table, mk, ha]
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, Edit.apply]
    · have := ih R (mvW s 1 cnt) (x :: true :: rev) (by simp [mvW, ha]) (by simp at hR; omega)
      simpa [digits] using this

open TCS7167RowMachine in
theorem rows_loop (m : ℕ) (S Bw : Word) (W : ℕ) : ∀ (Sel : Word) s R cnt rev,
    cnt s .rowWidth = m → cnt (!s) .rowWidth = 0 → Sel.length * m ≤ R.length →
    ∃ s' R' cnt', Leads (.row s, mk R S Bw Sel W cnt, rev)
      (.row s', mk R' S Bw [] W cnt', (packets (pairRows m Sel R)).reverse ++ rev)
      (Sel.length * (2*m+2)) := by
  intro Sel
  induction Sel with
  | nil => intro s R cnt rev _ _ _; exact ⟨s, R, cnt, by simpa [pairRows, packets] using Leads.refl _⟩
  | cons x Sel ih =>
    intro s R cnt rev h1 h2 hR
    have hm : m ≤ R.length := by simp at hR; nlinarith
    have hc := (Leads.step (pc := .row s) (pc' := .coordinate s) (o := some x)
      (e := fun i => if i = .selectors then .pop else .keep)
      (B := mk R S Bw (x::Sel) W cnt) (B' := mk R S Bw Sel W cnt) (rev := rev)
      (by simp [table, mk]) (by funext r; cases r <;> simp [mk, Edit.apply]) rfl).trans
      (coord_loop s S Bw Sel W m R cnt _ h1 hm)
    obtain ⟨s', R', cnt', h⟩ := ih (!s) (R.drop m) (mvW s m cnt) _
      (by simp [mvW, h2]) (by simp [mvW, h1]) (by simp at hR ⊢; rw [Nat.succ_mul] at hR; omega)
    refine ⟨s', R', cnt', ?_⟩
    have := hc.trans h
    rw [show (x :: Sel).length * (2*m+2) = 1 + (2*m+1) + Sel.length * (2*m+2) by
      simp [Nat.succ_mul]; omega]
    simpa [pairRows, packets] using this

theorem row_halt (s : Bool) (R S Bw rev : Word) (W : ℕ) (cnt : Bool → Field → ℕ) (f : ℕ) :
    namedRun (f+1) (.row s) (mk R S Bw [] W cnt) rev = some rev.reverse :=
  run_halt (by simp [table, mk]) f

theorem pairRows_take (m : ℕ) : ∀ (sel R : Word) (k : ℕ), sel.length * m ≤ k →
    pairRows m sel (R.take k) = pairRows m sel R := by
  intro sel
  induction sel with
  | nil => intro R k _; rfl
  | cons x sel ih =>
    intro R k hk
    simp only [List.length_cons, Nat.succ_mul] at hk
    simp only [pairRows, List.take_take, List.drop_take]
    rw [ih (R.drop m) (k-m) (by omega), Nat.min_eq_left (by omega)]

theorem fits_level (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun k => budget k ≤ N) (Nat.zero_le N) (by simp [budget, items, width])

open TCS7167RowMachine in
theorem namedRun_correct (w : Word) :
    namedRun (polyBound 200 2 w.length) (.init 0) (fun r => if r = .raw then w else []) [] =
      some (formatInput w) := by
  rw [← formatByScan_eq]
  obtain ⟨c, hc⟩ : ∃ c, scanLength w.length = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, side w.length = s := ⟨_, rfl⟩
  have hdim := dimensions w.length
  rw [hc] at hdim
  have hfit := fits_level w.length
  have hnm : c.count + c.count * c.rowWidth ≤ w.length := by
    rw [hdim.1, hdim.2]; exact hfit
  have hmN : c.rowWidth ≤ w.length := by
    rw [hdim.2]; rw [hdim.1, hdim.2] at hnm
    rcases Nat.eq_zero_or_pos (level w.length) with h | h
    · simp [h, width, items]
    · have : 1 ≤ items (level w.length) := by unfold items; exact Nat.one_le_pow _ _ h
      nlinarith
  simp only [formatByScan, hc]
  generalize hn : c.count = n at hnm hmN ⊢
  generalize hm : c.rowWidth = m at hnm hmN ⊢
  obtain ⟨t1, ht1, hscan⟩ := scan_phase w w.length le_rfl
  have hend : scanCfg w w.length = (.scan s, mk [] w.reverse [] [] c.wait (cntOf s c), []) := by
    simp [scanCfg, hc, hs]
  rw [hend] at hscan
  have h1 : Leads (.scan s, mk [] w.reverse [] [] c.wait (cntOf s c), [])
      (.restore s, mk [] w.reverse [] [] c.wait (cntOf s c), []) 1 :=
    Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  have h2 := restore_loop s [] [] [] c.wait (cntOf s c) w.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := restore_done s w [] [] [] c.wait (cntOf s c)
  have h4 := header_loop s w [] [] [] c.wait m (cntOf s c) [] (by simp [cntOf, get, hm])
  have h5 := take_loop s [] [] (false :: (List.replicate m true ++ [])) c.wait n w []
    (mvW s m (cntOf s c)) (by simp [mvW, cntOf, get, hn]) (by omega)
  have h6 := restoreSel_loop s (w.drop n) [] (false :: (List.replicate m true ++ [])) c.wait
    (fun b g => if b = s ∧ g = .count then 0 else mvW s m (cntOf s c) b g)
    ((w.take n).reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_take,
    Nat.min_eq_left (show n ≤ w.length by omega)] at h6
  obtain ⟨s', R', cnt', h7⟩ := rows_loop m [] [] c.wait (w.take n) (!s) (w.drop n)
    (fun b g => if b = s ∧ g = .count then 0 else mvW s m (cntOf s c) b g)
    (false :: List.replicate m true)
    (by simp [mvW, cntOf, get, hm]) (by simp [mvW, cntOf, get, hm])
    (by simp; rw [Nat.min_eq_left (by omega)]; omega)
  simp only [List.append_nil] at h4 h5
  have hall := (((((((init_phase w).trans hscan).trans h1).trans h2).trans h3).trans h4).trans
    h5).trans h6 |>.trans h7
  have hT : 43 + t1 + 1 + w.length + 1 + (m+1) + (n+1) + (n+1) +
      (w.take n).length * (2*m+2) + 1 ≤ polyBound 200 2 w.length := by
    simp only [List.length_take, Nat.min_eq_left (show n ≤ w.length by omega), polyBound]
    nlinarith
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hT
  rw [hg, show ∀ x : ℕ, x + 1 + g = x + (g + 1) from fun x => by omega, hall, row_halt]
  congr 1
  rw [pairRows_take m (w.take n) (w.drop n) (n*m) (by simp; rw [Nat.min_eq_left (by omega)])]
  simp [encode]

end TCS7167Formatter

theorem solution : AtlasBitStacks.StackFP TCS7167Packing.formatInput :=
  TCS7167Formatter.formatter_of_clock 200 2 TCS7167Formatter.namedRun_correct
