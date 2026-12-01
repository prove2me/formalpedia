-- Prove2me | solution 1 for OAI.Fifths.Single.capped
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T20:28:08.173157+00:00
-- url     : https://prove2.me/submissions/5b518a13-8325-46d3-bd5c-1dd316b0f238

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Definitions.hex_ac.hex_35.Def_OneTapeSpace

namespace OAI

theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

end OAI

section
section
namespace OAI

/-!
Finite table machines for the result.  X is the public input alphabet (all
uses for machines as space bounds have finite types); J indexes a fixed
number of other read-only tapes, on a binary alphabet.  Each read-only tape
is endmarked and has one confined head.  Work tapes for the simulator and
accessor are two-way, with unit moves. Terminal output in a finite set
may be specified in the transition table (equivalently transition to the
associated halt state). TM transitions with writes write before moving.

Space convention is visited work cells (including the origin of each work
tape), weighted by bits/symbol in the fixed alphabets, excluding read-only
tapes. Since visited sets are intervals, we use a window certificate including
all head positions during the run.
-/

namespace Fifths



namespace Dir


theorem bounds (d : Dir) : -1 ≤ d.delta ∧ d.delta ≤ 1 := by
  cases d <;> simp
end Dir


namespace Mark
variable {A : Type}

@[simp] theorem see_zero (w : List A) : see w 0 = left := rfl
@[simp] theorem see_left (w : List A) (p) : see w p = left ↔ p = 0 := by
  cases p with
  | zero => simp
  | succ p => cases e : w[p]? <;> simp [see, e]

@[simp] theorem see_right (w : List A) (p) : see w p = right ↔ w.length < p := by
  cases p with
  | zero => simp
  | succ p =>
    by_cases h : p < w.length
    · simp [see, h, Nat.not_lt.mpr (Nat.succ_le_of_lt h)]
    · simp only [see, getElem?_neg w p h, true_iff]
      omega


end Mark


namespace Runs
variable {σ Y : Type} {f : σ → Y ⊕ σ} {P Q : σ → Prop} {s t : σ} {y : Y}
theorem mono (h : ∀ z, P z → Q z) (r : Runs f P s t y) : Runs f Q s t y := by
  induction r with
  | stop o e => exact .stop (h _ o) e
  | step o e r ih => exact .step (h _ o) e ih

theorem startOk (r : Runs f P s t y) : P s := by cases r <;> assumption
theorem endOk (r : Runs f P s t y) : P t := by induction r <;> assumption
end Runs





namespace Readers
variable {X J : Type}


@[simp] theorem stationary (r : Readers J) (i : Inputs X J) : r.walk i {} = r := rfl
end Readers



namespace Tape
variable {A : Type}
end Tape



attribute [instance] TM.finiteQ TM.tapes TM.symbols

namespace TM
variable {X J Y : Type} (M : TM X J Y)






theorem width_pos (k : M.K) : 0 < M.width k :=
  Nat.succ_le_iff.mp (le_max_left ..)

namespace Window
variable {M}


open BigOperators


theorem span_le (w : M.Window) (k : M.K) : w.l k + w.h k + 1 ≤ w.bits := calc
  _ ≤ (w.l k + w.h k + 1) * M.width k :=
    Nat.le_mul_of_pos_right _ (M.width_pos k)
  _ ≤ w.bits :=
    Finset.single_le_sum (f := fun k => (w.l k + w.h k + 1) * M.width k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
end Window


theorem Within.mono {M : TM X J Y} {i y S R} (r : M.Within i y S) (h : S ≤ R) :
    M.Within i y R := by
  obtain ⟨w, hw, g⟩ := r
  exact ⟨w, hw.trans h, g⟩

end TM

end Fifths

end OAI
end
end

section
section
namespace OAI

/-! The computation to be simulated. Coordinates on each source
are relative to its head's fixed origin, on two-sided tapes. Tags
may be correlated however one likes (same tape read, etc.).
Single alphabet, with no loss of different read-only components from
a fixed common alphabet. -/
namespace Fifths



attribute [instance] Single.states Single.symbols

namespace Single
variable {X : Type} (M : Single X)







theorem inches {t : ℕ} {q : ℤ} (h : Inside t q) (v : Dir) :
    Inside (t+1) (q+v.delta) := by
  have := v.bounds
  unfold Inside at *
  omega
theorem nearby (x : List X) (n : ℕ) :
    Inside n (M.atTime x n).tape.pos ∧ ∀ i, Inside n ((M.atTime x n).ro i) := by
  induction n with
  | zero =>
    simp [Inside,atTime,initial]
  | succ n ih =>
    rw [atTime]
    exact ⟨inches ih.1 _,fun i => inches (ih.2 i) _⟩
end Single
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths

/- pair on binary stacks. First component length `a.size`
costs exactly 2a.size+1 extra cells; does *not* double the second
component. Used also for encoding continuations. -/
namespace Bin

def val : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (val l)

theorem val_bits (n : ℕ) : val n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [val]
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, val, ih]

def esc (b : Bool) := [false, b]
def frame (l r : List Bool) : List Bool := l.flatMap esc ++ true :: r

@[simp] theorem frame_nil (r : List Bool) : frame [] r = true :: r := rfl
@[simp] theorem frame_cons (b : Bool) (l r : List Bool) :
    frame (b :: l) r = false :: b :: frame l r := by simp [frame,esc]

def pair (u v : ℕ) : ℕ := val (frame u.bits v.bits)

theorem frameLength (l r) : (frame l r).length = 2*l.length + 1 + r.length := by
  induction l with
  | nil => simp; omega
  | cons b l ih => simp [ih]; omega

private theorem bitTrue (n : ℕ) : Nat.bit true n ≠ 0 := by
  simp [Nat.bit]

theorem frameBits (l) (n : ℕ) :
    val (frame l n.bits) ≠ 0 ∧ (val (frame l n.bits)).bits = frame l n.bits := by
  induction l with
  | nil =>
    rw [frame_nil, val, val_bits]
    exact ⟨bitTrue _, Nat.bits_append_bit n true (fun _ => rfl)⟩
  | cons b l ih =>
    obtain ⟨a,c⟩ := ih
    rw [frame_cons,val,val]
    have h := Nat.bit_ne_zero b a
    refine ⟨Nat.bit_ne_zero _ h, ?_⟩
    rw [Nat.bits_append_bit _ _ (by tauto), Nat.bits_append_bit _ _ (by tauto), c]
@[simp] theorem pair_bits (a b) : (pair a b).bits = frame a.bits b.bits :=
  (frameBits a.bits b).2
theorem pair_ne_zero (a b) : pair a b ≠ 0 := (frameBits a.bits b).1
theorem pair_size (a b) : (pair a b).size = 2*a.size + 1 + b.size := by
  rw [← Nat.size_eq_bits_len, pair_bits, frameLength,Nat.size_eq_bits_len,
    Nat.size_eq_bits_len]

/-- Parse as a frame. Arbitrary result on malformed. -/
def unpack : List Bool → List Bool × List Bool
  | false :: b :: l =>
    let (a,c) := unpack l
    (b::a,c)
  | true :: l => ([],l)
  | _ => ([],[])

theorem unpack_frame (l r) : unpack (frame l r) = (l,r) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih,unpack]

def unpair (n : ℕ) : ℕ × ℕ :=
  let (l,r) := unpack n.bits
  (val l,val r)

@[simp] theorem unpair_pair (a b) : unpair (pair a b) = (a,b) := by
  simp [unpair,unpack_frame,val_bits]

@[simp] theorem pair_inj {a b a' b'} :
    pair a b = pair a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, ?_⟩
  · simpa using congrArg unpair h
  · rintro ⟨rfl,rfl⟩; rfl

theorem mul_size (n m : ℕ) : (n*m).size ≤ n.size + m.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self n)
    (Nat.le_of_lt (Nat.lt_size_self m)) (by positivity)
theorem add_size (n m : ℕ) : (n+m).size ≤ max n.size m.size + 1 := by
  have a : n < 2^(max n.size m.size) := Nat.size_le.mp (le_max_left n.size m.size)
  have b : m < 2^(max n.size m.size) := Nat.size_le.mp (le_max_right n.size m.size)
  rw [Nat.size_le, pow_add]
  omega
theorem succ_size (n : ℕ) : (n+1).size ≤ n.size + 1 := by
  by_cases h : n = 0
  · subst n; simp
  · have e : 1 ≤ n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    simpa [max_eq_left,e] using add_size n 1
theorem pow_size (n m : ℕ) : (n^m).size ≤ 1 + m*n.size := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    apply le_trans (mul_size _ _)
    simp [Nat.add_mul]
    omega
theorem size_le_self (n : ℕ) : n.size ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => have := succ_size n; omega

@[simp] theorem bits_nil (n : ℕ) : n.bits = [] ↔ n = 0 := by
  refine ⟨fun e => ?_, fun e => by simp [e]⟩
  rw [← val_bits n,e]; rfl
end Bin
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Uniform bounds pulled along index sets. Add 1 to the reference
function so that constant-size data and empty histories never require
a separate positivity premise. Used also with restrictions of runs to
sets of promise instances. -/

namespace Fifths

/-- `Scaled S f` = f is at most a constant multiple of S+1 at
every argument. -/
def Scaled {I : Type} (S f : I → ℕ) : Prop :=
  ∃ c : ℕ, ∀ i, f i ≤ c * (S i + 1)

/-- Bit length bound (all instances, same constant); not by itself a
computability assertion. -/
def Fits {I : Type} (S f : I → ℕ) : Prop :=
  Scaled S (fun i => (f i).size)

namespace Scaled
variable {I : Type} {S A f g : I → ℕ}

theorem pull (h : Scaled S f) {L : Type} (e : L → I) :
    Scaled (fun i => S (e i)) (fun i => f (e i)) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun i => h (e i)⟩

theorem of_le (h : Scaled S f) (l : ∀ i, g i ≤ f i) : Scaled S g := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun i => le_trans (l i) (h i)⟩

theorem congr (h : Scaled S f) (l : ∀ i, f i = g i) : Scaled S g :=
  h.of_le (fun i => (l i).symm.le)

theorem const (S : I → ℕ) (n : ℕ) : Scaled S (fun _ => n) :=
  ⟨n,fun _ => Nat.le_mul_of_pos_right _ (by omega)⟩

theorem refl (S : I → ℕ) : Scaled S S :=
  ⟨1,fun _ => by simp⟩

theorem add (h : Scaled S f) (l : Scaled S g) :
    Scaled S (fun i => f i + g i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,l⟩ := l
  exact ⟨c+d,fun i => by rw [add_mul]; exact add_le_add (h i) (l i)⟩

theorem mulConst (h : Scaled S f) (d : ℕ) :
    Scaled S (fun i => f i * d) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c*d,fun i => by simpa [mul_comm,mul_left_comm,mul_assoc] using
    (Nat.mul_le_mul_right d (h i))⟩

theorem mulFamily {T : I → ℕ} (h : Scaled S f) (l : Scaled T g) :
    Scaled (fun i => (S i + 1)*(T i + 1)) (fun i => f i * g i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,l⟩ := l
  refine ⟨c*d,fun i => ?_⟩
  calc
    _ ≤ (c*(S i + 1)) * (d*(T i+1)) := Nat.mul_le_mul (h i) (l i)
    _ = (c*d) * ((S i+1)*(T i+1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left (c*d) (Nat.le_succ _)

theorem trans (h : Scaled S f) (l : Scaled A S) : Scaled A f := by
  obtain ⟨d,l⟩ := l.add (Scaled.const A 1)
  obtain ⟨c,h⟩ := h
  exact ⟨c*d, fun i => by rw [mul_assoc]; exact le_trans (h i) (Nat.mul_le_mul_left c (l i))⟩
end Scaled

namespace Fits
variable {I : Type} {S A f g : I → ℕ}

theorem pull (h : Fits S f) {L : Type} (e : L → I) :
    Fits (fun i => S (e i)) (fun i => f (e i)) :=
  Scaled.pull h e

theorem mono (h : Fits S f) (l : ∀ i, g i ≤ f i) : Fits S g :=
  Scaled.of_le h (fun i => Nat.size_le_size (l i))

theorem congr (h : Fits S f) (l : ∀ i, f i = g i) : Fits S g :=
  h.mono (fun i => (l i).symm.le)
theorem const (S : I → ℕ) (n : ℕ) : Fits S (fun _ => n) :=
  Scaled.const S n.size

theorem of_scaled (h : Scaled S f) : Fits S f :=
  h.of_le (fun _i => Bin.size_le_self _)

theorem up (h : Fits S f) (l : Scaled A S) : Fits A f :=
  Scaled.trans h l

theorem add (h : Fits S f) (l : Fits S g) : Fits S (fun i => f i + g i) := by
  refine Scaled.of_le ((Scaled.add h l).add (Scaled.const S 1)) ?_
  intro i
  exact le_trans (Bin.add_size _ _) (Nat.add_le_add_right (max_le (by omega) (by omega)) 1)

theorem mul (h : Fits S f) (l : Fits S g) : Fits S (fun i => f i * g i) :=
  Scaled.of_le (Scaled.add h l) (fun _i => Bin.mul_size _ _)

theorem pow (f g : I → ℕ) (h : Scaled S (fun i => g i * (f i).size)) :
    Fits S (fun i => f i ^ g i) :=
  Scaled.of_le ((Scaled.const S 1).add h) (fun _i => Bin.pow_size _ _)

theorem pair (h : Fits S f) (l : Fits S g) : Fits S (fun i => Bin.pair (f i) (g i)) :=
  Scaled.of_le (((Scaled.add h h).add (Scaled.const S 1)).add l) (fun i => by
    show (Bin.pair _ _).size ≤ ((f i).size+(f i).size+1)+(g i).size
    rw [Bin.pair_size]; omega)

end Fits

end Fifths

end OAI
end
end

section
section
namespace OAI

/-! A finite-control intermediate machine with a fixed number of stacks.
Stack alphabet binary, top at the start of the lists. We bound lengths
per stack; the fixed number of stacks makes this sufficient. -/
namespace Fifths

inductive StOp
  | keep | push (b : Bool) | pop
  deriving Fintype

namespace StOp
/-- Popping empty is allowed and does nothing. -/
def apply : StOp → List Bool → List Bool
  | keep, l => l
  | push b, l => b :: l
  | pop, l => l.tail
end StOp

structure Store (J K : Type) where
  ro : Readers J
  st : K → List Bool

structure StChange (J K : Type) where
  advance : Advances J
  ops : K → StOp

structure SAction (Q J K : Type) extends StChange J K where
  next : Q

namespace StChange
variable {J K : Type}
def none : StChange J K :=
  ⟨{}, fun _ => .keep⟩
end StChange

namespace SAction
variable {Q J K : Type}
def withState (c : StChange J K) (q : Q) : SAction Q J K := ⟨c, q⟩
def none (q : Q) : SAction Q J K := ⟨.none, q⟩
end SAction

namespace Store
variable {X J K : Type}

def init (d : K → List Bool := fun _ => []) : Store J K :=
  ⟨.home, d⟩

def see (s : Store J K) (k : K) : Option Bool :=
  (s.st k).head?

def perform (s : Store J K) (i : Inputs X J) (m : StChange J K) : Store J K :=
  ⟨s.ro.walk i m.advance, fun k => (m.ops k).apply (s.st k)⟩

@[simp] theorem stationary (s : Store J K) (i : Inputs X J) :
    s.perform i .none = s := rfl

def ok (s : Store J K) (B : ℕ) : Prop := ∀ k, (s.st k).length ≤ B

theorem ok.mono {s : Store J K} {B C} (r : s.ok B) (h : B ≤ C) : s.ok C :=
  fun k => le_trans (r k) h
end Store

/-- Usage as bounded computations will have X,J,K and Y finite. -/
structure SM (X J K Y : Type) where
  Q : Type
  [finiteQ : Finite Q]
  start : Q
  table : Q → Reads X J → (K → Option Bool) → Y ⊕ SAction Q J K
attribute [instance] SM.finiteQ

namespace SM
variable {X J K Y : Type} (M : SM X J K Y)

abbrev Cfg := M.Q × Store J K

def step (i : Inputs X J) (w : M.Cfg) : Y ⊕ M.Cfg :=
  match M.table w.1 (w.2.ro.see i) w.2.see with
  | Sum.inl y => .inl y
  | Sum.inr a => .inr (a.next, w.2.perform i a.toStChange)

/-- Auxiliary runs at any program counter. -/
abbrev Run (i : Inputs X J) (B : ℕ) : M.Cfg → M.Cfg → Y → Prop :=
  Runs (M.step i) (fun w => w.2.ok B)

def Exec (i : Inputs X J) (B : ℕ) (s t : Store J K) (y : Y) : Prop :=
  ∃ q, M.Run i B (M.start, s) (q, t) y

namespace Exec
variable {M} {i B} {s t : Store J K} {y : Y}
theorem startOk (e : M.Exec i B s t y) : s.ok B := by
  obtain ⟨q, e⟩ := e
  exact e.startOk

theorem endOk (e : M.Exec i B s t y) : t.ok B := by
  obtain ⟨q, e⟩ := e
  exact e.endOk

theorem mono {B'} (e : M.Exec i B s t y) (h : B ≤ B') : M.Exec i B' s t y := by
  obtain ⟨q, e⟩ := e
  exact ⟨q, e.mono fun _ a => a.mono h⟩

end Exec
end SM
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Sequencing elementary stack computations. -/
namespace Fifths.SM
variable {X J K Y Z : Type}

def peek (f : Reads X J → (K → Option Bool) → Y) : SM X J K Y where
  Q := Unit
  start := ()
  table := fun _ reads top => .inl (f reads top)

def pure (y : Y) : SM X J K Y := peek (fun _ _ => y)

theorem exec_peek {f : Reads X J → (K → Option Bool) → Y}
    {i : Inputs X J} {s : Store J K} {B} (o : s.ok B) :
    (peek f).Exec i B s s (f (s.ro.see i) s.see) :=
  ⟨(), .stop o rfl⟩

theorem exec_pure {y : Y} {i : Inputs X J} {s : Store J K} {B} (o : s.ok B) :
    (pure y).Exec i B s s y := exec_peek o

/-- Read, carry out one stack/head transition, and return a label. -/
def act [Finite Y] (f : Reads X J → (K → Option Bool) → Y × StChange J K) :
    SM X J K Y where
  Q := Option Y
  start := none
  table := fun q reads top =>
    match q with
    | some y => .inl y
    | none =>
      let (y, c) := f reads top
      .inr (.withState c (some y))

theorem exec_act [Finite Y] {f : Reads X J → (K → Option Bool) → Y × StChange J K}
    {i : Inputs X J} {s : Store J K} {B y c} (e : f (s.ro.see i) s.see = (y,c))
    (o : s.ok B) (o' : (s.perform i c).ok B) :
    (act f).Exec i B s (s.perform i c) y := by
  refine ⟨some y, .step (s' := (some y, s.perform i c)) o ?_ (.stop o' rfl)⟩
  simp [step, act, e, SAction.withState]

def change (m : StChange J K) : SM X J K Unit := act fun _ _ => ((), m)

theorem exec_change {i : Inputs X J} {s : Store J K} {B} (m : StChange J K)
    (o : s.ok B) (o' : (s.perform i m).ok B) :
    (change m).Exec i B s (s.perform i m) () :=
  exec_act rfl o o'

section Bind
variable [Finite Y] (M : SM X J K Y) (N : Y → SM X J K Z)

def bind : SM X J K Z where
  Q := M.Q ⊕ (Σ y : Y, (N y).Q)
  start := .inl M.start
  table := fun q r t =>
    match q with
    | .inl q =>
      match M.table q r t with
      | .inl y => .inr (.none (.inr ⟨y, (N y).start⟩))
      | .inr c => .inr (.withState c.toStChange (.inl c.next))
    | .inr ⟨y, q⟩ =>
      match (N y).table q r t with
      | .inl z => .inl z
      | .inr c => .inr (.withState c.toStChange (.inr ⟨y,c.next⟩))

def bindFst (s : M.Cfg) : (M.bind N).Cfg := (Sum.inl s.1, s.2)
def bindSnd (y : Y) (s : (N y).Cfg) : (M.bind N).Cfg :=
  (Sum.inr (Sigma.mk y s.1), s.2)

theorem bind_stepFst (i : Inputs X J) (s : M.Cfg) :
    (M.bind N).step i (M.bindFst N s) =
      match M.step i s with
      | Sum.inl y => Sum.inr (M.bindSnd N y ((N y).start, s.2))
      | Sum.inr w => Sum.inr (M.bindFst N w) := by
  dsimp only [step, bind, bindFst, bindSnd]
  cases M.table s.1 (s.2.ro.see i) s.2.see <;> rfl

theorem bind_stepSnd (i : Inputs X J) (y : Y) (s : (N y).Cfg) :
    (M.bind N).step i (M.bindSnd N y s) =
      match (N y).step i s with
      | Sum.inl z => Sum.inl z
      | Sum.inr w => Sum.inr (M.bindSnd N y w) := by
  dsimp only [step, bind, bindSnd]
  cases (N y).table s.1 (s.2.ro.see i) s.2.see <;> rfl

theorem run_bindSnd {y : Y} {i : Inputs X J} {s t : (N y).Cfg} {B z}
    (e : (N y).Run i B s t z) :
    (M.bind N).Run i B (M.bindSnd N y s) (M.bindSnd N y t) z := by
  induction e with
  | stop o e => exact .stop o (by rw [bind_stepSnd, e])
  | step o e _ ih => exact .step o (by rw [bind_stepSnd, e]) ih

theorem run_bind {i : Inputs X J} {s t : M.Cfg} {B y z}
    (e : M.Run i B s t y) {u : (N y).Cfg}
    (e' : (N y).Run i B ((N y).start, t.2) u z) :
    (M.bind N).Run i B (M.bindFst N s) (M.bindSnd N y u) z := by
  induction e with
  | stop o e =>
    exact .step o (by rw [bind_stepFst, e]) (M.run_bindSnd N e')
  | step o e _ ih =>
    exact .step o (by rw [bind_stepFst, e]) (ih e')

theorem exec_bind {i : Inputs X J} {s t u : Store J K} {B y z}
    (e : M.Exec i B s t y) (e' : (N y).Exec i B t u z) :
    (M.bind N).Exec i B s u z := by
  obtain ⟨_, e⟩ := e
  obtain ⟨_, e'⟩ := e'
  exact ⟨_, M.run_bind N e e'⟩
end Bind

def seq (M : SM X J K Unit) (N : SM X J K Y) : SM X J K Y := M.bind fun _ => N
theorem exec_seq {i : Inputs X J} {s t u : Store J K} {B y}
    {M : SM X J K Unit} {N : SM X J K Y}
    (e : M.Exec i B s t ()) (e' : N.Exec i B t u y) :
    (M.seq N).Exec i B s u y :=
  M.exec_bind _ e e'

section Loop
variable (M : SM X J K (Option Y))
def loop : SM X J K Y where
  Q := M.Q
  start := M.start
  table := fun q r t =>
    match M.table q r t with
    | .inl none => .inr (.none M.start)
    | .inl (some y) => .inl y
    | .inr c => .inr c

/-- "Continue" label splices in a silent start move. -/
theorem loop_step (i : Inputs X J) (s : M.Cfg) :
    M.loop.step i s =
      match M.step i s with
      | Sum.inl none => Sum.inr (M.start, s.2)
      | Sum.inl (some y) => Sum.inl y
      | Sum.inr w => Sum.inr w := by
  dsimp only [loop, step]
  cases e : M.table s.1 (s.2.ro.see i) s.2.see with
  | inl v => cases v <;> rfl
  | inr w => rfl

-- Keep the label general through induction
theorem run_loop {i : Inputs X J} {s t w : M.Cfg} {B y v}
    (next : match v with
      | none => M.loop.Run i B (M.start, t.2) w y
      | some y' => y = y' ∧ t = w)
    (e : M.Run i B s t v) :
    M.loop.Run i B s w y := by
  induction e with
  | @stop t a o e =>
    cases a with
    | none => exact .step o (by rw [loop_step, e]) next
    | some a =>
      obtain ⟨rfl, rfl⟩ := (show y = a ∧ t = w from next)
      exact .stop o (by rw [loop_step, e])
  | step o e _ ih =>
    exact .step o (by rw [loop_step, e]) (ih next)

theorem loop_stop {i : Inputs X J} {s t : Store J K} {B y}
    (e : M.Exec i B s t (some y)) : M.loop.Exec i B s t y := by
  obtain ⟨q, e⟩ := e
  exact ⟨q, M.run_loop (v := some y) (And.intro rfl rfl) e⟩

theorem loop_continue {i : Inputs X J} {s t u : Store J K} {B y}
    (e : M.Exec i B s t none)
    (r : M.loop.Exec i B t u y) : M.loop.Exec i B s u y := by
  obtain ⟨q, e⟩ := e
  obtain ⟨v, r⟩ := r
  exact ⟨v, M.run_loop (t := (q, t)) (v := none) r e⟩
end Loop
end Fifths.SM

end OAI
end
end

section
section
namespace OAI

/-! Some elementary SM programs and their space bounds. We move by
popping into empty scratch stacks or onto stacks already in use; as
long as the end stacks of such a drain fit, the intermediate writes fit.
All lemmas here bound maximum height, not time. -/
namespace Fifths
variable {X J K : Type}

namespace Store
@[ext] theorem ext' {s t : Store J K} (r : s.ro = t.ro) (a : ∀ k, s.st k = t.st k) :
    s = t := by cases s; cases t; congr; exact funext a

def atX (s : Store J K) (p : ℕ) : Store J K :=
  ⟨{s.ro with px := p}, s.st⟩

def pre (s : Store J K) (dest : K → Bool) (l : List Bool) : Store J K :=
  ⟨s.ro, fun k => if dest k then l ++ s.st k else s.st k⟩

@[simp] theorem pre_nil (s : Store J K) (d : K → Bool) :
    s.pre d [] = s := by
  refine ext' rfl ?_; simp [pre]
@[simp] theorem pre_pre (s : Store J K) (d : K → Bool) (l m) :
    (s.pre d l).pre d m = s.pre d (m ++ l) := by
  refine ext' rfl ?_; intro k; cases e : d k <;> simp [pre,e]

section
variable [DecidableEq K]

def set (s : Store J K) (k : K) (l : List Bool) : Store J K :=
  ⟨s.ro, Function.update s.st k l⟩

@[simp] theorem set_ro (s : Store J K) (k l) : (s.set k l).ro = s.ro := rfl
@[simp] theorem set_same (s : Store J K) (k l) : (s.set k l).st k = l := by simp [set]
@[simp] theorem set_other (s : Store J K) {k y} (l) (h : y ≠ k) :
    (s.set k l).st y = s.st y := by simp [set,h]

@[simp] theorem set_set (s : Store J K) (k l m) : (s.set k l).set k m = s.set k m := by
  refine ext' rfl ?_; intro y; by_cases h : y = k <;> simp [h]
@[simp] theorem set_self (s : Store J K) (k) : s.set k (s.st k) = s := by simp [set]
theorem set_swap (s : Store J K) {k y} (h : y ≠ k) (l m) :
    (s.set k l).set y m = (s.set y m).set k l := by
  refine ext' rfl ?_
  intro z
  by_cases a : z = k
  · subst z; simp [Ne.symm h]
  by_cases b : z = y
  · subst z; simp [h]
  simp [a,b]

theorem set_ok {s : Store J K} {k l B} (o : s.ok B) (p : l.length ≤ B) :
    (s.set k l).ok B := by
  intro y
  by_cases h : y = k
  · simpa [h] using p
  · simpa [h] using o y

def drained (s : Store J K) (k : K) (d : K → Bool) (code : Bool → List Bool) :
    Store J K :=
  (s.set k []).pre d ((s.st k).reverse.flatMap code)

end
end Store

namespace SM
section Simple
variable [DecidableEq K]

def editOne (k : K) (a : StOp) : StChange J K :=
  ⟨{}, Function.update (fun _ => .keep) k a⟩

theorem perform_one (s : Store J K) (i : Inputs X J) (k : K) (a : StOp) :
    s.perform i (editOne k a) = s.set k (a.apply (s.st k)) := by
  refine Store.ext' rfl ?_; intro y
  by_cases h : y = k
  · subst y; simp [Store.perform,editOne]
  · simp [Store.perform,editOne,h,StOp.apply]

/-- Destructively peek (return none on empty). -/
def pop (k : K) : SM X J K (Option Bool) :=
  act (fun _ t => (t k, editOne k .pop))

theorem exec_pop {i : Inputs X J} {s : Store J K} {B} (k : K)
    (o : s.ok B) : (pop k).Exec i B s (s.set k (s.st k).tail) (s.st k).head? := by
  rw [show s.set k (s.st k).tail = s.perform i (editOne k .pop) from
    (perform_one s i k .pop).symm]
  refine exec_act rfl o ?_
  rw [perform_one]
  apply Store.set_ok o
  specialize o k
  cases e : s.st k with
  | nil => simp [StOp.apply]
  | cons a b => simp [e] at o; simp [StOp.apply]; omega

end Simple

/-- Push a fixed (top-first) string onto each selected stack. -/
def racks (d : K → Bool) (b : Bool) : StChange J K :=
  ⟨{}, fun k => if d k then .push b else .keep⟩

theorem racks_perform (s : Store J K) (i : Inputs X J) (d) (b) :
    s.perform i (racks d b) = s.pre d [b] := by
  refine Store.ext' rfl ?_; intro k; cases e : d k <;>
    simp [Store.perform, racks, StOp.apply, e, Store.pre]

def broadcast (d : K → Bool) : List Bool → SM X J K Unit
  | [] => pure ()
  | b :: l => (broadcast d l).seq (change (racks d b))

theorem exec_broadcast {i : Inputs X J} {s : Store J K} {B}
    (d : K → Bool) (l : List Bool)
    (o : s.ok B) (p : (s.pre d l).ok B) :
    (broadcast d l).Exec i B s (s.pre d l) () := by
  induction l with
  | nil => simpa [broadcast] using exec_pure (i := i) (y := ()) o
  | cons b l ih =>
    have h : (s.pre d l).ok B := by
      intro k; specialize p k
      cases e : d k
      · simpa [Store.pre,e] using p
      · simp [Store.pre,e] at *; omega
    have t : (s.pre d l).perform i (racks d b) = s.pre d (b :: l) := by
      simp [racks_perform]
    exact exec_seq (ih h)
      (t ▸ exec_change (racks d b) h (show ((s.pre d l).perform i (racks d b)).ok B from
        t.symm ▸ p))
section
variable [DecidableEq K]

def onto (k : K) : K → Bool := fun y => decide (y = k)

theorem pre_onto (s : Store J K) (k l) : s.pre (onto k) l = s.set k (l ++ s.st k) := by
  refine Store.ext' rfl ?_; intro y
  by_cases h : y = k <;> simp [Store.pre,h,onto]

def prepend (k : K) (l : List Bool) : SM X J K Unit := broadcast (onto k) l
theorem exec_prepend {i : Inputs X J} {s : Store J K} {B} (k : K) (l : List Bool)
    (o : s.ok B) (p : (l ++ s.st k).length ≤ B) :
    (prepend k l).Exec i B s (s.set k (l ++ s.st k)) () := by
  rw [← pre_onto]
  refine exec_broadcast _ _ o ?_
  rw [pre_onto]; exact Store.set_ok o p

/-- All symbols of one source stack flow to a number of destinations
(possibly zero), with each popped bit mapped to its own fixed code. -/
def drainBody (k : K) (d : K → Bool) (code : Bool → List Bool) :
    SM X J K (Option Unit) :=
  (pop k).bind fun
    | none => pure (some ())
    | some b => (broadcast d (code b)).seq (pure none)

def drain (k : K) (d : K → Bool) (code : Bool → List Bool) :
    SM X J K Unit :=
  (drainBody k d code).loop

theorem exec_drain {i : Inputs X J} {s : Store J K} {B}
    (k : K) (d : K → Bool) (code : Bool → List Bool) (dk : d k = false)
    (o : s.ok B) (p : (s.drained k d code).ok B) :
    (drain k d code).Exec i B s (s.drained k d code) () := by
  generalize h : s.st k = l
  induction l generalizing s with
  | nil =>
    have e₁ : (pop k).Exec i B s s none := by
      have e := exec_pop (i := i) k (s := s) o
      have g : s.set k [] = s := by rw [← h]; simp
      simpa [h,g] using e
    have e₂ : (drainBody k d code).Exec i B s s (some ()) := by
      unfold drainBody
      refine exec_bind _ _ e₁ ?_
      exact exec_pure o
    have r : s.drained k d code = s := by
      simp only [Store.drained,h,List.reverse_nil,List.flatMap_nil,Store.pre_nil]
      rw [← h]; simp
    rw [r]
    exact loop_stop _ e₂
  | cons b l ih =>
    let t := s.set k l
    have ot : t.ok B := by
      apply Store.set_ok o
      specialize o k
      simp [h] at o; omega
    let u := t.pre d (code b)
    have hu : u.st k = l := by simp [u,t,Store.pre,dk]
    have r : u.drained k d code = s.drained k d code := by
      simp only [Store.drained,h,hu]
      refine Store.ext' rfl ?_
      intro y
      by_cases hy : y = k
      · subst y; simp [Store.pre, dk]
      · cases e : d y <;> simp [Store.pre,hy,e,u,t]
    have ou : u.ok B := by
      rw [← r] at p
      intro y
      by_cases hy : y = k
      · subst y; simpa [hu,t] using ot k
      · specialize p y
        cases e : d y
        · simpa [Store.drained,Store.pre,e,hy] using p
        · simp [Store.drained,Store.pre,e,hy] at p; omega
    have e₁ : (pop k).Exec i B s t (some b) := by
      simpa [t,h] using exec_pop (i := i) k o
    have e₂ : (drainBody k d code).Exec i B s u none := by
      unfold drainBody
      refine exec_bind _ _ e₁ ?_
      exact exec_seq (exec_broadcast _ _ ot ou) (exec_pure ou)
    rw [← r]
    exact loop_continue _ e₂ (ih ou (r.symm ▸ p) hu)

def clear (k : K) : SM X J K Unit := drain k (fun _ => false) (fun _ => [])

theorem exec_clear {i : Inputs X J} {s : Store J K} {B} (k : K) (o : s.ok B) :
    (clear k).Exec i B s (s.set k []) () := by
  have h : s.drained k (fun _ => false) (fun _ => []) = s.set k [] := by
    refine Store.ext' rfl ?_; simp [Store.drained, Store.pre]
  rw [← h]
  exact exec_drain k _ _ rfl o (h.symm ▸ Store.set_ok o (by simp))

def spill (k y : K) : SM X J K Unit := drain k (onto y) (fun b => [b])
theorem exec_spill {i : Inputs X J} {s : Store J K} {B} (k y : K) (h : k ≠ y)
    (o : s.ok B) (p : (s.st k).length + (s.st y).length ≤ B) :
    (spill k y).Exec i B s ((s.set k []).set y ((s.st k).reverse ++ s.st y)) () := by
  have r : s.drained k (onto y) (fun b => [b]) =
      (s.set k []).set y ((s.st k).reverse ++ s.st y) := by
    simp [Store.drained,pre_onto,h.symm]
  rw [← r]
  refine exec_drain k _ _ (by simp [onto,h]) o ?_
  rw [r]
  apply Store.set_ok (Store.set_ok o (by simp))
  simpa using p
end

/-- Rewind only the public head. Does not need a position counter. -/
def rewind : SM X J K Unit :=
  (act (fun r _ =>
    match r.sx with
    | .left => (some (), .none)
    | _ => (none, (⟨{dx := .L}, fun _ => .keep⟩)))).loop

theorem exec_rewind {i : Inputs X J} {s : Store J K} {B} (o : s.ok B) :
    rewind.Exec i B s (s.atX 0) () := by
  let a (r : Reads X J) (_ : K → Option Bool) : Option Unit × StChange J K :=
    match r.sx with
    | .left => (some (), .none)
    | _ => (none, ⟨{dx := .L}, fun _ => .keep⟩)
  change (act a).loop.Exec _ _ _ _ _
  generalize h : s.ro.px = p
  induction p generalizing s with
  | zero =>
    have g : (s.ro.see i).sx = .left := by simp [Readers.see,h]
    have e : s.atX 0 = s := by rw [← h]; rfl
    rw [e]
    exact loop_stop _ (show (act a).Exec i B s s (some ()) from
      exec_act (c := .none) (by simp [a,g]) o o)
  | succ p ih =>
    have g : (s.ro.see i).sx ≠ .left := by simp [Readers.see,h]
    let c : StChange J K := ⟨{dx := .L}, fun _ => .keep⟩
    have e : a (s.ro.see i) s.see = (none,c) := by
      cases e : (s.ro.see i).sx with
      | left => contradiction
      | right => simp [a,e,c]
      | sym => simp [a,e,c]
    have r : s.perform i c = s.atX p := by
      simp [Store.perform,c,Readers.walk, Mark.walk,h,Store.atX,StOp.apply]
    have t : (s.atX p).ok B := o
    exact loop_continue _ (show (act a).Exec i B s (s.atX p) none from
      r ▸ exec_act e o (r.symm ▸ t))
      (ih t rfl)
end SM
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Renamings / framing extra stacks, and presence of extra RO arguments. -/

namespace Fifths
variable {X J K L Y : Type}
namespace StChange
noncomputable def pad (e : K ↪ L) (s : StChange J K) : StChange J L :=
  ⟨s.advance, Function.extend e s.ops (fun _ => .keep)⟩
end StChange

namespace Store
noncomputable def pad (e : K ↪ L) (d : L → List Bool) (s : Store J K) : Store J L :=
  ⟨s.ro, Function.extend e s.st d⟩

@[simp] theorem pad_st (e : K ↪ L) (d) (s : Store J K) (k) :
    (s.pad e d).st (e k) = s.st k :=
  e.injective.extend_apply ..
theorem pad_st' (e : K ↪ L) (d) (s : Store J K) (l)
    (h : ¬∃ k, e k = l) : (s.pad e d).st l = d l :=
  Function.extend_apply' _ _ _ h

theorem pad_perform (e : K ↪ L) (d) (s : Store J K) (i : Inputs X J)
    (m : StChange J K) :
    (s.pad e d).perform i (m.pad e) = (s.perform i m).pad e d := by
  classical
  dsimp only [pad, perform, StChange.pad]
  congr 1
  funext l
  by_cases h : ∃ k, e k = l
  · obtain ⟨k,rfl⟩ := h
    rw [e.injective.extend_apply, e.injective.extend_apply, e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    rfl
theorem pad_ok {e : K ↪ L} {d} {s : Store J K} {B} (o : s.ok B)
    (p : ∀ l : L, (d l).length ≤ B) : (s.pad e d).ok B := by
  classical
  intro l
  by_cases h : ∃ k, e k = l
  · obtain ⟨k,rfl⟩ := h
    rw [pad_st]; exact o k
  · rw [pad_st' _ _ _ _ h]; exact p l
end Store

namespace SM
section Pads
variable (M : SM X J K Y) (e : K ↪ L)

noncomputable def pad : SM X J L Y where
  Q := M.Q
  start := M.start
  table := fun q r t =>
    match M.table q r (t ∘ e) with
    | .inl y => .inl y
    | .inr c => .inr (.withState (c.toStChange.pad e) c.next)

noncomputable def padCfg (d : L → List Bool) (w : M.Cfg) : (M.pad e).Cfg :=
  (w.1, w.2.pad e d)

theorem pad_step (i : Inputs X J) (w : M.Cfg) (d : L → List Bool) :
    (M.pad e).step i (M.padCfg e d w) =
      match M.step i w with
      | Sum.inl y => Sum.inl y
      | Sum.inr s => Sum.inr (M.padCfg e d s) := by
  dsimp only [step, padCfg, pad]
  have a : (w.2.pad e d).ro = w.2.ro := rfl
  have b : (w.2.pad e d).see ∘ e = w.2.see := by
    funext k; simp [Store.see]
  rw [a,b]
  cases M.table w.1 (w.2.ro.see i) w.2.see with
  | inl => rfl
  | inr => simp only [SAction.withState, Store.pad_perform]

theorem pad_run {d : L → List Bool} {i : Inputs X J} {s t : M.Cfg} {B y}
    (r : M.Run i B s t y) (p : ∀ l : L, (d l).length ≤ B) :
    (M.pad e).Run i B (M.padCfg e d s) (M.padCfg e d t) y := by
  induction r with
  | stop o a => exact .stop (Store.pad_ok o p) (by rw [pad_step, a])
  | step o a _ ih => exact .step (Store.pad_ok o p) (by rw [pad_step, a]) ih

theorem pad_exec {d : L → List Bool} {i : Inputs X J} {s t : Store J K} {B y}
    (r : M.Exec i B s t y) (p : ∀ l : L, (d l).length ≤ B) :
    (M.pad e).Exec i B (s.pad e d) (t.pad e d) y := by
  obtain ⟨q,r⟩ := r
  exact ⟨q, M.pad_run e r p⟩
end Pads

section Args
variable (M : SM X Empty K Y)

/-- Preserve a program that never reads any arg tapes. -/
def withArgs (J : Type) : SM X J K Y where
  Q := M.Q
  start := M.start
  table := fun q r t =>
    match M.table q ⟨r.sx, Empty.elim⟩ t with
    | .inl y => .inl y
    | .inr c => .inr (.withState ⟨{dx := c.advance.dx}, c.ops⟩ c.next)

def storeArgs {J : Type} (p : J → ℕ) (s : Store Empty K) : Store J K :=
  ⟨⟨s.ro.px,p⟩, s.st⟩

def argsCfg {J : Type} (p : J → ℕ) (s : M.Cfg) : (M.withArgs J).Cfg :=
  (s.1, storeArgs p s.2)

theorem args_step (i : Inputs X J) (w : M.Cfg) (p : J → ℕ) :
    (M.withArgs J).step i (M.argsCfg p w) =
      match M.step ⟨i.publicWord, Empty.elim⟩ w with
      | Sum.inl y => Sum.inl y
      | Sum.inr s => Sum.inr (M.argsCfg p s) := by
  dsimp only [step, argsCfg, withArgs]
  have a :
      (Reads.mk ((storeArgs p w.2).ro.see i).sx Empty.elim : Reads X Empty) =
        w.2.ro.see ⟨i.publicWord, Empty.elim⟩ := by
    dsimp only [Readers.see, storeArgs]
    congr
    exact Subsingleton.elim _ _
  rw [a, show (storeArgs p w.2).see = w.2.see from rfl]
  cases M.table w.1 (w.2.ro.see ⟨i.publicWord, Empty.elim⟩) w.2.see <;> rfl

theorem args_exec {i : Inputs X J} {s t : Store Empty K} {B y}
    (p : J → ℕ) (r : M.Exec ⟨i.publicWord, Empty.elim⟩ B s t y) :
    (M.withArgs J).Exec i B (storeArgs p s) (storeArgs p t) y := by
  have h : ∀ y v w, M.Run ⟨i.publicWord, Empty.elim⟩ B v w y →
      (M.withArgs J).Run i B (M.argsCfg p v) (M.argsCfg p w) y := by
    intro y v w r
    induction r with
    | stop o a => exact .stop o (by rw [args_step, a])
    | step o a _ ih => exact .step o (by rw [args_step, a]) ih
  obtain ⟨q,r⟩ := r
  exact ⟨q, h _ _ _ r⟩
end Args
end SM
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Port-wise contracts on uniform families of invocations.
Hidden stacks are also binary; they start and finish empty.
-/

namespace Fifths

namespace Store
variable {L K J : Type}

def extra (K : Type) (s : Store J L) : Store J (L ⊕ K) :=
  ⟨s.ro, Sum.elim s.st (fun _ => [])⟩

@[simp] theorem ok_extra {s : Store J L} {B} : (s.extra K).ok B ↔ s.ok B :=
  ⟨fun o k => o (.inl k), fun o k => match k with
    | .inl k => o k
    | .inr _ => Nat.zero_le _⟩

/-- Conditions for identifying a padded port file. -/
theorem pad_eq (e : K ↪ L) (d : L → List Bool)
    {s : Store J K} {t : Store J L}
    (h : s.ro = t.ro)
    (g : ∀ k, s.st k = t.st (e k))
    (o : ∀ y, (¬ ∃ k, e k = y) → d y = t.st y) :
    s.pad e d = t := by
  classical
  refine Store.ext' h ?_
  intro y
  by_cases hy : ∃ k, e k = y
  · obtain ⟨k,rfl⟩ := hy
    rw [Store.pad_st,g]
  · rw [Store.pad_st' _ _ _ _ hy, o y hy]

end Store

namespace SM
open Function
variable {X J K L U Y : Type}

/-- Enlarge a machine's collection of hidden stacks. -/
noncomputable def more (e : K ↪ U) (M : SM X J (L ⊕ K) Y) : SM X J (L ⊕ U) Y :=
  M.pad ((Embedding.refl L).sumMap e)

theorem exec_more (e : K ↪ U) {M : SM X J (L ⊕ K) Y} {i B y} {s t : Store J L}
    (r : M.Exec i B (s.extra K) (t.extra K) y) :
    (M.more e).Exec i B (s.extra U) (t.extra U) y := by
  classical
  have p (v : Store J L) :
      (v.extra K).pad ((Embedding.refl L).sumMap e) (fun _ => []) = v.extra U := by
    apply Store.pad_eq
    · rfl
    · rintro (l|k) <;> rfl
    · rintro (l|u) h
      · exact (h ⟨.inl l, rfl⟩).elim
      · rfl
  unfold more
  rw [← p s, ← p t]
  exact M.pad_exec _ r (fun _ => Nat.zero_le _)
end SM

/-- Uniform relation on port stacks. Context X,J,L,Y are finite
in uses that witness computation in the main theorem. -/
def Works {X J I L Y : Type} (x : I → Inputs X J) (S : I → ℕ)
    (a b : I → Store J L) (y : I → Y) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (M : SM X J (L ⊕ K) Y) (c : ℕ),
    ∀ i, M.Exec (x i) (c*(S i+1)) ((a i).extra K) ((b i).extra K) (y i)

/-- Space for the contents of the port file itself (not input positions). -/
def FitsStore {I J L : Type} (S : I → ℕ) (s : I → Store J L) : Prop :=
  ∃ c, ∀ i, (s i).ok (c*(S i+1))

namespace Works
variable {X J I L Y : Type} {x : I → Inputs X J}
  {S A : I → ℕ} {a b : I → Store J L} {y : I → Y}
open Function

theorem source (r : Works x S a b y) : FitsStore S a := by
  obtain ⟨K,h,M,c,r⟩ := r
  exact ⟨c,fun i => Store.ok_extra.mp (r i).startOk⟩

theorem target (r : Works x S a b y) : FitsStore S b := by
  obtain ⟨K,h,M,c,r⟩ := r
  exact ⟨c,fun i => Store.ok_extra.mp (r i).endOk⟩

theorem pull (r : Works x S a b y) {D : Type} (f : D → I) :
    Works (fun i => x (f i)) (fun i => S (f i)) (fun i => a (f i))
      (fun i => b (f i)) (fun i => y (f i)) := by
  obtain ⟨K,h,M,c,r⟩ := r
  exact ⟨K,h,M,c,fun i => r (f i)⟩

theorem direct (M : SM X J L Y) (c : ℕ)
    (r : ∀ i, M.Exec (x i) (c*(S i+1)) (a i) (b i) (y i)) :
    Works x S a b y := by
  classical
  let e : L ↪ L ⊕ Empty := Embedding.inl
  refine ⟨Empty,inferInstance,M.pad e,c,fun i => ?_⟩
  have h (u : Store J L) : u.pad e (fun _ => []) = u.extra Empty := by
    apply Store.pad_eq
    · rfl
    · intro l; rfl
    · rintro (l | l) g
      · exact (g ⟨l,rfl⟩).elim
      · cases l
  rw [← h, ← h]
  exact M.pad_exec e (r i) (fun _ => Nat.zero_le _)

theorem addPorts {U : Type} (r : Works x S a b y) (e : L ↪ U)
    (v w : I → Store J U) (p : FitsStore S v)
    (p₁ : ∀ i, (a i).ro = (v i).ro)
    (p₂ : ∀ i, (b i).ro = (w i).ro)
    (q₁ : ∀ i k, (a i).st k = (v i).st (e k))
    (q₂ : ∀ i k, (b i).st k = (w i).st (e k))
    (o : ∀ i l, (¬∃ k, e k = l) → (v i).st l = (w i).st l) :
    Works x S v w y := by
  classical
  obtain ⟨K,h,M,c,r⟩ := r
  obtain ⟨d,p⟩ := p
  let e' : L ⊕ K ↪ U ⊕ K := e.sumMap (Embedding.refl K)
  refine ⟨K,h,M.pad e',c+d,fun i => ?_⟩
  let a' := ((v i).extra K).st
  have g₁ : ((a i).extra K).pad e' a' = (v i).extra K := by
    apply Store.pad_eq
    · exact p₁ i
    · rintro (l|k)
      · exact q₁ i _
      · rfl
    · intros; rfl
  have g₂ : ((b i).extra K).pad e' a' = (w i).extra K := by
    apply Store.pad_eq
    · exact p₂ i
    · rintro (l|k)
      · exact q₂ i _
      · rfl
    · rintro (u|k) g
      · apply o
        rintro ⟨l, rfl⟩
        exact g ⟨.inl l,rfl⟩
      · rfl
  rw [← g₁,← g₂]
  exact M.pad_exec _ ((r i).mono (by rw [add_mul]; omega)) <|
    (Store.ok_extra.mpr ((p i).mono (by rw [add_mul]; omega)))

/-- Hide port stacks used in scratch fashion. -/
theorem hide (U : Type) [Fintype U]
    (r : Works x S (fun i => (a i).extra U) (fun i => (b i).extra U) y) :
    Works x S a b y := by
  classical
  obtain ⟨K,h,M,c,r⟩ := r
  have := h
  let e := (Equiv.sumAssoc L U K).toEmbedding
  refine ⟨U ⊕ K,inferInstance,M.pad e,c,fun i => ?_⟩
  have H (s : Store J L) :
      ((s.extra U).extra K).pad e (fun _ => []) = s.extra (U ⊕ K) := by
    apply Store.pad_eq
    · rfl
    · rintro ((l|u)|k) <;> rfl
    · intro l g
      exact (g ((Equiv.sumAssoc L U K).surjective l)).elim
  rw [← H,← H]
  exact M.pad_exec _ (r i) (fun _ => Nat.zero_le _)

theorem seq {s : I → Store J L} (r : Works x S a b (fun _ => ()))
    (p : Works x S b s y) :
    Works x S a s y := by
  classical
  obtain ⟨K,h,M,c,r⟩ := r
  obtain ⟨U,g,N,d,p⟩ := p
  have := h; have := g
  let m := M.more (Embedding.inl (α := K) (β := U))
  let n := N.more (Embedding.inr (α := K) (β := U))
  refine ⟨K⊕U,inferInstance,m.seq n,c+d,fun i => ?_⟩
  exact SM.exec_seq
    (SM.exec_more _ ((r i).mono (by rw [add_mul]; omega)))
    (SM.exec_more _ ((p i).mono (by rw [add_mul]; omega)))

section BoolBranch
variable {B : I → Bool}
theorem branch {s : I → Store J L} (r : Works x S a b B)
    (yes : Works (fun i : {i // B i = true} => x i) (fun i => S i)
      (fun i => b i) (fun i => s i) (fun i => y i))
    (no : Works (fun i : {i // B i = false} => x i) (fun i => S i)
      (fun i => b i) (fun i => s i) (fun i => y i)) :
    Works x S a s y := by
  classical
  obtain ⟨K,h,M,c,r⟩ := r
  obtain ⟨U,g,N,d,p⟩ := yes
  obtain ⟨V,l,O,f,q⟩ := no
  have := h; have := g; have := l
  let W := K ⊕ U ⊕ V
  let eM : K ↪ W := Embedding.inl
  let eD : U ⊕ V ↪ W := Embedding.inr
  let eN : U ↪ W := Embedding.inl.trans eD
  let eO : V ↪ W := Embedding.inr.trans eD
  refine ⟨W,inferInstance,
    (M.more eM).bind (fun b => if b then N.more eN else O.more eO),
    c+d+f,fun i => ?_⟩
  rw [add_mul,add_mul]
  refine SM.exec_bind _ _ (SM.exec_more eM ((r i).mono (by omega))) ?_
  cases e : B i with
  | false =>
    exact SM.exec_more eO ((q ⟨i,e⟩).mono (by dsimp; omega))
  | true =>
    exact SM.exec_more eN ((p ⟨i,e⟩).mono (by dsimp; omega))
end BoolBranch

end Works
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths.SM
open Bin
variable {X J K : Type} [DecidableEq K]

/-- Copy stack k onto empty y using empty tmp t. -/
def clone (k y t : K) : SM X J K Unit :=
  (spill k t).seq
    (drain t (fun j => onto k j || onto y j) (fun b => [b]))

theorem exec_clone {i : Inputs X J} {s : Store J K} {B}
    (k y t : K) (a : y ≠ k) (b : t ≠ k) (c : t ≠ y)
    (g : s.st y = []) (h : s.st t = [])
    (o : s.ok B) :
    (clone k y t).Exec i B s (s.set y (s.st k)) () := by
  have e := exec_spill (i := i) (s := s) k t b.symm o (by simpa [h] using o k)
  simp only [h,List.append_nil] at e
  let u := (s.set k []).set t (s.st k).reverse
  let d := fun j => onto k j || onto y j
  let f := fun (j : Bool) => [j]
  have r : u.drained t d f = s.set y (s.st k) := by
    refine Store.ext' rfl ?_
    intro j
    by_cases hk : j = k
    · subst j; simp [Store.drained, Store.pre, u, d, onto, a.symm,b.symm,f]
    by_cases hy : j = y
    · subst j; simp [Store.drained, Store.pre, u, d, onto, a,c.symm,f,g]
    by_cases ht : j = t
    · subst j; simp [Store.drained, Store.pre, u, d, onto, b,c,h]
    · simp [Store.drained, Store.pre, u, d, onto, hk,hy,ht]
  unfold clone
  refine exec_seq e ?_
  rw [← r]
  exact exec_drain t d f (by simp [d,onto,b,c]) e.endOk (r.symm ▸ Store.set_ok o (o k))

/-- Two stack words become one prefix pair (on y); work slot t
initially empty and returned empty. -/
def gather (k y t : K) : SM X J K Unit :=
  (spill k t).seq <|
    (prepend y [true]).seq (drain t (onto y) esc)

theorem exec_gather {i : Inputs X J} {s : Store J K} {B}
    (k y t : K) (a : y ≠ k) (b : t ≠ k) (c : t ≠ y)
    (h : s.st t = [])
    (o : s.ok B)
    (p : (frame (s.st k) (s.st y)).length ≤ B) :
    (gather k y t).Exec i B s
      ((s.set k []).set y (frame (s.st k) (s.st y))) () := by
  let v := (s.set k []).set t (s.st k).reverse
  have e₁ : (spill k t).Exec i B s v () := by
    simpa only [h,List.append_nil] using
      exec_spill (i := i) k t b.symm o (by simpa [h] using o k)
  let u := v.set y (true :: s.st y)
  have vy : v.st y = s.st y := by simp [v,c.symm,a]
  have e₂ : (prepend y [true]).Exec i B v u () := by
    have q : ([true] ++ v.st y).length ≤ B := by
      rw [frameLength] at p
      simp only [vy,List.length_append,List.length_cons,List.length_nil]
      omega
    simpa only [u,vy,List.cons_append,List.nil_append] using
      exec_prepend (i := i) y [true] e₁.endOk q
  have r : u.drained t (onto y) esc = (s.set k []).set y (frame (s.st k) (s.st y)) := by
    refine Store.ext' rfl ?_
    intro j
    by_cases hy : j = y
    · subst j; simp [Store.drained,Store.pre, v,u,frame,onto,c,c.symm]
    by_cases ht : j = t
    · subst j; simp [Store.drained,Store.pre, u,v,onto,b,c,h]
    simp [Store.drained,Store.pre,u,v,onto,hy,ht]
  unfold gather
  rw [← r]
  refine exec_seq e₁ (exec_seq e₂ (exec_drain t _ _ (by simp [onto,c]) e₂.endOk ?_))
  rw [r]
  exact Store.set_ok (Store.set_ok o (by simp)) p

def parsePush (t : K) : Option Bool → SM X J K (Option Unit)
  | none => pure (some ())
  | some b => (prepend t [b]).seq (pure none)

def parseNext (k t : K) : Option Bool → SM X J K (Option Unit)
  | some false => (pop k).bind (parsePush t)
  | _ => pure (some ())

/-- Consume frame prefix of k, pushing first component reversed onto t. -/
def crack (k t : K) : SM X J K Unit :=
  ((pop k).bind (parseNext k t)).loop

theorem exec_crack {i : Inputs X J} {s : Store J K} {B}
    (k t : K) (c : t ≠ k) (o : s.ok B)
    (l r : List Bool) (e : s.st k = frame l r)
    (p : l.length + (s.st t).length ≤ B) :
    (crack k t).Exec i B s
      ((s.set k r).set t (l.reverse ++ s.st t)) () := by
  induction l generalizing s with
  | nil =>
    simp only [frame_nil] at e
    have f : (pop k).Exec i B s (s.set k r) (some true) := by
      simpa [e] using exec_pop (i := i) k o
    have h := loop_stop ((pop k).bind (parseNext k t)) (exec_bind _ (parseNext k t) f
      (show (parseNext k t (some true)).Exec i B _ _ (some ()) from exec_pure f.endOk))
    have g : (s.set k r).set t ([].reverse ++ s.st t) = s.set k r := by
      rw [show ([] : List Bool).reverse ++ s.st t = (s.set k r).st t by simp [c]]
      simp
    rw [g]
    exact h
  | cons b l ih =>
    let u := s.set k (b :: frame l r)
    let v := s.set k (frame l r)
    let w := v.set t (b :: s.st t)
    simp only [frame_cons] at e
    have f : (pop k).Exec i B s u (some false) := by
      simpa [u,e] using exec_pop (i := i) k o
    have g : (pop k).Exec i B u v (some b) := by
      simpa [u,v] using exec_pop (i := i) k f.endOk
    have h : (prepend t [b]).Exec i B v w () := by
      have hv : v.st t = s.st t := by simp [v,c]
      simp only [List.length_cons] at p
      have hw : ([b] ++ v.st t).length ≤ B := by simp [hv]; omega
      simpa only [w,hv,List.cons_append,List.nil_append] using
        exec_prepend (i := i) t [b] g.endOk hw
    have h' : ((pop k).bind (parseNext k t)).Exec i B s w none :=
      exec_bind _ _ f <|
        show (parseNext k t (some false)).Exec i B u w none from
          exec_bind _ _ g <|
            show (parsePush t (some b)).Exec i B v w none from exec_seq h (exec_pure h.endOk)
    have j := ih h.endOk (by simp [w,v,c.symm])
      (by simp [w]; simp at p; omega)
    have y : (w.set k r).set t (l.reverse ++ w.st t) =
        (s.set k r).set t ((b :: l).reverse ++ s.st t) := by
      simp only [w,v,Store.set_same,List.reverse_cons]
      rw [Store.set_swap _ c.symm]
      simp
    rw [y] at j
    exact loop_continue _ h' j

/-- Move first component of frame k to empty y normal order, leaving
second on k. -/
def sendFirst (k y t : K) : SM X J K Unit :=
  (crack k t).seq (spill t y)

theorem exec_sendFirst {i : Inputs X J} {s : Store J K} {B}
    (k y t : K) (a : y ≠ k) (b : t ≠ k) (c : t ≠ y)
    (o : s.ok B)
    (l r : List Bool) (e : s.st k = frame l r)
    (f : s.st y = []) (g : s.st t = []) :
    (sendFirst k y t).Exec i B s ((s.set k r).set y l) () := by
  have p : l.length ≤ B := by
    have q := o k
    rw [e,frameLength] at q
    omega
  have h := exec_crack (i := i) k t b o l r e (by simpa [g] using p)
  simp only [g,List.append_nil] at h
  have v := exec_spill (i := i) t y c h.endOk
    (by simpa [c.symm,a,f] using p)
  simp only [Store.set_same, List.reverse_reverse, Store.set_set,
    Store.set_other _ _ c.symm, Store.set_other _ _ a,f,List.append_nil] at v
  have q : (s.set k r).set t [] = s.set k r := by
    rw [show [] = (s.set k r).st t by simp [b,g]]
    simp
  rw [q] at v
  exact exec_seq h v

/-- In-place first or second projection. -/
def projF (k t : K) : SM X J K Unit :=
  (crack k t).seq <| (clear k).seq (spill t k)
def projS (k t : K) : SM X J K Unit :=
  (crack k t).seq (clear t)

theorem exec_projF {i : Inputs X J} {s : Store J K} {B}
    (k t : K) (b : t ≠ k)
    (o : s.ok B)
    (l r : List Bool) (e : s.st k = frame l r)
    (g : s.st t = []) :
    (projF k t).Exec i B s (s.set k l) () := by
  have p : l.length ≤ B := by
    have q := o k
    rw [e,frameLength] at q
    omega
  have h := exec_crack (i := i) k t b o l r e (by simpa [g] using p)
  simp only [g,List.append_nil] at h
  have v := exec_clear (i := i) k h.endOk
  have u := exec_spill (i := i) t k b v.endOk (by simpa [b] using p)
  unfold projF
  refine exec_seq h (exec_seq v ?_)
  convert u using 1 -- store equal
  simp only [Store.set_same, Store.set_other _ _ b, List.reverse_reverse, List.append_nil]
  refine Store.ext' rfl ?_
  intro j
  by_cases hk : j = k
  · subst j; simp
  by_cases ht : j = t
  · subst j; simp [b,g]
  simp [ht,hk]

theorem exec_projS {i : Inputs X J} {s : Store J K} {B}
    (k t : K) (b : t ≠ k)
    (o : s.ok B)
    (l r : List Bool) (e : s.st k = frame l r)
    (g : s.st t = []) :
    (projS k t).Exec i B s (s.set k r) () := by
  have p : l.length ≤ B := by
    have q := o k
    rw [e,frameLength] at q
    omega
  have h := exec_crack (i := i) k t b o l r e (by simpa [g] using p)
  have v := exec_seq h (exec_clear (i := i) t h.endOk)
  have q : (s.set k r).set t [] = s.set k r := by
    rw [show [] = (s.set k r).st t by simp [b,g]]
    simp
  rwa [Store.set_set,q] at v

end Fifths.SM

end OAI
end
end

section
section
namespace OAI

/-! Uniform deterministic computation of binary register values.
Inputs in the main work ports are *charged* (only public input x
here besides the port). All pullbacks are mathematical indices;
no index or bound parameter is available to a program unless it is
in a port or provided in the inputs.
-/

namespace Fifths
variable {I X L : Type}


def file (n : ℕ) : Store Empty Unit := .init (fun _ => n.bits)

theorem file_ok {n B} : (file n).ok B ↔ n.size ≤ B := by
  simp [file,Store.init,Store.ok,Nat.size_eq_bits_len]

def Comp (x : I → List X) (S a b : I → ℕ) : Prop :=
  Works (fun i => files (x i)) S (fun i => file (a i)) (fun i => file (b i))
    (fun _ => ())

namespace Comp
variable {x : I → List X} {S a b c : I → ℕ}
open Function

theorem source (h : Comp x S a b) : Fits S a := by
  obtain ⟨d,r⟩ := Works.source h
  exact ⟨d,fun i => file_ok.mp (r i)⟩
theorem target (h : Comp x S a b) : Fits S b := by
  obtain ⟨d,r⟩ := Works.target h
  exact ⟨d,fun i => file_ok.mp (r i)⟩
theorem pull (h : Comp x S a b) {U : Type} (p : U → I) :
    Comp (fun i => x (p i)) (fun i => S (p i)) (fun i => a (p i)) (fun i => b (p i)) :=
  Works.pull h p
theorem trans (h : Comp x S a b) (g : Comp x S b c) : Comp x S a c :=
  Works.seq h g
theorem congr (h : Comp x S a b) (g : ∀ i, b i = c i) : Comp x S a c :=
  funext g ▸ h
theorem refl (h : Fits S a) : Comp x S a a := by
  obtain ⟨d,r⟩ := h
  exact Works.direct (SM.pure ()) d (fun i => SM.exec_pure (file_ok.mpr (r i)))

theorem constant (h : Fits S a) (n : ℕ) : Comp x S a (fun _ => n) := by
  obtain ⟨d,r⟩ := h
  unfold Comp
  refine Works.direct ((SM.clear ()).seq (SM.prepend () n.bits)) (d+n.size) (fun i => ?_)
  have o : (file (a i)).ok ((d+n.size)*(S i+1)) := by
    refine file_ok.mpr (le_trans (r i) ?_)
    exact Nat.mul_le_mul_right _ (by omega)
  have e := SM.exec_clear (i := files (x i)) () o
  have l : (n.bits ++ ((file (a i)).set () []).st ()).length ≤ (d+n.size)*(S i+1) := by
    simp only [Store.set_same,List.append_nil,Nat.size_eq_bits_len]
    exact le_trans (by exact Nat.le_add_left n.size d)
      (Nat.le_mul_of_pos_right (d+n.size) (by omega))
  have f := SM.exec_prepend (i := files (x i)) () n.bits e.endOk l
  have g : (((file (a i)).set () []).set ()
      (n.bits ++ ((file (a i)).set () []).st ())) = file n := by
    refine Store.ext' rfl ?_
    intro y; cases y
    simp [file,Store.init]
  rw [g] at f
  exact SM.exec_seq e f

/-- Use one charged port of a larger file. Itself restores readers. -/
theorem onPort [DecidableEq L] (h : Comp x S a b) (k : L)
    (v : I → Store Empty L) (p : FitsStore S v) (o : ∀ i, (v i).ro = .home)
    (q : ∀ i, (v i).st k = (a i).bits) :
    Works (fun i => files (x i)) S v (fun i => (v i).set k (b i).bits) (fun _ => ()) := by
  let e : Unit ↪ L := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  refine Works.addPorts h e _ _ p (fun i => ?_) (fun i => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (fun i y l => ?_)
  · exact (o i).symm
  · exact (o i).symm
  · exact (q i).symm
  · exact (Store.set_same (v i) k _).symm
  · exact (Store.set_other (v i) _ (show y ≠ k from
      fun hy => l ⟨(), hy.symm⟩)).symm

section Extra
/-- For programs with dedicated scratch Sq. -/
def singleton (K : Type) (a : ℕ) := (file a).extra K

theorem singleton_set (U : Type) [DecidableEq U] (u v) :
    (singleton U u).set (.inl ()) v.bits = singleton U v := by
  refine Store.ext' rfl ?_
  rintro (k|k)
  · cases k; exact Store.set_same _ _ _
  · exact (Store.set_other _ _ (Sum.inr_ne_inl (a := ()) (b := k)))

theorem extra {U : Type} [Fintype U]
    (h : Works (fun i => files (x i)) S (fun i => singleton U (a i))
      (fun i => singleton U (b i)) (fun _ => ())) :
    Comp x S a b :=
  Works.hide U h

theorem checked {U : Type} [Fintype U] (M : SM X Empty (Unit ⊕ U) Unit) (d : ℕ)
    (r : ∀ i, M.Exec (files (x i)) (d*(S i+1)) (singleton U (a i))
      (singleton U (b i)) ()) : Comp x S a b :=
  ⟨U,inferInstance,M,d,r⟩

theorem checkSized {U : Type} [Fintype U] (M : SM X Empty (Unit ⊕ U) Unit)
    (h : Fits S a)
    (r : ∀ i B, (a i).size + 1 ≤ B → M.Exec (files (x i)) B (singleton U (a i))
      (singleton U (b i)) ()) : Comp x S a b := by
  obtain ⟨d,v⟩ := Scaled.add h (Scaled.const S 1)
  exact checked M d (fun i => r i _ (v i))
end Extra

theorem pair (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => Bin.pair (b i) (c i)) := by
  let K := Unit ⊕ Bool
  let k : K := .inl ()
  let t : K := .inr false
  let y : K := .inr true
  have ak : k ≠ y := by decide +revert
  have bk : t ≠ k := by decide +revert
  have cy : t ≠ y := by decide +revert
  let v := fun i => singleton Bool (a i)
  let w := fun i => (v i).set y (a i).bits
  let d : I → Inputs X Empty := fun i => files (x i)
  have r₁ : Works d S v w (fun _ => ()) := by
    obtain ⟨l,r⟩ := h.source
    apply Works.direct (SM.clone k y t) l (fun i => ?_)
    have o : (v i).ok (l*(S i+1)) := Store.ok_extra.mpr (file_ok.mpr (r i))
    exact SM.exec_clone k y t ak.symm bk cy rfl rfl o
  let v' := fun i => (w i).set y (b i).bits
  have r₂ : Works d S w v' (fun _ => ()) :=
    h.onPort y _ r₁.target (fun _ => rfl) (fun _ => Store.set_same ..)
  let w' := fun i => (v' i).set k (c i).bits
  have r₃ : Works d S v' w' (fun _ => ()) := by
    apply g.onPort k _ r₂.target (fun _ => rfl) (fun i => ?_)
    simp only [v',w,Store.set_other _ _ ak]
    rfl
  let f := fun i => Bin.pair (b i) (c i)
  refine extra (Works.seq r₁ (Works.seq r₂ (Works.seq r₃ ?_)))
  obtain ⟨l,r⟩ := r₃.target
  obtain ⟨u,p⟩ := h.target.pair g.target
  refine Works.direct (SM.gather y k t) (l+u) (fun i => ?_)
  have hx : (w' i).st y = (b i).bits := by simp [w',v',ak.symm]
  have hy : (w' i).st k = (c i).bits := by simp [w']
  have hz : (w' i).st t = [] := by
    simp only [w',v',w,Store.set_other _ _ bk,Store.set_other _ _ cy]
    rfl
  have q : (Bin.frame ((w' i).st y) ((w' i).st k)).length ≤ (l+u)*(S i+1) := by
    rw [hx,hy,← Bin.pair_bits,Nat.size_eq_bits_len]
    exact le_trans (p i) (Nat.mul_le_mul_right _ (by omega))
  have e := SM.exec_gather (i := d i) y k t ak cy bk hz ((r i).mono
    (show l*(S i+1) ≤ (l+u)*(S i+1) from Nat.mul_le_mul_right _ (by omega))) q
  have eqn : (((w' i).set y []).set k (Bin.frame ((w' i).st y) ((w' i).st k))) =
      singleton Bool (f i) := by
    rw [hx,hy,← Bin.pair_bits]
    refine Store.ext' rfl ?_
    rintro (m|m)
    · cases m
      exact Store.set_same _ k _
    · cases m
      · change _ = ([] : List Bool)
        rw [show (Sum.inr false : K) = t from rfl]
        simp [bk,cy,hz]
      · change _ = ([] : List Bool)
        rw [show (Sum.inr true : K) = y from rfl]
        simp [ak.symm]
  rw [eqn] at e
  exact e

theorem projectF (h : Fits S (fun i => Bin.pair (b i) (c i))) :
    Comp x S (fun i => Bin.pair (b i) (c i)) b := by
  let k : Unit ⊕ Unit := .inl ()
  let t : Unit ⊕ Unit := .inr ()
  refine checkSized (SM.projF k t) h (fun i B p => ?_)
  have e : (singleton Unit (Bin.pair (b i) (c i))).ok B :=
    Store.ok_extra.mpr (file_ok.mpr (le_trans (Nat.le_succ _) p))
  have g := SM.exec_projF (i := files (x i)) k t (by decide +revert) e
    (b i).bits (c i).bits (Bin.pair_bits ..) rfl
  rw [show k = Sum.inl () from rfl,singleton_set] at g
  exact g

theorem projectS (h : Fits S (fun i => Bin.pair (b i) (c i))) :
    Comp x S (fun i => Bin.pair (b i) (c i)) c := by
  let k : Unit ⊕ Unit := .inl ()
  let t : Unit ⊕ Unit := .inr ()
  refine checkSized (SM.projS k t) h (fun i B p => ?_)
  have e : (singleton Unit (Bin.pair (b i) (c i))).ok B :=
    Store.ok_extra.mpr (file_ok.mpr (le_trans (Nat.le_succ _) p))
  have g := SM.exec_projS (i := files (x i)) k t (by decide +revert) e
    (b i).bits (c i).bits (Bin.pair_bits ..) rfl
  rw [show k = Sum.inl () from rfl,singleton_set] at g
  exact g

theorem left (h : Comp x S a (fun i => Bin.pair (b i) (c i))) :
    Comp x S a b :=
  h.trans (projectF h.target)
theorem right (h : Comp x S a (fun i => Bin.pair (b i) (c i))) :
    Comp x S a c :=
  h.trans (projectS h.target)
end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Conditional and iteration rules. Iteration does not require a
computable iteration bound. Needs a uniform continuation check. -/

namespace Fifths
variable {X I : Type}

namespace Comp
variable {x : I → List X} {S a b c : I → ℕ} {B : I → Bool}

/-- Get a finite truth flag without erasing the register argument.
Pair the computed boolean and the argument; check first bit for zero
of first paired natural. -/
theorem flag (h : Comp x S a (fun i => (B i).toNat)) :
    Works (fun i => files (x i)) S (fun i => file (a i)) (fun i => file (a i)) B := by
  have g := h.pair (Comp.refl h.source)
  let k : Unit ⊕ Unit := .inl ()
  let t : Unit ⊕ Unit := .inr ()
  let f := fun i => Bin.pair (B i).toNat (a i)
  let M : SM X Empty (Unit ⊕ Unit) Bool :=
    (SM.peek (fun _ s => s k == some false)).bind fun y =>
      (SM.projS k t).seq (SM.pure y)
  refine Works.seq (b := fun i => file (f i)) g ?_
  obtain ⟨d,r⟩ := g.target
  refine ⟨Unit,inferInstance,M,d,fun i => ?_⟩
  let v := singleton Unit (f i)
  let n := d*(S i+1)
  let w := singleton Unit (a i)
  have o : v.ok n := Store.ok_extra.mpr (file_ok.mpr (r i))
  have e : v.st k = Bin.frame (B i).toNat.bits (a i).bits := Bin.pair_bits ..
  have b : (v.see k == some false) = B i := by
    unfold Store.see
    rw [e]; cases B i <;> simp
  have p := SM.exec_projS (i := files (x i)) k t (by simp [k,t]) o _ _ e rfl
  have j : v.set k (a i).bits = w := singleton_set Unit _ _
  rw [j] at p
  have u : (SM.peek (fun (_ : Reads X Empty) (s : Unit ⊕ Unit → Option Bool) =>
      s k == some false)).Exec (files (x i)) n v v (B i) := b ▸ SM.exec_peek o
  show M.Exec (files (x i)) _ v w _
  unfold M
  refine SM.exec_bind _ _ u (SM.exec_seq p (SM.exec_pure p.endOk))

theorem casesB (h : Comp x S a (fun i => (B i).toNat))
    (yes : Comp (fun i : {i // B i = true} => x i) (fun i => S i)
      (fun i => a i) (fun i => b i))
    (no : Comp (fun i : {i // B i = false} => x i) (fun i => S i)
      (fun i => a i) (fun i => b i)) :
    Comp x S a b :=
  Works.branch h.flag yes no

theorem iteB (h : Comp x S a (fun i => (B i).toNat))
    (yes : Comp x S a b) (no : Comp x S a c) :
    Comp x S a (fun i => if B i then b i else c i) := by
  apply h.casesB
  · exact (yes.pull _).congr (fun i => by simp [i.property])
  · exact (no.pull _).congr (fun i => by simp [i.property])

end Comp

/-- Iterates before and through stop. -/
abbrev Before (n : I → ℕ) := { v : I × ℕ // v.2 < n v.1 }
abbrev Through (n : I → ℕ) := { v : I × ℕ // v.2 ≤ n v.1 }

namespace Works
theorem fixed {X J I L Y : Type} {u : I → Inputs X J} {S : I → ℕ}
    {s : I → Store J L} (h : FitsStore S s) (y : Y) :
    Works u S s s (fun _ => y) := by
  obtain ⟨d,r⟩ := h
  exact Works.direct (SM.pure y) _ (fun i => SM.exec_pure (r i))

theorem eq_targets {X J I L Y : Type} {u : I → Inputs X J} {S : I → ℕ}
    {s t w : I → Store J L} {y v : I → Y} (h : Works u S s t y)
    (f : ∀ i, t i = w i) (g : ∀ i, y i = v i) :
    Works u S s w v := by rwa [← funext f, ← funext g]
end Works

namespace Comp
variable {x : I → List X} {S : I → ℕ}

theorem loop (n : I → ℕ) (v : I → ℕ → ℕ)
    (step : Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1)
      (fun i => v i.1.1 i.1.2) (fun i => v i.1.1 (i.1.2+1)))
    (keep : Comp (fun i : Through n => x i.1.1) (fun i => S i.1.1)
      (fun i => v i.1.1 i.1.2)
      (fun i => (decide (i.1.2 < n i.1.1)).toNat)) :
    Comp x S (fun i => v i 0) (fun i => v i (n i)) := by
  let b : Through n → Bool := fun i => decide (i.1.2 < n i.1.1)
  let s : Through n → Store Empty Unit := fun i => file (v i.1.1 i.1.2)
  let w : Through n → Store Empty Unit :=
    fun i => file (if b i then v i.1.1 (i.1.2 + 1) else v i.1.1 i.1.2)
  let y : Through n → Option Unit := fun i => if b i then none else some ()
  let u := fun (i : Through n) => files (x i.1.1)
  let d := fun (i : Through n) => S i.1.1
  have body : Works u d s w y := by
    have guard : Works u d s s b := keep.flag
    refine Works.branch guard ?_ ?_
    · let e : {i // b i = true} → Before n := fun i =>
        ⟨i.1.1, of_decide_eq_true i.2⟩
      have p := step.pull e
      have g : Works (fun i : {i // b i = true} => u i) (fun i => d i) (fun i => s i)
          (fun i => file (v (e i).1.1 ((e i).1.2 + 1))) (fun _ => ()) := p
      exact (Works.seq g (Works.fixed g.target (none : Option Unit))).eq_targets
        (fun i => by simp [w,i.2,e]) (fun i => by simp [y,i.2])
    · have p := guard.pull (fun i : {i // b i = false} => i.val)
      exact (Works.fixed (u := fun i : {i // b i = false} => u i)
        p.target (some ())).eq_targets (fun i => by simp [s,w,i.2])
          (fun i => by simp [y,i.2])
  obtain ⟨K,h,M,c,r⟩ := body
  refine ⟨K,h,M.loop,c,fun i => ?_⟩
  suffices a : ∀ l j, j+l = n i →
      M.loop.Exec (files (x i)) (c*(S i+1))
        (singleton K (v i j)) (singleton K (v i (n i))) () from a (n i) 0 (by omega)
  intro l
  induction l with
  | zero =>
    intro j eqn
    have g : j = n i := by simpa using eqn
    subst j
    exact M.loop_stop (show M.Exec _ _ _ _ (some ()) from by
      simpa [u,b,d,s,w,y,singleton] using r ⟨(i,n i), le_rfl⟩)
  | succ l ih =>
    intro j eqn
    have e : j < n i := by omega
    refine M.loop_continue ?_ (ih (j+1) (by omega))
    simpa [u,b,d,s,w,y,singleton,e] using r ⟨(i,j), e.le⟩

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Unbounded binary increment and decrement. Simple stack algorithms. -/

namespace Fifths
namespace Bin
/-- Write at most one bit before the uncopied high bits. -/
def lastDigit (inc more : Bool) : List Bool :=
  if inc || more then [inc] else []

def tick (inc : Bool) : List Bool → List Bool
  | [] => lastDigit inc false
  | b :: l =>
    if b = inc then (!b) :: tick inc l
    else lastDigit inc l.head?.isSome ++ l

theorem tick_inc (n : ℕ) : tick true n.bits = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [tick,lastDigit]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b with
    | false =>
      change tick true _ = (2*n + 1).bits
      simp [tick,lastDigit]
    | true =>
      change tick true _ = (2*n+1+1).bits
      rw [show 2*n+1+1 = 2*(n+1) by omega]
      simp [tick,ih]

theorem tick_dec (n : ℕ) : tick false n.bits = (n-1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [tick,lastDigit]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b with
    | false =>
      have q : n ≠ 0 := by simpa using h
      change tick false _ = (2*n - 1).bits
      rw [show 2*n-1 = 2*(n-1)+1 by omega]
      simp [tick,ih]
    | true =>
      change tick false _ = (2*n + 1 - 1).bits
      by_cases q : n = 0
      · subst n; simp [tick,lastDigit]
      · have e : n.bits.head?.isSome := by
          have g : n.bits ≠ [] := by simpa using q
          cases r : n.bits
          · contradiction
          · simp
        simp [tick,lastDigit,e,q]
end Bin

namespace SM
open Bin
variable {X J K : Type} [DecidableEq K]

def finishDigit (inc : Bool) (k : K) : SM X J K Unit :=
  (peek (fun _ t => (t k).isSome)).bind (fun b => prepend k (lastDigit inc b))

def finish (inc : Bool) (k t : K) : SM X J K (Option Unit) :=
  (finishDigit inc k).seq ((spill t k).seq (pure (some ())))

def continueCarry (inc : Bool) (k t : K) : Option Bool → SM X J K (Option Unit)
  | none => finish inc k t
  | some b => if b = inc then
      (prepend t [!b]).seq (pure none)
    else finish inc k t

def carry (inc : Bool) (k t : K) : SM X J K Unit :=
  ((pop k).bind (continueCarry inc k t)).loop

theorem exec_finish {i : Inputs X J} {s : Store J K} {B} (inc : Bool) (k t : K)
    (a : t ≠ k) (o : s.ok B) (p : (s.st k).length + (s.st t).length + 1 ≤ B) :
    (finish inc k t).Exec i B s
      ((s.set t []).set k ((s.st t).reverse ++
        (lastDigit inc (s.st k).head?.isSome ++ s.st k))) (some ()) := by
  let l := lastDigit inc (s.st k).head?.isSome ++ s.st k
  have h : l.length ≤ (s.st k).length + 1 := by
    cases inc <;> cases e : (s.st k).head? <;>
      simp [l,lastDigit,e]
  have e : (finishDigit inc k).Exec i B s (s.set k l) () :=
    exec_bind _ _ (exec_peek o)
      (exec_prepend k _ o (show l.length ≤ B by omega))
  have r := exec_spill (i := i) t k a e.endOk
    (by simp only [Store.set_other _ _ a, Store.set_same]; omega)
  have v := exec_seq e (exec_seq r (exec_pure (y := some ()) r.endOk))
  rw [Store.set_other _ _ a, Store.set_same, Store.set_swap s a, Store.set_set] at v
  exact v

def carried (s : Store J K) (inc : Bool) (k t : K) :=
  (s.set t []).set k ((s.st t).reverse ++ tick inc (s.st k))

theorem exec_carry {i : Inputs X J} {s : Store J K} {B}
    (inc : Bool) (k t : K)
    (a : t ≠ k) (o : s.ok B) (p : (s.st k).length + (s.st t).length + 1 ≤ B) :
    (carry inc k t).Exec i B s (carried s inc k t) () := by
  generalize e : s.st k = l
  induction l generalizing s with
  | nil =>
    have h : s.set k [] = s := by rw [← e]; simp
    have f : (pop k).Exec i B s s none := by
      simpa [e,h] using exec_pop (i := i) k o
    have g := exec_finish (i := i) inc k t a o p
    unfold carry
    refine loop_stop _ (exec_bind _ _ f ?_)
    simpa only [continueCarry,carried,e,tick,List.append_nil,List.head?_nil,Option.isSome_none]
      using g
  | cons b l ih =>
    let u := s.set k l
    have f : (pop k).Exec i B s u (some b) := by
      simpa [e,u] using exec_pop (i := i) k o
    have ul : u.st k = l := by simp [u]
    have y : u.st t = s.st t := by simp [u,a]
    by_cases c : b = inc
    · subst b
      let v := u.set t ((!inc) :: s.st t)
      have e' : ([!inc] ++ u.st t).length ≤ B := by
        simp [e] at p; simp only [y,List.cons_append,List.nil_append,List.length_cons]; omega
      have g : (prepend t [!inc]).Exec i B u v () := by
        simpa only [v,y,List.cons_append,List.nil_append] using
          exec_prepend (i := i) t _ f.endOk e'
      have vk : v.st k = l := by simp [v,a.symm,ul]
      have h := ih g.endOk (by simp [e] at p; simp only [vk,v,Store.set_same,List.length_cons];
                               omega) vk
      have r : carried s inc k t = carried v inc k t := by
        unfold carried
        simp only [vk,v,u,Store.set_same, Store.set_set,e,tick,ite_true, if_true,List.reverse_cons,
          List.append_assoc,List.cons_append,List.nil_append]
        rw [Store.set_swap s a, Store.set_set]
      rw [r]
      unfold carry
      refine loop_continue _ (exec_bind _ _ f ?_) h
      simpa only [continueCarry,ite_true, if_true] using
        exec_seq g (exec_pure (y := (none : Option Unit)) g.endOk)
    · have g := exec_finish (i := i) inc k t a f.endOk
        (by simp only [ul,y]; simp [e] at p; omega)
      unfold carry
      refine loop_stop _ (exec_bind _ _ f ?_)
      simp only [continueCarry,c,ite_false, if_false,carried,tick,e]
      simpa only [ul,y,u,Store.set_swap s a,Store.set_set] using g
end SM
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Comp
variable {X I : Type} {x : I → List X} {S a b : I → ℕ}
open Bin

theorem ticks (inc : Bool) (h : Fits S a) : Comp x S a
    (fun i => if inc then a i + 1 else a i - 1) := by
  let k : Unit ⊕ Unit := .inl ()
  let t : Unit ⊕ Unit := .inr ()
  refine checkSized (SM.carry inc k t) h (fun i B p => ?_)
  let v := singleton Unit (a i)
  have r : v.ok B := Store.ok_extra.mpr (file_ok.mpr
    (le_trans (Nat.le_succ _) p))
  have l : (v.st k).length + (v.st t).length + 1 ≤ B := by
    change (a i).bits.length + 0 + 1 ≤ B
    simpa only [Nat.add_zero, Nat.size_eq_bits_len] using p
  have e := SM.exec_carry (i := files (x i)) inc k t (by simp [k,t]) r l
  have g : SM.carried v inc k t =
      singleton Unit (if inc then a i+1 else a i-1) := by
    unfold SM.carried
    rw [show v.set t [] = v from Store.set_self v t]
    rw [show v.st t = [] from rfl, List.reverse_nil, List.nil_append,
      show v.st k = (a i).bits from rfl]
    cases inc
    · rw [tick_dec]; exact singleton_set _ _ _
    · rw [tick_inc]; exact singleton_set _ _ _
  rw [g] at e
  exact e

theorem plus1 (h : Comp x S a b) : Comp x S a (fun i => b i + 1) :=
  h.trans (ticks true h.target)
theorem minus1 (h : Comp x S a b) : Comp x S a (fun i => b i - 1) :=
  h.trans (ticks false h.target)

def notZero (n : ℕ) : Bool := n != 0

theorem notZero_eq (n : ℕ) : n.bits.head?.isSome = notZero n := by
  by_cases h : n = 0
  · subst n; simp [notZero]
  have e : n.bits ≠ [] := by simpa using h
  cases v : n.bits with
  | nil => contradiction
  | cons a b => simp [notZero,h]

theorem testnz (h : Comp x S a b) :
    Comp x S a (fun i => (notZero (b i)).toNat) := by
  refine h.trans ?_
  let k : Unit ⊕ Unit := .inl ()
  let M (c : Bool) : SM X Empty (Unit ⊕ Unit) Unit :=
    (SM.clear k).seq (SM.prepend k c.toNat.bits)
  refine checkSized ((SM.peek (fun _ s => (s k).isSome)).bind M)
    h.target (fun i B p => ?_)
  let v := singleton Unit (b i)
  have o : v.ok B := Store.ok_extra.mpr (file_ok.mpr (le_trans (Nat.le_succ _) p))
  have eqn := (show (v.see k).isSome = notZero (b i) from notZero_eq _)
  refine SM.exec_bind _ _ (y := notZero (b i))
    (show (SM.peek _).Exec (files (x i)) B v v _ from eqn ▸ SM.exec_peek o) ?_
  have e := SM.exec_clear (i := files (x i)) k o
  have g (c : Bool) : (M c).Exec (files (x i)) B v
      (singleton Unit c.toNat) () := by
    have j : B ≥ 1 := by omega
    have u := SM.exec_prepend (i := files (x i)) k c.toNat.bits e.endOk
      (by cases c <;> simp [j])
    simp only [Store.set_same,List.append_nil,Store.set_set] at u
    rw [show k = .inl () from rfl,singleton_set] at u
    exact SM.exec_seq e u
  exact g _

/-- Accumulating loop. PC logic keeps the original argument, a
remaining count, a current index, and the accumulator. Time for the
counted loop is not charged. -/
theorem fold {n : I → ℕ} (v : I → ℕ → ℕ) (cnt : Comp x S a n)
    (ini : Comp x S a (fun i => v i 0))
    (sizes : Fits (fun i : Through n => S i.1.1) (fun i => v i.1.1 i.1.2))
    (advance : ∀ e : Before n → ℕ,
      Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1) e (fun i => a i.1.1) →
      Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1) e (fun i => i.1.2) →
      Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1) e (fun i => v i.1.1 i.1.2) →
      Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1) e
        (fun i => v i.1.1 (i.1.2+1))) :
    Comp x S a (fun i => v i (n i)) := by
  let z : I → ℕ → ℕ :=
    fun i j => Bin.pair (a i) (Bin.pair j (Bin.pair (n i-j) (v i j)))
  have c : Comp x S a (fun i => z i 0) :=
    ((Comp.refl cnt.source).pair
      ((Comp.constant cnt.source 0).pair (cnt.pair ini)))
  suffices w : Comp x S (fun i => z i 0) (fun i => z i (n i)) from
    (c.trans w).right.right.right
  have zsize : Fits (fun i : Through n => S i.1.1) (fun i => z i.1.1 i.1.2) := by
    let f : Through n → I := fun i => i.1.1
    have h := cnt.target.pull f
    refine (cnt.source.pull f).pair ((h.mono ?_).pair ((h.mono ?_).pair sizes))
    · exact fun i => i.2
    · intro i
      exact Nat.sub_le _ _
  apply loop n z
  · let f : Before n → Through n := fun i => ⟨i.val,i.property.le⟩
    have h : Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1)
        (fun i => z i.1.1 i.1.2) (fun i => z i.1.1 i.1.2) :=
      Comp.refl (zsize.pull f)
    have w := advance _ h.left h.right.left h.right.right.right
    have g := h.left.pair
      (h.right.left.plus1.pair (h.right.right.left.minus1.pair w))
    exact g.congr (fun i => by
      rw [show n i.1.1-i.1.2-1 = n i.1.1 - (i.1.2+1) by omega])
  · have h : Comp (fun i : Through n => x i.1.1) (fun i => S i.1.1)
        (fun i => z i.1.1 i.1.2) (fun i => z i.1.1 i.1.2) :=
      Comp.refl zsize
    refine h.right.right.left.testnz.congr (fun i => ?_)
    by_cases e : i.1.2 < n i.1.1
    · simp [notZero,e,Nat.ne_of_gt (Nat.sub_pos_of_lt e)]
    · simp [notZero,e,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt e)]

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Arithmetic operators in the bit-space closure. Many are
intentionally very slow. -/
namespace Fifths
namespace Comp
variable {X I : Type} {x : I → List X} {S a u v b c : I → ℕ}
open Bin

theorem add (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => b i + c i) := by
  refine fold (fun i j => b i+j) g h ?_ ?_
  · let f : Through c → I := fun i => i.1.1
    exact (h.target.pull f).add ((g.target.pull f).mono fun i => i.2)
  · intro e _ _ l
    exact l.plus1
theorem sub (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => b i - c i) := by
  refine fold (fun i j => b i-j) g h ?_ ?_
  · let f : Through c → I := fun i => i.1.1
    exact (h.target.pull f).mono (fun i => Nat.sub_le _ _)
  · intro e _ _ l
    exact l.minus1.congr (fun i => by
      show b i.1.1 - i.1.2 - 1 = _
      omega)

theorem mul (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => b i * c i) := by
  refine fold (fun i j => b i*j) g ((Comp.constant h.source 0).congr (fun i => by simp)) ?_ ?_
  · let f : Through c → I := fun i => i.1.1
    exact (h.target.pull f).mul ((g.target.pull f).mono fun i => i.2)
  · intro e p _ l
    let f : Before c → I := fun i => i.1.1
    exact (l.add (p.trans (h.pull f))).congr (fun i => by simp [mul_add,f])

theorem pow (h : Comp x S a b) (g : Comp x S a c)
    (p : Fits S (fun i => b i ^ c i)) : Comp x S a (fun i => b i ^ c i) := by
  refine fold (fun i j => b i^j) g ((Comp.constant h.source 1).congr (fun i => by simp)) ?_ ?_
  · let f : Through c → I := fun i => i.1.1
    refine ((p.pull f).add (Fits.const _ 1)).mono (fun i => ?_)
    by_cases e : b (f i) = 0
    · change b (f i) ^ i.1.2 ≤ b (f i) ^ c (f i) + 1
      rw [e]
      by_cases a : i.1.2 = 0
      · simp [a]
      · simp [a]
    · apply le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) i.2)
      exact Nat.le_succ _
  · intro e r _ l
    let f : Before c → I := fun i => i.1.1
    exact (l.mul (r.trans (h.pull f))).congr (fun i => by simp [pow_succ,f])

-- Boolean tests and selections
variable {B C : I → Bool}

theorem flip (h : Comp x S a (fun i => (B i).toNat)) :
    Comp x S a (fun i => (!B i).toNat) :=
  ((Comp.constant h.source 1).sub h).congr fun i => by cases B i <;> rfl

theorem both (h : Comp x S a (fun i => (B i).toNat))
    (g : Comp x S a (fun i => (C i).toNat)) :
    Comp x S a (fun i => (B i && C i).toNat) :=
  (h.mul g).congr fun i => by cases B i <;> cases C i <;> rfl

theorem lt (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => (decide (b i < c i)).toNat) := by
  refine (g.sub h).testnz.congr (fun i => ?_)
  by_cases l : b i < c i
  · simp [notZero,Nat.ne_of_gt (Nat.sub_pos_of_lt l),l]
  · simp [notZero,Nat.sub_eq_zero_of_le (le_of_not_gt l),l]

theorem le (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => (decide (b i ≤ c i)).toNat) := by
  refine flip (B := fun i => decide (c i < b i)) (g.lt h) |>.congr (fun i => ?_)
  by_cases l : b i ≤ c i <;> simp [l]
  omega

theorem eq (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => (decide (b i = c i)).toNat) := by
  refine ((h.le g).both (g.le h)).congr (fun i => ?_)
  rcases lt_trichotomy (b i) (c i) with l|l|l
  · simp [l.le,l.ne,not_le_of_gt l]
  · simp [l]
  · simp [l.le,l.ne.symm,not_le_of_gt l]

theorem min (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => min (b i) (c i)) :=
  ((h.le g).iteB h g).congr fun i => by
    by_cases l : b i ≤ c i
    · simp [l]
    · simp [l, min_eq_right (le_of_not_ge l)]

private theorem div_step (j n : ℕ) :
    (if notZero n && decide ((j/n+1)*n ≤ j+1) then
      j/n+1 else j/n) = (j+1)/n := by
  by_cases h : n = 0
  · subst n; simp [notZero]
  have p := Nat.pos_of_ne_zero h
  have hb : j < (j/n+1)*n := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  by_cases l : (j/n+1)*n ≤ j+1
  · have e : (j/n+1)*n = j+1 := by omega
    have v : n ∣ j+1 := ⟨j/n+1, by simpa [mul_comm] using e.symm⟩
    simp [notZero,h,l,Nat.succ_div,v]
  · have a : (j+1)/n < j/n+1 := (Nat.div_lt_iff_lt_mul p).mpr (lt_of_not_ge l)
    have g : j/n ≤ (j+1)/n := Nat.div_le_div_right (Nat.le_succ _)
    simpa only [decide_eq_false l,Bool.and_false, Bool.false_eq_true, ite_false, if_false] using
      Nat.le_antisymm g (by omega)

theorem div (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => b i / c i) := by
  refine fold (fun i j => j / c i) h ((Comp.constant h.source 0).congr
    (fun i => by simp)) ?_ ?_
  · let f : Through b → I := fun i => i.1.1
    exact (h.target.pull f).mono (fun i => le_trans (Nat.div_le_self _ _) i.2)
  · intro e r k l
    let f : Before b → I := fun i => i.1.1
    have q := r.trans (g.pull f)
    have v := q.testnz.both ((l.plus1.mul q).le k.plus1)
    exact (v.iteB l.plus1 l).congr (fun i => div_step _ _)

theorem mod (h : Comp x S a b) (g : Comp x S a c) :
    Comp x S a (fun i => b i % c i) := by
  apply (h.sub ((h.div g).mul g)).congr
  intro i
  have l := Nat.mod_add_div (b i) (c i)
  rw [mul_comm]
  omega

theorem size (h : Comp x S a b) :
    Comp x S a (fun i => (b i).size) := by
  let n := fun i => (b i).size
  let w := fun i (j : ℕ) => Bin.pair j (b i / 2^j)
  have e : Comp x S a (fun i => w i 0) :=
    ((Comp.constant h.source 0).pair h).congr (fun i => by simp [w])
  have p : Fits (fun i : Through n => S i.1.1)
      (fun i => w i.1.1 i.1.2) := by
    let f : Through n → I := fun i => i.1.1
    refine ((h.target.pull f).mono ?_).pair ((h.target.pull f).mono ?_)
    · exact fun i => le_trans i.2 (Bin.size_le_self _)
    · exact fun _ => Nat.div_le_self _ _
  have g : Comp x S (fun i => w i 0) (fun i => w i (n i)) := by
    refine loop n w ?_ ?_
    · let f : Before n → Through n := fun i => ⟨i.1,i.2.le⟩
      have r : Comp (fun i : Before n => x i.1.1) (fun i => S i.1.1)
          (fun i => w i.1.1 i.1.2) (fun i => w i.1.1 i.1.2) :=
        Comp.refl (p.pull f)
      exact (r.left.plus1.pair (r.right.div (Comp.constant r.source 2))).congr
        (fun i => by simp [w,pow_succ,Nat.div_div_eq_div_mul])
    · have r : Comp (fun i : Through n => x i.1.1) (fun i => S i.1.1)
          (fun i => w i.1.1 i.1.2) (fun i => w i.1.1 i.1.2) :=
        Comp.refl p
      apply r.right.testnz.congr
      intro i
      by_cases l : i.1.2 < n i.1.1
      · have a : 2^i.1.2 ≤ b i.1.1 := Nat.lt_size.mp l
        simp [notZero,l,Nat.ne_of_gt (Nat.div_pos a (by positivity))]
      · have a := Nat.size_le.mp (le_of_not_gt l)
        simp [notZero,l,Nat.div_eq_of_lt a]
  exact (e.trans g).left

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Little-endian packed buffers. -/
namespace Fifths

namespace Radix
def pack (m : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack m d n + m^n * d n

def get (m u j : ℕ) : ℕ := u / m^j % m

theorem get_lt {m : ℕ} (h : 0 < m) (u j) : get m u j < m :=
  Nat.mod_lt _ h
theorem get_zero (m u : ℕ) : get m u 0 = u%m := by simp [get]
theorem get_succ (m u j : ℕ) : get m u (j+1) = get m (u/m) j := by
  simp only [get,Nat.div_div_eq_div_mul,pow_succ']

theorem pack_lt {m : ℕ} (_h : 0 < m) (d : ℕ → ℕ) (n : ℕ)
    (o : ∀ i < n, d i < m) : pack m d n < m^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have a := ih (fun i l => o i (by omega))
    have b := o n (by omega)
    rw [pack,pow_succ]
    calc
      _ < m^n + m^n * d n := by omega
      _ = m^n * (d n+1) := by ring
      _ ≤ _ := by gcongr; omega

theorem pack_cons (m : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    pack m d (n+1) = d 0 + m * pack m (fun i => d (i+1)) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,pack,pow_succ]
    ring

theorem get_pack {m : ℕ} (h : 0 < m) (d : ℕ → ℕ) (n : ℕ)
    (o : ∀ i < n, d i < m) {i} (l : i < n) :
    get m (pack m d n) i = d i := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    rw [pack_cons]
    cases i with
    | zero =>
      simp [get_zero,Nat.mod_eq_of_lt (o _ (by omega))]
    | succ i =>
      rw [get_succ]
      have e (p) : (d 0 + m*p)/m = p := by
        simp [Nat.add_mul_div_left, h, o 0 (by omega)]
      rw [e]
      exact ih _ (fun k j => o _ (by omega)) (by omega)

theorem pack_get {m : ℕ} (h : 0 < m) (u n : ℕ) (l : u < m^n) :
    pack m (get m u) n = u := by
  induction n generalizing u with
  | zero => simp at l; simp [pack,l]
  | succ n ih =>
    rw [pack_cons,get_zero]
    simp only [get_succ]
    rw [ih _ ((Nat.div_lt_iff_lt_mul h).mpr (by rwa [pow_succ] at l))]
    exact Nat.mod_add_div u m

theorem pack_congr {m n : ℕ} {d e : ℕ → ℕ} (h : ∀ i < n, d i = e i) :
    pack m d n = pack m e n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,h n (by omega), ih (fun i hi => h i (by omega))]

theorem ext {m : ℕ} (h : 0 < m) {u v n : ℕ} (l : u < m^n) (o : v < m^n)
    (p : ∀ i < n, get m u i = get m v i) : u = v :=
  (pack_get h _ _ l).symm.trans ((pack_congr p).trans (pack_get h _ _ o))
end Radix

namespace Comp
open Radix
variable {X I : Type} {x : I → List X} {S a m u b : I → ℕ}

/-- Supplied powers of a computable base are computable when the resulting
integer fits. -/
theorem digit (p : Comp x S a m) (q : Comp x S a u) (h : Comp x S a b)
    (l : Fits S (fun i => m i ^ b i)) :
    Comp x S a (fun i => get (m i) (u i) (b i)) :=
  (q.div (p.pow h l)).mod p

theorem digits (p : Comp x S a m) (q : Comp x S a b)
    (l : Fits S (fun i => m i ^ b i)) (g : ∀ i, 0 < m i)
    (d : I → ℕ → ℕ) (o : ∀ i j, j < b i → d i j < m i)
    (h : ∀ e : Before b → ℕ,
      Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => a i.1.1) →
      Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => i.1.2) →
      Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => d i.1.1 i.1.2)) :
    Comp x S a (fun i => pack (m i) (d i) (b i)) := by
  apply fold (fun i j => pack (m i) (d i) j) q (Comp.constant p.source 0)
  · let f : Through b → I := fun i => i.1.1
    refine (l.pull f).mono (fun i => Nat.le_of_lt ?_)
    exact lt_of_lt_of_le
      (pack_lt (g _) (d (f i)) _ (fun j l => o _ j (lt_of_lt_of_le l i.2)))
      (Nat.pow_le_pow_right (g _) i.2)
  intro e i j k
  let f : Before b → I := fun i => i.1.1
  have h₀ := i.trans (p.pull f)
  have v := h₀.pow j ((l.pull f).mono
    (fun i => Nat.pow_le_pow_right (g _) i.2.le))
  exact k.add (v.mul (h _ i j))
end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths

namespace Entry

theorem code_lt {A : Type} [Fintype A] (a : A) : code a < Fintype.card A :=
  (Fintype.equivFin A a).isLt

theorem code_inj (A : Type) [Fintype A] :
    Function.Injective (code (A := A)) :=
  Fin.val_injective.comp (Fintype.equivFin A).injective

noncomputable def parse (A : Type) [Fintype A] [Nonempty A] (k : ℕ) : A :=
  (Fintype.equivFin A).symm
    ⟨k % Fintype.card A,Nat.mod_lt _ Fintype.card_pos⟩

theorem code_parse (A : Type) [Fintype A] [Nonempty A] (k : ℕ) :
    code (parse A k) = k % Fintype.card A := by simp [code,parse]
@[simp] theorem parse_code {A : Type} [Fintype A] [Nonempty A] (x : A) :
    parse A (code x) = x := by
  apply code_inj A
  rw [code_parse,Nat.mod_eq_of_lt (code_lt x)]
end Entry

/-- Shifted by T into natural-address range; then the block partition
can be computed with unsigned arithmetic. -/
abbrev Square (T : ℕ) := Fin (2*T+1)

namespace Square
def cut (n a : ℕ) : Fin (n+1) := ⟨min n a,Nat.lt_succ_of_le (min_le_left _ _)⟩
@[simp] theorem cut_ok (n a : ℕ) (h : a≤n) : (cut n a).val = a := min_eq_right h
def atDisp (T : ℕ) (q : ℤ) : Square T := cut (2*T) (q+T).toNat
def disp {T : ℕ} (s : Square T) : ℤ := (s.val:ℤ) - T

theorem bounded {T} (s : Square T) : Single.Inside T (disp s) := by
  have h := s.isLt
  unfold Single.Inside disp; omega
theorem disp_at {T : ℕ} (q : ℤ) (h : Single.Inside T q) :
    disp (atDisp T q) = q := by
  unfold Single.Inside at h
  unfold disp atDisp
  rw [cut_ok]
  · omega
  · omega
theorem disp_inj (T : ℕ) : Function.Injective (disp (T:=T)) := by
  intro a b h; unfold disp at h; apply Fin.ext; omega

def adjacent {T : ℕ} (s : Square T) (d : Dir) : Square T :=
  match d with
  | .L => cut (2*T) (s.val-1)
  | .R => cut (2*T) (s.val+1)
  | .N => s
theorem adj {T} (s : Square T) (d : Dir)
    (h : Single.Inside T (disp s + d.delta)) :
    adjacent s d = atDisp T (disp s + d.delta) := by
  apply disp_inj T
  rw [disp_at _ h]
  have v := s.isLt
  unfold Single.Inside disp at h
  unfold disp
  cases d
  · simp only [adjacent,Dir.delta] at *
    rw [cut_ok] <;> omega
  · simp [adjacent]
  · simp only [adjacent,Dir.delta] at *
    rw [cut_ok] <;> omega
end Square

structure Site where
  T : ℕ
  k : ℕ
  positive : 0 < k
  left : Fin (k*k) -- offset to add

namespace Site
open Square
variable (W : Site)

def b := W.k*W.k
theorem b_pos : 0 < W.b := Nat.mul_pos W.positive W.positive
def N := 2*W.T + W.b + 2
def home (s : Square W.T) := (W.left.val+s.val)/W.b
def slot (s : Square W.T) := (W.left.val+s.val)%W.b

theorem home_lt (s : Square W.T) : W.home s < W.N := by
  have a := s.isLt
  have h : W.left.val < W.b := W.left.isLt
  have p := Nat.div_le_self (W.left.val+s.val) W.b
  unfold home N
  omega
theorem slot_lt (s : Square W.T) : W.slot s < W.b := Nat.mod_lt _ W.b_pos

def reach (i j : ℕ) : Bool :=
  decide (W.left.val ≤ i*W.b+j ∧ i*W.b+j ≤ W.left.val+2*W.T)
def pin (i j : ℕ) : Square W.T := cut (2*W.T) ((i*W.b+j)-W.left.val)

theorem packed_index (s : Square W.T) : W.home s*W.b + W.slot s = W.left.val+s.val := by
  unfold home slot
  rw [mul_comm,add_comm,Nat.mod_add_div]
theorem pin_ok (s : Square W.T) :
    W.reach (W.home s) (W.slot s) = true ∧ W.pin (W.home s) (W.slot s) = s := by
  have a := s.isLt
  unfold reach pin
  rw [W.packed_index]
  constructor
  · apply decide_eq_true; omega
  · apply Fin.ext
    rw [cut_ok] <;> omega

theorem backwards (i j : ℕ) (l : j<W.b) (p : W.reach i j = true) :
    W.home (W.pin i j) = i ∧ W.slot (W.pin i j) = j := by
  unfold reach at p
  have o := of_decide_eq_true p
  unfold home slot pin; rw [cut_ok _ _ (by omega)]
  rw [show W.left.val + (i*W.b+j-W.left.val) = j+W.b*i by
    rw [mul_comm W.b]; omega]
  simp [Nat.add_mul_div_left, W.b_pos,Nat.mod_eq_of_lt l,l]
end Site

namespace Single
open Square Entry Radix
variable {X : Type} (M : Single X)

/-- Field of a controller is w(T) bits. Pad cell entries even further,
to match a controller as a whole, for one consistent block radix. -/
def w (T : ℕ) := (2*T + Fintype.card M.Q + Fintype.card M.A + 1).size
def q (T : ℕ) := 2 ^ M.w T
def fields := M.heads+3
def c (T : ℕ) := M.w T * M.fields
def radix (T : ℕ) := 2 ^ M.c T

theorem qpos (T) : 0 < M.q T := by unfold q; positivity
theorem short (T) :
    2*T < M.q T ∧ Fintype.card M.Q ≤ M.q T ∧ Fintype.card M.A ≤ M.q T := by
  unfold q w
  have := Nat.lt_size_self (2*T + Fintype.card M.Q + Fintype.card M.A + 1)
  omega
theorem powers (T) : M.q T ^ M.fields = M.radix T := by
  unfold q radix c; rw [← pow_mul]

theorem rpos (T) : 0 < M.radix T := by unfold radix; positivity
theorem moduli (T) : M.q T ≤ M.radix T := calc
  _ = M.q T ^ 1 := by simp
  _ ≤ M.q T ^ M.fields := Nat.pow_le_pow_right (M.qpos _) (by unfold fields; omega)
  _ = _ := M.powers _

structure Control (T : ℕ) where
  tick : Fin (T+1)
  state : M.Q
  now : Square T
  other : Fin M.heads → Square T

noncomputable def key {T} (c : M.Control T) (i : ℕ) : ℕ :=
  if i=0 then c.tick.val else if i=1 then code c.state else if i=2 then c.now.val
  else if p : i-3 < M.heads then (c.other ⟨i-3,p⟩).val else 0

noncomputable def packCtrl {T} (c : M.Control T) := pack (M.q T) (M.key c) M.fields

noncomputable def parseCtrl (T : ℕ) (z : ℕ) : M.Control T := ⟨cut T (get (M.q T) z 0),
  parse M.Q (get (M.q T) z 1), cut (2*T) (get (M.q T) z 2),
  fun j => cut (2*T) (get (M.q T) z (j.val+3))⟩
theorem key_lt {T} (c : M.Control T) (i) : M.key c i < M.q T := by
  have a := c.now.isLt
  have b := c.tick.isLt
  obtain ⟨h,l,o⟩ := M.short T
  unfold key; split_ifs with _ _ _ p
  · omega
  · exact lt_of_lt_of_le (code_lt _) l
  · omega
  · have := (c.other ⟨_,p⟩).isLt; omega
  · omega
theorem packed_short {T} (c : M.Control T) : M.packCtrl c < M.radix T :=
  lt_of_lt_of_le (pack_lt (M.qpos _) _ _ (fun i _ => M.key_lt c i)) (M.powers T).le

theorem roundtrip {T} (c : M.Control T) : M.parseCtrl T (M.packCtrl c) = c := by
  have e (i : ℕ) (p : i < M.heads+3) :
      get (M.q T) (M.packCtrl c) i = M.key c i :=
    get_pack (M.qpos _) _ _ (fun i _ => M.key_lt c i) p
  have h (n) (p : Fin (n+1)) : cut n p.val = p :=
    Fin.ext (cut_ok _ _ (by have := p.isLt; omega))
  unfold parseCtrl
  rw [e 0 (by omega),e 1 (by omega),e 2 (by omega)]
  have g : (fun j : Fin M.heads => cut (2*T) (get (M.q T) (M.packCtrl c) (j.val+3))) =
      c.other := by
    funext j; have p := j.isLt
    rw [e _ (by omega)]
    simp [key,p,h] -- small index tests
  rw [g]
  simp [key,h]
end Single
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Radix

theorem join_lt {m n a u v : ℕ} (hu : u < m^n) (hv : v < m^a) :
    u + m^n*v < m^(n+a) := by
  rw [pow_add]
  calc
    _ < m^n + m^n*v := by omega
    _ = m^n*(v+1) := by ring
    _ ≤ _ := by gcongr; omega

theorem pack_append (m n a : ℕ) (f : ℕ → ℕ) :
    pack m f (n+a) = pack m f n + m^n * pack m (fun i => f (n+i)) a := by
  induction a with
  | zero => simp [pack]
  | succ k ih =>
    rw [← Nat.add_assoc,pack,ih,pack,pow_add]
    ring

-- Needed to fix first digit pasting a suffix.
theorem get_join_zero (m n u v : ℕ) (h : 0 < n) :
    get m (u + m^n*v) 0 = get m u 0 := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [get_zero,pow_succ',mul_assoc]
    simp
end Radix

/-- A deterministic reference visit touches one selected block. All
bounded state carried between visits, other than the blocks, is a
raw c-bit controller. `k>0`, `b=k*k`; block tapings have at most
b controller-width digits. -/
structure Tour where
  k : ℕ
  c : ℕ
  N : ℕ
  pk : 0 < k
  blocks : 0 < N
  init : ℕ
  tape : ℕ → ℕ
  sel : ℕ → ℕ
  visit : ℕ → ℕ → ℕ × ℕ
  rangeSel : ∀ z, sel z < N

structure Scene where
  ctrl : ℕ
  cells : ℕ → ℕ

namespace Tour
open Radix

variable (D : Tour)
def b := D.k*D.k
def E := D.k+1
def m := 2^D.c
def width := D.c*(D.b+1)
def guessLength := D.c*D.k

theorem m_pos : 0 < D.m := by unfold m; positivity
theorem powers (n : ℕ) : 2^(D.c*n) = D.m^n := by rw [pow_mul]; rfl
theorem k_le : D.k ≤ D.b := Nat.le_mul_of_pos_right _ D.pk

def step (s : Scene) : Scene :=
  let i := D.sel s.ctrl
  let (c,b) := D.visit s.ctrl (s.cells i)
  ⟨c, Function.update s.cells i b⟩
def story (D : Tour) : ℕ → Scene
  | 0 => ⟨D.init,D.tape⟩
  | n+1 => D.step (D.story n)

structure FiniteWords : Prop where
  init : D.init < D.m
  tape : ∀ i, D.tape i < D.m^D.b
  visit : ∀ z B, z < D.m → B < D.m^D.b →
    (D.visit z B).1 < D.m ∧ (D.visit z B).2 < D.m^D.b

theorem ctrl_step (s : Scene) :
    (D.step s).ctrl = (D.visit s.ctrl (s.cells (D.sel s.ctrl))).1 := rfl
theorem cells_step (s : Scene) (j) :
    (D.step s).cells j =
      if D.sel s.ctrl = j then (D.visit s.ctrl (s.cells j)).2 else s.cells j := by
  by_cases h : D.sel s.ctrl = j
  · simp [step,h]
  · simp [step,h,Ne.symm h]
theorem finite_story (g : D.FiniteWords) (n : ℕ) :
    (D.story n).ctrl < D.m ∧ ∀ i, (D.story n).cells i < D.m^D.b := by
  induction n with
  | zero => exact ⟨g.init,g.tape⟩
  | succ n ih =>
    rw [story]
    refine ⟨(g.visit _ _ ih.1 (ih.2 _)).1, fun i => ?_⟩
    rw [cells_step]
    split
    · exact (g.visit _ _ ih.1 (ih.2 _)).2
    · exact ih.2 i

/-- Proposed transcript Z has controller at each digit. Scan local
block i from block data B. Continue applying the visits even on a
failed test. Normalize initial B (no-op on semantic arguments). -/
def replayStep (i Z j : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  let d := get D.m Z j
  if D.sel d = i then
    let t := D.visit d s.1
    (t.2,s.2 && decide (t.1 = get D.m Z (j+1)))
  else s

def replay (D : Tour) (i Z B : ℕ) : ℕ → ℕ × Bool
  | 0 => (B % D.m^D.b,true)
  | n+1 => D.replayStep i Z n (D.replay i Z B n)

theorem replay_lt (g : D.FiniteWords) (i Z B n : ℕ) :
    (D.replay i Z B n).1 < D.m^D.b := by
  induction n with
  | zero =>
    apply Nat.mod_lt
    exact pow_pos D.m_pos _
  | succ n ih =>
    simp only [replay,replayStep]
    split
    · exact (g.visit _ _ (get_lt D.m_pos _ _) ih).2
    · exact ih

/-- Offered replay from step t. Predicates need only check
each block separately. -/
def agrees (Z t n : ℕ) : Prop :=
  ∀ j ≤ n, get D.m Z j = (D.story (t+j)).ctrl

def replayOn (i Z t n : ℕ) := D.replay i Z ((D.story t).cells i) n

theorem replay_true (g : D.FiniteWords) {Z t} (n) (h : D.agrees Z t n) (i) :
    D.replayOn i Z t n = ((D.story (t+n)).cells i,true) := by
  induction n with
  | zero =>
    simp [replayOn,replay,Nat.mod_eq_of_lt ((D.finite_story g t).2 i)]
  | succ n ih =>
    have H : D.replayOn i Z t n = ((D.story (t+n)).cells i,true) :=
      ih fun j l => h j (by omega)
    unfold replayOn at *
    rw [replay,H]
    simp only [replayStep,h n (by omega), h (n+1) (by omega),
      story,cells_step,ctrl_step]
    split <;> rename_i e
    · simp [e]
    · simp [e]

theorem passes_agree (g : D.FiniteWords) {Z t n} (q : get D.m Z 0 = (D.story t).ctrl)
    (h : ∀ i < D.N, (D.replayOn i Z t n).2 = true) : D.agrees Z t n := by
  induction n with
  | zero =>
    intro j l
    have : j=0 := by omega
    subst j; simpa using q
  | succ n ih =>
    have f : D.agrees Z t n := by
      refine ih fun i r => ?_
      have e := h i r
      simp only [replayOn,replay,replayStep] at e
      split at e <;> rename_i l
      · exact ((Bool.and_eq_true ..).mp e).1
      · exact e
    intro j r
    by_cases e : j≤n
    · exact f j e
    rw [show j=n+1 by omega,← Nat.add_assoc,story,ctrl_step]
    let c := get D.m Z n
    let i := D.sel c
    have y := h i (D.rangeSel c)
    have m := D.replay_true g n f i
    have l : D.replay i Z ((D.story t).cells i) n = _ := m
    unfold replayOn at y
    rw [replay, l] at y
    have b : (D.visit c ((D.story (t+n)).cells i)).1 = get D.m Z (n+1) := by
      simpa [replayStep,i,c] using y
    rw [← f n le_rfl]
    exact b.symm

/-- Epoch prefix history stores n+1 controllers beginning at
visit-number t. -/
def log (t n : ℕ) : ℕ :=
  pack D.m (fun i => (D.story (t+i)).ctrl) (n+1)
theorem log_lt (g : D.FiniteWords) (t n) : D.log t n < D.m^(n+1) :=
  pack_lt D.m_pos _ _ (fun _i _ => (D.finite_story g _).1)
theorem log_agrees (g : D.FiniteWords) (t n) : D.agrees (D.log t n) t n :=
  fun _i h => get_pack D.m_pos _ _ (fun _i _ => (D.finite_story g _).1)
    (Nat.lt_succ_of_le h)
theorem agrees_log (g : D.FiniteWords) {Z t n} (h : Z < D.m^(n+1))
    (o : D.agrees Z t n) : D.log t n = Z := by
  refine Radix.ext D.m_pos (D.log_lt g _ _) h (fun i p => ?_)
  rw [D.log_agrees g t n i (by omega), o i (by omega)]

def suffix (t n : ℕ) : ℕ :=
  pack D.m (fun i => (D.story (t+(n+1+i))).ctrl) D.k
theorem suffix_lt (g : D.FiniteWords) (t n) :
    D.suffix t n < D.m^D.k :=
  pack_lt D.m_pos _ _ (fun _i _ => (D.finite_story g _).1)
theorem log_extend (t n : ℕ) :
    D.log t (n+D.k) = D.log t n + D.m^(n+1) * D.suffix t n := by
  unfold log suffix
  rw [show n+D.k+1 = n+1+D.k by omega,pack_append]
end Tour
end Fifths

end OAI
end
end

section
section
namespace OAI

/-!
Local/global correspondence for a visit. Work in addresses
[0,2T]. Arithmetic for neighboring positions saturates on raw calls,
though it won't clamp an in-budget move on the represented trajectory.
Run locally through the cap when halted too (advancing only tick).
-/
namespace Fifths.Single
open Radix Square Entry
variable {X : Type} (M : Single X)

def capture (T : ℕ) (n : ℕ) (s : M.At) : M.Control T :=
  ⟨cut T n,s.state,atDisp T s.tape.pos,fun j => atDisp T (s.ro j)⟩

noncomputable def glimpse (W : Site) (l : ℤ → M.A) (i j : ℕ) : ℕ :=
  code (if W.reach i j then l (disp (W.pin i j)) else Entry.parse M.A 0)
noncomputable def stored (W : Site) (l : ℤ → M.A) (i : ℕ) :=
  pack (M.radix W.T) (fun j => M.glimpse W l i j) W.b

noncomputable def view (x : List X) (W : Site) (n : ℕ) : Scene :=
  let s := M.atTime x n
  ⟨M.packCtrl (M.capture W.T n s), M.stored W s.tape.sym⟩

noncomputable def refresh (W : Site) (B j : ℕ) (a : M.A) :=
  pack (M.radix W.T) (fun i => if i=j then code a else get (M.radix W.T) B i) W.b

noncomputable def localTable (x : List X) (W : Site) (c : M.Control W.T) (B : ℕ) :=
  M.move c.state
    (parse M.A (get (M.radix W.T) B (W.slot c.now)))
    (fun j => M.sensor x (some j) (disp (c.other j)))
def traceCtrl {T} (c : M.Control T) (a : SingleAct M.Q M.A M.heads) :
    M.Control T :=
  ⟨cut T (c.tick.val+1), a.out, adjacent c.now a.write.dir,
   fun j => adjacent (c.other j) (a.others j)⟩

noncomputable def localStep (x : List X) (W : Site) (i : ℕ) (s : ℕ × ℕ) :
    ℕ × ℕ :=
  let c := M.parseCtrl W.T s.1
  let a := M.localTable x W c s.2
  if c.tick.val < W.T ∧ W.home c.now = i then
    (M.packCtrl (M.traceCtrl c a),M.refresh W s.2 (W.slot c.now) a.write.sym)
  else s

noncomputable def chooseBlock (W : Site) (z : ℕ) :=
  W.home (M.parseCtrl W.T z).now

noncomputable def sweep (M : Single X) (x : List X) (W : Site) (z B : ℕ) :
    ℕ → ℕ × ℕ
  | 0 => (z,B)
  | n+1 => M.localStep x W (M.chooseBlock W z) (M.sweep x W z B n)
noncomputable def tour (x : List X) (W : Site) : Tour where
  k := W.k
  c := M.c W.T
  N := W.N
  pk := W.positive
  blocks := by unfold Site.N; omega
  init := (M.view x W 0).ctrl
  tape := (M.view x W 0).cells
  sel := M.chooseBlock W
  rangeSel z := W.home_lt _
  visit := fun z b => M.sweep x W z b W.T

theorem sym_lt (T : ℕ) (s : M.A) : Entry.code s < M.radix T :=
  lt_of_lt_of_le (Entry.code_lt s) ((M.short T).2.2.trans (M.moduli T))
theorem stored_lt (W : Site) (s : ℤ → M.A) (i : ℕ) :
    M.stored W s i < M.radix W.T ^ W.b :=
  pack_lt (M.rpos _) _ _ (fun _ _ => M.sym_lt _ _)
theorem refresh_lt (W : Site) (s i) (a : M.A) :
    M.refresh W s i a < M.radix W.T ^ W.b := by
  apply pack_lt (M.rpos _)
  intro j _
  split
  · exact M.sym_lt _ a
  · exact get_lt (M.rpos _) _ _

theorem sweep_bounded (W : Site) (x : List X) (z B : ℕ) (n)
    (l : z<M.radix W.T) (p : B<M.radix W.T^W.b) :
    (M.sweep x W z B n).1 < M.radix W.T ∧ (M.sweep x W z B n).2 < M.radix W.T^W.b := by
  induction n with
  | zero => exact ⟨l,p⟩
  | succ n ih =>
    simp only [sweep,localStep]
    split
    · exact ⟨M.packed_short _,M.refresh_lt ..⟩
    · exact ih

theorem tour_bounded (x : List X) (W : Site) :
    (M.tour x W).FiniteWords :=
  ⟨M.packed_short _,fun i => M.stored_lt _ _ i,fun z B => M.sweep_bounded W x z B W.T⟩

-- Write correctness
theorem rep_sym (W : Site) (f : ℤ → M.A) (p : Square W.T) :
    get (M.radix W.T) (M.stored W f (W.home p)) (W.slot p) =
      code (f (disp p)) := by
  rw [stored,get_pack (M.rpos _) (fun j => M.glimpse W f (W.home p) j) _ (fun _ _ => M.sym_lt _ _) (W.slot_lt p)]
  simp [glimpse,(W.pin_ok p).1,(W.pin_ok p).2]

theorem rep_write (W : Site) (f : ℤ → M.A) (p : Square W.T) (s : M.A) (i : ℕ) :
    M.stored W (Function.update f (disp p) s) i =
      if W.home p = i then M.refresh W (M.stored W f i) (W.slot p) s
      else M.stored W f i := by
  classical
  have e (j l : ℕ) (h : l < W.b) (o : W.reach j l = true)
      (u : disp (W.pin j l) = disp p) :
      W.home p = j ∧ W.slot p = l := by
    rw [← Square.disp_inj W.T u]
    exact W.backwards j l h o
  split
  next h =>
    subst i
    apply pack_congr
    intro l g
    by_cases b : l = W.slot p
    · subst l
      simp [glimpse, (W.pin_ok p).1, (W.pin_ok p).2]
    · simp only [stored,b,↓reduceIte,get_pack (M.rpos _) (fun j => M.glimpse W f (W.home p) j) _
        (fun _ _ => M.sym_lt _ _) g]
      unfold glimpse
      split <;> rename_i a
      · rw [Function.update_of_ne (fun u => b (e _ _ g a u).2.symm)]
      · rfl
  next q =>
    apply pack_congr
    intro l g
    unfold glimpse
    split <;> rename_i b
    · rw [Function.update_of_ne (fun u => q (e i l g b u).1)]
    · rfl

def seenPos (x : List X) (T n : ℕ) : Square T :=
  atDisp T (M.atTime x n).tape.pos
def place (x : List X) (W : Site) (n : ℕ) :=
  W.home (M.seenPos x W.T n)
theorem so_select (x : List X) (W : Site) (n) :
    M.chooseBlock W (M.view x W n).ctrl = M.place x W n := by
  simp [chooseBlock,view,M.roundtrip,place,capture,seenPos]
theorem seenBack (x : List X) {n T : ℕ} (h : n ≤ T) :
    disp (M.seenPos x T n) = (M.atTime x n).tape.pos := by
  apply disp_at
  have g := (M.nearby x n).1
  unfold Inside at *
  omega

/-- Single capped_oai step from the representation, selected block in
work space. -/
theorem realize (x : List X) (W : Site) (n i : ℕ) (l : n < W.T)
    (h : M.place x W n = i) :
    M.localStep x W i ((M.view x W n).ctrl,(M.view x W n).cells i) =
       ((M.view x W (n+1)).ctrl,(M.view x W (n+1)).cells i)
    ∧ ∀ j, j ≠ i → (M.view x W n).cells j = (M.view x W (n+1)).cells j := by
  subst i
  let v := M.atTime x n
  let u := M.seenPos x W.T n
  let c := M.capture W.T n v
  let a := M.move v.state v.tape.see (fun j => M.sensor x (some j) (v.ro j))
  let d := M.atTime x (n+1)
  have p : disp u = v.tape.pos := M.seenBack x l.le
  have e : M.localTable x W c ((M.view x W n).cells (M.place x W n)) = a := by
    have q : ∀ j, disp (c.other j) = v.ro j := by
      intro j; apply disp_at
      have y := (M.nearby x n).2 j
      change Inside n _ at y
      dsimp [v]; unfold Inside at *; omega
    change M.move v.state
      (Entry.parse _ (get _ (M.stored W v.tape.sym (W.home u)) (W.slot u)))
      (fun j => M.sensor x (some j) (disp (c.other j))) = _
    simp only [M.rep_sym,Entry.parse_code,q,p]
    rfl
  have ct : c.tick.val = n := cut_ok _ _ l.le
  have v' : M.traceCtrl c a = M.capture W.T (n+1) d := by
    have q : ∀ j, disp (c.other j) = v.ro j := by
      intro j; apply disp_at
      have y := (M.nearby x n).2 j
      dsimp [v]; unfold Inside at *; omega
    have b : adjacent c.now a.write.dir = atDisp W.T d.tape.pos := by
      change adjacent u _ = atDisp W.T _
      rw [adj]
      · rw [p]; rfl
      rw [p]
      change Inside W.T d.tape.pos
      have y := (M.nearby x (n+1)).1
      dsimp [d]; unfold Inside at *; omega
    have g : ∀ j, adjacent (c.other j) (a.others j) = atDisp W.T (d.ro j) := by
      intro j; rw [adj]
      · rw [q]; rfl
      rw [q]
      change Inside W.T (d.ro j)
      have y := (M.nearby x (n+1)).2 j
      dsimp [d]; unfold Inside at *; omega
    simp only [traceCtrl,capture,b,g,ct]
    rfl
  have y (j : ℕ) :
      (M.view x W (n+1)).cells j = if M.place x W n = j then
        M.refresh W ((M.view x W n).cells j) (W.slot c.now) a.write.sym
        else (M.view x W n).cells j := by
    have g := M.rep_write W v.tape.sym u a.write.sym j
    rw [p] at g
    exact g
  constructor
  · have g : M.parseCtrl W.T (M.view x W n).ctrl = c := M.roundtrip c
    dsimp only [localStep]
    rw [g,e,ite_eq_left (And.intro (ct.trans_lt l) (show W.home c.now = M.place x W n from rfl)),y,ite_eq_left rfl,v']
    rfl
  intro j g
  rw [y,ite_eq_right g.symm]
end Fifths.Single

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Scan

def all (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => all p n && p n

theorem all_iff (p : ℕ → Bool) (n) : all p n = true ↔ ∀ j < n, p j = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨a,b⟩ j l
      by_cases e : j < n
      · exact a _ e
      · rw [show j = n by omega]
        exact b
    · exact fun a => ⟨fun j e => a _ (by omega), a n (by omega)⟩

def pick (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p n then n else pick p n

theorem pick_le (p : ℕ → Bool) (n) : pick p n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pick]; split <;> omega

theorem pick_spec (p : ℕ → Bool) (n) (e : ∃ j < n, p j = true) :
    pick p n < n ∧ p (pick p n) = true := by
  induction n with
  | zero => simp at e
  | succ n ih =>
    unfold pick
    split
    next h => exact ⟨by omega,h⟩
    next h =>
      suffices g : ∃ j < n, p j = true from ⟨by have := (ih g).1; omega,(ih g).2⟩
      obtain ⟨j,a,b⟩ := e
      refine ⟨j,?_,b⟩
      by_contra! v
      have l : j = n := by omega
      subst j
      contradiction

end Scan

namespace Comp
variable {X I : Type} {x : I → List X} {S a b : I → ℕ}

theorem scanAll (p : I → ℕ → Bool) (q : Comp x S a b)
    (h : ∀ e : Before b → ℕ, Comp (fun i => x i.1.1) (fun i => S i.1.1) e
       (fun i => a i.1.1) → Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => i.1.2)
       → Comp (fun i => x i.1.1) (fun i => S i.1.1) e
         (fun i => (p i.1.1 i.1.2).toNat)) :
    Comp x S a (fun i => (Scan.all (p i) (b i)).toNat) := by
  apply fold (fun i j => (Scan.all (p i) j).toNat) q
    (Comp.constant q.source 1)
  · exact (Fits.const _ 1).mono (fun _ => Bool.toNat_le _)
  · intro e i j r
    exact r.both (h e i j)

theorem scanPick (p : I → ℕ → Bool) (q : Comp x S a b)
    (h : ∀ e : Before b → ℕ, Comp (fun i => x i.1.1) (fun i => S i.1.1) e
       (fun i => a i.1.1) → Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => i.1.2)
       → Comp (fun i => x i.1.1) (fun i => S i.1.1) e
         (fun i => (p i.1.1 i.1.2).toNat)) :
    Comp x S a (fun i => Scan.pick (p i) (b i)) := by
  apply fold (fun i j => Scan.pick (p i) j) q
    (Comp.constant q.source 0)
  · let f : Through b → I := fun i => i.1.1
    exact (q.target.pull f).mono (fun i => (Scan.pick_le _ _).trans i.2)
  · intro e i j r
    exact (h e i j).iteB j r
end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-!
Any characteristic works with the unambiguous selectors below; use a
prime field with a uniform binary computation of its modulus. Supplies
a bit-space certificate for field arithmetic and folds that retain only
residues.
-/
namespace Fifths

structure Modulus where
  n : ℕ
  prime : n.Prime

namespace Modulus
variable (P : Modulus)
instance : Fact P.n.Prime := ⟨P.prime⟩

abbrev K := ZMod P.n
theorem bound : 1 < P.n := P.prime.one_lt
theorem pos : 0 < P.n := P.prime.pos

def weight (d : ℕ) (u : P.K) : P.K :=
  -(u ^ (P.n - 1 - d))

-- Need a uniform computation yielding a modulus with Δ < p-1.
def divisorsOK (p : ℕ) (m : ℕ) : Bool :=
  !(decide (2 ≤ m) && decide (p % m = 0))

def isPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && Scan.all (divisorsOK p) p
theorem isPrime_iff (p : ℕ) : isPrime p = true ↔ p.Prime := by
  rw [isPrime, Bool.and_eq_true, Scan.all_iff, Nat.prime_def_lt']
  simp only [decide_eq_true_eq,divisorsOK,Bool.not_eq_true', Bool.and_eq_false_imp,
    decide_eq_false_iff_not]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h i l r d
    exact h i r l (Nat.mod_eq_zero_of_dvd d)
  · intro h i l r d
    exact h i r l (Nat.dvd_of_mod_eq_zero d)

def rangeSize (d : ℕ) := 2*(d+1) + 1
def accepted (d p : ℕ) : Bool :=
  decide (d+1 < p) && isPrime p
theorem found (d : ℕ) :
    Scan.pick (accepted d) (rangeSize d) < rangeSize d ∧
      accepted d (Scan.pick (accepted d) (rangeSize d)) = true := by
  obtain ⟨p,a,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul (d+1) (by omega)
  exact Scan.pick_spec _ _ ⟨p, by unfold rangeSize; omega, by simp [accepted,l,isPrime_iff,a]⟩

def chosen (d : ℕ) : Modulus :=
  let p := Scan.pick (accepted d) (rangeSize d)
  ⟨p, (isPrime_iff _).mp ((Bool.and_eq_true _ _).mp ((found d).2)).2⟩
theorem chosen_large (d : ℕ) : d+1 < (chosen d).n := by
  have h := (found d).2
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1
theorem chosen_small (d : ℕ) : (chosen d).n < rangeSize d := (found d).1
end Modulus

namespace Comp
open Modulus
variable {I X : Type} {x : I → List X} {S a b d : I → ℕ}

theorem primality (h : Comp x S a b) :
    Comp x S a (fun i => (isPrime (b i)).toNat) := by
  refine ((Comp.constant h.source 2).le h).both (scanAll (fun i => divisorsOK (b i)) h ?_)
  intro e p r
  let f : Before b → I := fun i => i.1.1
  exact flip (((Comp.constant p.source 2).le r).both
    (((p.trans (h.pull f)).mod r).eq (Comp.constant p.source 0)))

theorem chosenN (h : Comp x S a d) :
    Comp x S a (fun i => (chosen (d i)).n) := by
  have r : Comp x S a (fun i => rangeSize (d i)) :=
    ((Comp.constant h.source 2).mul h.plus1).plus1
  refine scanPick (fun i => accepted (d i)) r ?_
  intro e i j
  let f : Before (fun i => rangeSize (d i)) → I := fun i => i.1.1
  exact (((i.trans (h.pull f)).plus1.lt j).both j.primality)

-- Field operations uniformly in the modulus. Even pow doesn't
-- materialize an ordinary integer power before reduction.
variable {P : I → Modulus} {v w : ∀ i : I, (P i).K}

theorem fitElement (h : Fits S (fun i => (P i).n)) (v : ∀ i : I, (P i).K) :
    Fits S (fun i => (v i).val) :=
  h.mono (fun _ => (ZMod.val_lt _).le)

theorem valCast (p : Comp x S a (fun i => (P i).n)) (q : Comp x S a b) :
    Comp x S a (fun i => (b i : (P i).K).val) :=
  (q.mod p).congr (fun _i => (ZMod.val_natCast _ _).symm)

theorem valZero (p : Comp x S a (fun i => (P i).n)) :
    Comp x S a (fun i => (0 : (P i).K).val) :=
  (Comp.constant p.source 0).congr (fun i => by simp)
theorem valOne (p : Comp x S a (fun i => (P i).n)) :
    Comp x S a (fun i => (1 : (P i).K).val) :=
  (p.valCast (Comp.constant p.source 1)).congr (fun i => by simp)

theorem fieldAdd (p : Comp x S a (fun i => (P i).n))
    (h : Comp x S a (fun i => (v i).val)) (q : Comp x S a (fun i => (w i).val)) :
    Comp x S a (fun i => (v i + w i).val) :=
  ((h.add q).mod p).congr (fun _i => (ZMod.val_add ..).symm)

theorem fieldNeg (p : Comp x S a (fun i => (P i).n))
    (h : Comp x S a (fun i => (v i).val)) :
    Comp x S a (fun i => (-v i).val) := by
  refine ((p.sub h).mod p).congr (fun i => ?_)
  by_cases e : v i = 0
  · simp [e]
  have : NeZero (v i) := ⟨e⟩
  have o : (v i).val ≠ 0 := by simpa using e
  have t := (P i).pos
  simp [ZMod.val_neg_of_ne_zero,Nat.mod_eq_of_lt (show
    (P i).n - (v i).val < (P i).n by omega)]

theorem fieldSub (p : Comp x S a (fun i => (P i).n))
    (h : Comp x S a (fun i => (v i).val)) (q : Comp x S a (fun i => (w i).val)) :
    Comp x S a (fun i => (v i - w i).val) :=
  (fieldAdd p h (fieldNeg p q)).congr (fun i => by simp [sub_eq_add_neg])

theorem fieldMul (p : Comp x S a (fun i => (P i).n))
    (h : Comp x S a (fun i => (v i).val)) (q : Comp x S a (fun i => (w i).val)) :
    Comp x S a (fun i => (v i * w i).val) :=
  ((h.mul q).mod p).congr (fun _i => (ZMod.val_mul ..).symm)

theorem fieldPow (p : Comp x S a (fun i => (P i).n))
    (h : Comp x S a (fun i => (v i).val)) (q : Comp x S a b) :
    Comp x S a (fun i => (v i ^ b i).val) := by
  refine fold (fun i j => (v i ^ j).val) q ((valOne p).congr (fun i => by simp)) ?_ ?_
  · let f : Through b → I := fun i => i.1.1
    exact fitElement (P := fun i => P (f i)) (p.target.pull f) _
  · intro e i j r
    let f : Before b → I := fun i => i.1.1
    exact (fieldMul (P := fun i => P (f i)) (i.trans (p.pull f)) r
      (i.trans (h.pull f))).congr (fun i => by simp [pow_succ,f])

-- Summation and product of field-valued procedures. Scratch reused.
open Finset
variable (u : ∀ i : I, ℕ → (P i).K)

theorem fieldSum (p : Comp x S a (fun i => (P i).n)) (q : Comp x S a b)
    (h : ∀ e : Before b → ℕ, Comp (fun i => x i.1.1) (fun i => S i.1.1) e
       (fun i => a i.1.1) → Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => i.1.2)
       → Comp (fun i => x i.1.1) (fun i => S i.1.1) e
         (fun i => (u i.1.1 i.1.2).val)) :
    Comp x S a (fun i => (∑ j ∈ range (b i), u i j).val) := by
  apply fold (fun i j => (∑ k ∈ range j, u i k).val) q
    ((valZero p).congr (fun i => by simp))
  · let f : Through b → I := fun i => i.1.1
    exact fitElement (P := fun i => P (f i)) (p.target.pull f) _
  · intro e i j r
    let f : Before b → I := fun i => i.1.1
    exact (fieldAdd (P := fun i => P (f i)) (i.trans (p.pull f)) r
      (h e i j)).congr (fun i => by simp [sum_range_succ])

theorem fieldProd (p : Comp x S a (fun i => (P i).n)) (q : Comp x S a b)
    (h : ∀ e : Before b → ℕ, Comp (fun i => x i.1.1) (fun i => S i.1.1) e
       (fun i => a i.1.1) → Comp (fun i => x i.1.1) (fun i => S i.1.1) e (fun i => i.1.2)
       → Comp (fun i => x i.1.1) (fun i => S i.1.1) e
         (fun i => (u i.1.1 i.1.2).val)) :
    Comp x S a (fun i => (∏ j ∈ range (b i), u i j).val) := by
  apply fold (fun i j => (∏ k ∈ range j, u i k).val) q
    ((valOne p).congr (fun i => by simp))
  · let f : Through b → I := fun i => i.1.1
    exact fitElement (P := fun i => P (f i)) (p.target.pull f) _
  · intro e i j r
    let f : Before b → I := fun i => i.1.1
    exact (fieldMul (P := fun i => P (f i)) (i.trans (p.pull f)) r
      (h e i j)).congr (fun i => by simp [prod_range_succ])

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Modulus
variable (P : Modulus)
open Polynomial Finset

-- Use weights over the whole field (simpler than general Lagrange
-- weights). Enumerate by residue code.
theorem sum_code (f : P.K → P.K) :
    ∑ i ∈ range P.n, f (i : P.K) = ∑ x : P.K, f x := by
  classical
  refine sum_bij (fun a _ => (a : P.K)) ?_ ?_ ?_ ?_
  · simp
  · intro a i b j h
    exact (ZMod.val_natCast_of_lt (mem_range.mp i)).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (mem_range.mp j)))
  · intro b _
    exact ⟨b.val,mem_range.mpr b.val_lt,ZMod.natCast_zmod_val b⟩
  · simp

theorem sum_at_top : ∑ x : P.K, x ^ (P.n-1) = -1 := by
  classical
  have h (x : P.K) : x ^ (P.n-1) = 1 - if x = 0 then 1 else 0 := by
    by_cases g : x = 0
    · subst x; have a := P.bound; simp [show P.n-1 ≠ 0 by omega]
    · simp [ZMod.pow_card_sub_one_eq_one g,g]
  simp [h,sum_sub_distrib,K,ZMod.card]

theorem dot_mono {d i : ℕ} (p : d+1 < P.n) (l : i ≤ d) :
    ∑ x : P.K, P.weight d x * x ^ i = if d=i then 1 else 0 := by
  simp_rw [weight, neg_mul, ← pow_add, sum_neg_distrib]
  by_cases e : d = i
  · rw [ite_eq_left e, show P.n-1-d+i = P.n-1 by omega,P.sum_at_top]
    simp
  rw [ite_eq_right e, FiniteField.sum_pow_lt_card_sub_one]
  · simp
  · change P.n-1-d+i < Fintype.card (ZMod P.n) - 1
    rw [ZMod.card]
    omega

theorem extract {d} (g : Polynomial P.K) (o : g.natDegree ≤ d)
    (h : d+1 < P.n) :
    (∑ i ∈ range P.n, P.weight d (i : P.K) * g.eval (i : P.K)) =
      g.coeff d := by
  rw [P.sum_code (fun x => P.weight d x * g.eval x)]
  have hg : g.natDegree < d+1 := Nat.lt_succ_of_le o
  calc
    _ = ∑ i ∈ range (d+1), g.coeff i * (∑ x : P.K, P.weight d x*x^i) := by
      simp_rw [eval_eq_sum_range' hg,mul_sum]
      rw [sum_comm]
      simp [mul_left_comm]
    _ = ∑ i ∈ range (d+1), g.coeff i * (if d=i then 1 else 0) := by
      refine sum_congr rfl (fun i l => ?_)
      rw [dot_mono P h (Nat.le_of_lt_succ (mem_range.mp l))]
    _ = _ := by simp

/-- `Line d f v`: f fits a low-degree polynomial with coefficient v at d. -/
def Line (d : ℕ) (f : P.K → P.K) (v : P.K) : Prop :=
  ∃ g : Polynomial P.K, g.natDegree ≤ d ∧ g.coeff d = v ∧ ∀ x, g.eval x = f x

namespace Line
variable {P} {d m : ℕ} {f g : P.K → P.K} {u v : P.K}
theorem zero (P : Modulus) (d : ℕ) : P.Line d (fun _ => 0) 0 := by
  exact ⟨0,by simp⟩
theorem constant (u : P.K) : P.Line 0 (fun _ => u) u := by
  exact ⟨C u,by simp⟩
theorem lin (a b : P.K) : P.Line 1 (fun x => a+x*b) b := by
  refine ⟨C b * X + C a, natDegree_linear_le, ?_⟩
  constructor
  · simp
  · intro x; simp only [eval_add,eval_mul,eval_C,eval_X] <;> ring
theorem mul (p : P.Line d f u) (q : P.Line m g v) :
    P.Line (d+m) (fun x => f x * g x) (u*v) := by
  obtain ⟨a,h,r,l⟩ := p
  obtain ⟨b,i,s,t⟩ := q
  exact ⟨a*b,natDegree_mul_le_of_le h i,
    by rw [coeff_mul_add_eq_of_natDegree_le h i,r,s], by simp [l,t]⟩
theorem kMul (h : P.Line d f u) (v : P.K) : P.Line d (fun x => f x*v) (u*v) :=
  h.mul (constant v)
theorem add (p : P.Line d f u) (q : P.Line d g v) :
    P.Line d (fun x => f x + g x) (u+v) := by
  obtain ⟨a,h,r,l⟩ := p
  obtain ⟨b,i,s,t⟩ := q
  exact ⟨a+b,natDegree_add_le_of_degree_le h i,by simp [r,s],by simp [l,t]⟩
theorem sub (p : P.Line d f u) (q : P.Line d g v) :
    P.Line d (fun x => f x - g x) (u-v) := by
  obtain ⟨b,i,s,t⟩ := q
  have e : P.Line d (fun x => -g x) (-v) :=
    ⟨-b,by simp_all⟩
  simpa only [sub_eq_add_neg] using p.add e

theorem sums {f : ℕ → P.K → P.K} {v : ℕ → P.K} (n : ℕ)
    (p : ∀ i, P.Line d (f i) (v i)) :
    P.Line d (fun x => ∑ i ∈ range n, f i x) (∑ i ∈ range n, v i) := by
  induction n with
  | zero => simpa using Line.zero P d
  | succ n ih => simpa [sum_range_succ] using ih.add (p n)
theorem prods {f : ℕ → P.K → P.K} {v : ℕ → P.K} (n : ℕ)
    (p : ∀ i, P.Line d (f i) (v i)) :
    P.Line (n*d) (fun x => ∏ i ∈ range n, f i x) (∏ i ∈ range n, v i) := by
  induction n with
  | zero => simpa using (Line.constant (1 : P.K))
  | succ n ih => simpa [prod_range_succ,add_mul] using ih.mul (p n)

theorem evaluate (p : P.Line d f u) (h : d+1 < P.n) :
    (∑ i ∈ range P.n, P.weight d (i : P.K) * f (i : P.K)) = u := by
  obtain ⟨r,l,a,b⟩ := p
  simp_rw [← b, extract P r l h,a]
end Line

open Radix

/-- Vec is allowed to have "ghost" coordinates above the finite width.
Every packed access uses just first d+1 coordinates. Gives less
cast-burdened proofs about loops. The actual registers store only the
charged coordinates. -/
abbrev Vec := ℕ → P.K

def augBit (d u i : ℕ) : ℕ :=
  if i < d then get 2 u i else if i=d then 1 else 0

def aug (d u : ℕ) : P.Vec := fun i => augBit d u i

def chooseCoord (d u : ℕ) (v : P.Vec) (i : ℕ) : P.K :=
  if get 2 u i = 1 then v i else v d - v i

def basis (d u : ℕ) (v : P.Vec) : P.K :=
  ∏ i ∈ range d, P.chooseCoord d u v i

/-- Single fully augmented Boolean-word lookup. Compute
word-valued rules coordinate by coordinate this way. -/
def extWord (d : ℕ) (f : ℕ → P.K) (v : P.Vec) : P.K :=
  ∑ u ∈ range (2^d), P.basis d u v * f u
def extTwo (d : ℕ) (f : ℕ → ℕ → P.K) (v w : P.Vec) : P.K :=
  P.extWord d (fun u => P.extWord d (f u) w) v

def shift (v w : P.Vec) (x : P.K) : P.Vec := fun i => v i + x*w i

theorem basis_kronecker (d u w : ℕ) (a : u < 2^d) (b : w < 2^d) :
    P.basis d u (P.aug d w) = if u=w then 1 else 0 := by
  have h (i : ℕ) (l : i < d) :
      P.chooseCoord d u (P.aug d w) i =
        if get 2 u i = get 2 w i then 1 else 0 := by
    have q (a : ℕ) : get 2 a i = 1 ∨ get 2 a i = 0 := by
      have := get_lt (m := 2) (by omega) a i
      omega
    cases q u with
    | inl t => simp [chooseCoord,t,aug,augBit,l]; rcases q w with t|t <;> simp [t]
    | inr t => rcases q w with r|r <;> simp [chooseCoord,t,r,aug,augBit,l]
  by_cases p : u=w
  · unfold basis
    rw [ite_eq_left p]
    apply prod_eq_one
    exact fun i l => by rw [h i (mem_range.mp l),p]; simp
  · have s : ∃ i < d, get 2 u i ≠ get 2 w i := by
      by_contra! e
      exact p (Radix.ext (by omega) a b e)
    obtain ⟨i,l,m⟩ := s
    unfold basis
    rw [ite_eq_right p]
    exact prod_eq_zero (mem_range.mpr l) (by simp [h i l,m])

theorem extWord_aug (d : ℕ) (f : ℕ → P.K) (u : ℕ) (h : u<2^d) :
    P.extWord d f (P.aug d u) = f u := by
  unfold extWord
  rw [sum_eq_single_of_mem u (mem_range.mpr h)]
  · simp [P.basis_kronecker d u u h h]
  · intro v l e; simp [P.basis_kronecker d v u (mem_range.mp l) h,e]

theorem extTwo_aug (d : ℕ) (f : ℕ → ℕ → P.K) (u v : ℕ) (h : u < 2^d) (g : v < 2^d) :
    P.extTwo d f (P.aug d u) (P.aug d v) = f u v := by simp [extTwo,extWord_aug,h,g]

theorem basis_shift (d u : ℕ) (v w : P.Vec) :
    P.Line d (fun x => P.basis d u (P.shift v w x)) (P.basis d u w) := by
  suffices h : ∀ i, P.Line 1 (fun x => P.chooseCoord d u (P.shift v w x) i)
      (P.chooseCoord d u w i) from by simpa [basis] using Line.prods d h
  intro i
  unfold chooseCoord
  split_ifs
  · exact Line.lin _ _
  · exact (Line.lin _ _).sub (Line.lin _ _)

theorem extWord_shift (d : ℕ) (f : ℕ → P.K) (v w : P.Vec) :
    P.Line d (fun x => P.extWord d f (P.shift v w x)) (P.extWord d f w) :=
  Line.sums _ (fun i => Line.kMul (P.basis_shift _ _ v w) (f i))

theorem extTwo_shiftF (d : ℕ) (f : ℕ → ℕ → P.K) (u v w : P.Vec) :
    P.Line d (fun x => P.extTwo d f (P.shift u v x) w) (P.extTwo d f v w) :=
  P.extWord_shift d _ u v
theorem extTwo_shiftS (d : ℕ) (f : ℕ → ℕ → P.K) (u v w : P.Vec) :
    P.Line d (fun x => P.extTwo d f u (P.shift v w x)) (P.extTwo d f u w) := by
  have h (i : ℕ) :
      P.Line d (fun x => P.basis d i u * P.extWord d (f i) (P.shift v w x))
        (P.basis d i u * P.extWord d (f i) w) := by
    simpa only [mul_comm (P.basis d i u)]
      using Line.kMul (P.extWord_shift d (f i) v w) (P.basis d i u)
  exact Line.sums _ h
end Modulus
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths

namespace Modulus
variable (P : Modulus)

def packed (d : ℕ) (v : P.Vec) : ℕ :=
  Radix.pack P.n (fun i => (v i).val) (d+1)

theorem packed_lt (d : ℕ) (v : P.Vec) : P.packed d v < P.n^(d+1) :=
  Radix.pack_lt P.pos _ _ (fun _i _ => ZMod.val_lt _)
theorem get_packed (d : ℕ) (v : P.Vec) {i : ℕ} (p : i ≤ d) :
    Radix.get P.n (P.packed d v) i = (v i).val :=
  Radix.get_pack P.pos _ _ (fun _i _ => ZMod.val_lt _) (Nat.lt_succ_of_le p)

theorem aug_bounded (d u i : ℕ) : augBit d u i < 2 := by
  unfold augBit
  split_ifs <;> try omega
  exact Radix.get_lt (by omega) _ _
theorem aug_val (d u i : ℕ) : ((P.aug d u) i).val = augBit d u i :=
  ZMod.val_natCast_of_lt (lt_of_lt_of_le (aug_bounded ..) P.bound)
theorem fromAug (d u : ℕ) (h : u < 2^d) :
    Radix.pack 2 (fun i => ((P.aug d u) i).val) d = u := by
  refine Eq.trans (Radix.pack_congr (e := Radix.get 2 u) (fun j e => ?_)) (Radix.pack_get (by omega) u d h)
  rw [aug_val,augBit,ite_eq_left e]
end Modulus

namespace Comp
open Modulus
variable {I X : Type} {x : I → List X} {S a b d j : I → ℕ} {P : I → Modulus}

/-- Reduce repetition in local uniformity proofs. -/
abbrev ReComp {U : Type} (x : I → List X) (S : I → ℕ) (r : U → I) :=
  Comp (fun i => x (r i)) (fun i => S (r i))

variable (sizeD : Fits S (fun i => (P i).n^(d i+1)))
  (p : Comp x S a (fun i => (P i).n))
  (q : Comp x S a d)

include sizeD
theorem fitPowers (h : ∀ i, j i ≤ d i) :
    Fits S (fun i => (P i).n ^ j i) :=
  sizeD.mono (fun i => Nat.pow_le_pow_right (P i).pos (le_trans (h i) (by omega)))

theorem fitBitsD : Fits S (fun i => 2 ^ d i) :=
  (fitPowers sizeD (fun i => le_refl (d i))).mono
    (fun i => Nat.pow_le_pow_left (P i).bound _)

theorem fitPacked (v : ∀ i : I, (P i).Vec) :
    Fits S (fun i => (P i).packed (d i) (v i)) :=
  sizeD.mono (fun i => ((P i).packed_lt _ _).le)

include p
theorem coord {v : ∀ i : I, (P i).Vec}
    (w : Comp x S a (fun i => (P i).packed (d i) (v i)))
    (r : Comp x S a j) (h : ∀ i, j i ≤ d i) :
    Comp x S a (fun i => (v i (j i)).val) := by
  refine (digit p w r (fitPowers sizeD h)).congr ?_
  exact fun i => (P i).get_packed _ _ (h i)

include q
theorem wordBit (u : Comp x S a b) (l : Comp x S a j) (h : ∀ i, j i ≤ d i) :
    Comp x S a (fun i => augBit (d i) (b i) (j i)) := by
  have e : Comp x S a (fun i => Radix.get 2 (b i) (j i)) := by
    refine digit (Comp.constant p.source 2) u l ?_
    exact (fitBitsD sizeD).mono (fun i => Nat.pow_le_pow_right (by omega) (h i))
  exact ((l.lt q).iteB e ((l.eq q).iteB
    (Comp.constant p.source 1) (Comp.constant p.source 0))).congr (fun i => by simp [augBit])
theorem vector (v : ∀ i : I, (P i).Vec)
    (h : ∀ {U : Type} (r : U → I) {e j : U → ℕ}, ReComp x S r e (fun i => a (r i)) →
      ReComp x S r e j → (∀ i, j i ≤ d (r i)) → ReComp x S r e
      (fun i => (v (r i) (j i)).val)) :
    Comp x S a (fun i => (P i).packed (d i) (v i)) := by
  apply digits p q.plus1 sizeD (fun i => (P i).pos)
    (fun i j => (v i j).val) (fun i j _ => ZMod.val_lt _)
  intro e g f
  exact h (fun i : Before (fun i => d i+1) => i.1.1) g f (fun i => Nat.le_of_lt_succ i.2)

theorem basisAt (v : ∀ i : I, (P i).Vec) (u : Comp x S a b)
    (l : Comp x S a (fun i => (P i).packed (d i) (v i))) :
    Comp x S a (fun i => ((P i).basis (d i) (b i) (v i)).val) := by
  refine fieldProd (fun i => (P i).chooseCoord (d i) (b i) (v i)) p q ?_
  intro e g h
  let f : Before d → I := fun i => i.1.1
  let R : Before d → Modulus := fun i => P (f i)
  have t := g.trans (p.pull f)
  have o (i : Before d) : i.1.2 ≤ d (f i) := i.2.le
  have c := coord (P := R) (sizeD.pull f) t (g.trans (l.pull f)) h o
  have w := coord (P := R) (sizeD.pull f) t (g.trans (l.pull f))
    (g.trans (q.pull f)) (fun _ => le_rfl)
  have B := digit (Comp.constant g.source 2) (g.trans (u.pull f)) h
    (((fitBitsD sizeD).pull f).mono (fun i => Nat.pow_le_pow_right (by omega) (o i)))
  refine ((B.eq (Comp.constant g.source 1)).iteB c (fieldSub t w c)).congr (fun i => ?_)
  by_cases p : Radix.get 2 (b (f i)) i.1.2 = 1 <;> simp [chooseCoord,f] at p ⊢ <;>
    simp [p,f]

variable {v w : ∀ i : I, (P i).Vec}
theorem lookupOne (f : ∀ i : I, ℕ → (P i).K)
    (V : Comp x S a (fun i => (P i).packed (d i) (v i)))
    (o : ∀ {U : Type} (r : U → I) {e j : U → ℕ}, ReComp x S r e (fun i => a (r i)) →
      ReComp x S r e j → (∀ i, j i < 2^d (r i)) →
      ReComp x S r e (fun i => (f (r i) (j i)).val)) :
    Comp x S a (fun i => ((P i).extWord (d i) (f i) (v i)).val) := by
  let c := fun i => 2^d i
  have h : Comp x S a c := (Comp.constant p.source 2).pow q (fitBitsD sizeD)
  apply fieldSum (u := fun i j => (P i).basis (d i) j (v i) * f i j) p h
  intro e g l
  let k : Before c → I := fun i => i.1.1
  have t := g.trans (p.pull k)
  refine fieldMul (P := fun i => P (k i)) t
    (basisAt (sizeD.pull k) t (g.trans (q.pull k)) (fun i => v (k i)) l
     (g.trans (V.pull k))) (o k g l (fun i => i.2))

theorem lookupTwo (f : ∀ i : I, ℕ → ℕ → (P i).K)
    (V : Comp x S a (fun i => (P i).packed (d i) (v i)))
    (W : Comp x S a (fun i => (P i).packed (d i) (w i)))
    (o : ∀ {U : Type} (r : U → I) {e b j : U → ℕ}, ReComp x S r e (fun i => a (r i)) →
      ReComp x S r e b → ReComp x S r e j → (∀ i, b i < 2^d (r i)) →
      (∀ i, j i < 2^d (r i)) →
      ReComp x S r e (fun i => (f (r i) (b i) (j i)).val)) :
    Comp x S a (fun i => ((P i).extTwo (d i) (f i) (v i) (w i)).val) := by
  apply lookupOne sizeD p q (fun i j => (P i).extWord (d i) (f i j) (w i)) V
  intro U r e b g h l
  apply lookupOne (sizeD.pull r) (g.trans (p.pull r))
    (g.trans (q.pull r)) (fun i => f (r i) (b i)) (g.trans (W.pull r))
  intro T s n j a b z
  exact o (fun i => r (s i)) (a.trans (g.pull s)) (a.trans (h.pull s))
    b (fun i => l (s i)) z
end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Compile bounded-stack algorithms whose steps may themselves be
space-bounded computations. A Flow is just *semantics*, no computability
in its definition; the compilation criterion requires a uniformly
computable step on the packed code, in the *same* unit being bounded.
The interpreted machine manipulates ONE GLOBAL word, outside
the activation stack. To charge the stack we measure the sizes of
suspended (continuation) frame codes. -/
namespace Fifths
open Bin

inductive FlowMove (A : Type)
  | finish
  | cont (f : A)
  | call (child after : A)

structure Flow where
  G : Type
  F : Type
  packG : G → ℕ
  packF : F → ℕ
  act : G → F → G × FlowMove F

namespace Flow
variable (m : Flow)

/-- Cost to *stack* this frame in our fixed prefix encoding. -/
def fee (f : m.F) := 2*(m.packF f).size + 1

/-- Contract of one activation. B upper bounds the sum of fees of
frames simultaneously suspended by (or under) this invocation.
Current frame not included; uniformly small active frame will also
be required. -/
inductive Executes : ℕ → m.G → m.F → m.G → Prop
  | done {B g f h} (step : m.act g f = (h,.finish)) :
    Executes B g f h
  | next {B g f h j w}
    (step : m.act g f = (h,.cont j))
    (after : Executes B h j w) :
    Executes B g f w
  | call {A B g f h j k u w}
    (step : m.act g f = (h,.call j k))
    (child : Executes A h j u)
    (bound : m.fee k + A ≤ B)
    (after : Executes B u k w) :
    Executes B g f w

namespace Executes
end Executes

/-- Reaches another frame at the same level, with any children
finished. (For use proving Executes via a schedule of loops.) -/
inductive Continues : ℕ → m.G → m.F → m.G → m.F → Prop
  | stop {B g f} : Continues B g f g f
  | next {B g f h j w l}
    (step : m.act g f = (h,.cont j))
    (after : Continues B h j w l) :
    Continues B g f w l
  | call {A B g f h j k u w l}
    (step : m.act g f = (h,.call j k))
    (child : m.Executes A h j u)
    (bound : m.fee k + A ≤ B)
    (after : Continues B u k w l) :
    Continues B g f w l
namespace Continues
variable {m} {B} {g h u : m.G} {f j k : m.F}

theorem trans (p : m.Continues B g f h j) (q : m.Continues B h j u k) :
    m.Continues B g f u k := by
  induction p with
  | stop => exact q
  | next s _ ih => exact .next s (ih q)
  | call s h b _ ih => exact .call s h b (ih q)

theorem then_exec (p : m.Continues B g f h j) (q : m.Executes B h j u) :
    m.Executes B g f u := by
  induction p with
  | stop => exact q
  | next s _ ih => exact .next s (ih q)
  | call s h b _ ih => exact .call s h b (ih q)
end Continues

def packFs (m : Flow) : List m.F → ℕ
  | [] => 0
  | f :: l => pair (m.packF f) (m.packFs l)
theorem packFs_cons (f : m.F) (l : List m.F) :
    (m.packFs (f::l)).size = m.fee f + (m.packFs l).size := by
  rw [packFs,pair_size]; rfl

theorem pack_ne (l : List m.F) :
    m.packFs l ≠ 0 ↔ l ≠ [] := by
  cases l
  · simp [packFs]
  · simp [packFs, pair_ne_zero]

abbrev Cfg := m.G × List m.F
def next (c : m.Cfg) : m.Cfg :=
  match c.2 with
  | [] => c
  | f :: l =>
    let (g,a) := m.act c.1 f
    match a with
    | .finish => (g,l)
    | .cont f => (g,f::l)
    | .call f h => (g,f::h::l)

@[simp] def path (m : Flow) (s : m.Cfg) : ℕ → m.Cfg
  | 0 => s
  | i+1 => m.next (m.path s i)

theorem path_add (s : m.Cfg) (n l : ℕ) :
    m.path s (n+l) = m.path (m.path s n) l := by
  induction l <;> simp [*]

/-- Segment of `n` flow moves. Suspended-frame total at each nonfinal
point bounded by `B`. Active frame exists at such points. -/
structure Segment (s t : m.Cfg) (n B : ℕ) : Prop where
  endIs : m.path s n = t
  active : ∀ j < n, (m.path s j).2 ≠ [] ∧
    (m.packFs (m.path s j).2.tail).size ≤ B

namespace Segment
variable {m} {s t u : m.Cfg} {n l B C : ℕ}
theorem mono (h : m.Segment s t n B) (g : B ≤ C) : m.Segment s t n C :=
  ⟨h.endIs, fun j i => (h.active j i).imp_right (fun x => x.trans g)⟩
theorem trans (h : m.Segment s t n B) (g : m.Segment t u l B) :
    m.Segment s u (n+l) B := by
  constructor
  · rw [path_add,h.endIs,g.endIs]
  · intro j a
    by_cases e : j < n
    · exact h.active j e
    · have q := g.active (j-n) (show j-n < l by omega)
      have f : m.path s j = m.path t (j-n) := by
        rw [← h.endIs, ← path_add, show n+(j-n)=j by omega]
      rwa [f]
theorem one {g : m.G} {f : m.F} {l : List m.F} (e : m.next (g,f::l) = t)
    (q : (m.packFs l).size ≤ B) :
    m.Segment (g,f::l) t 1 B := by
  refine ⟨e, fun j i => ?_⟩
  obtain rfl : j = 0 := by omega
  simpa using q
end Segment

theorem trajectory {B} {g h f} (r : m.Executes B g f h) (l : List m.F) :
    ∃ n, m.Segment (g,f::l) (h,l) n (B+(m.packFs l).size) := by
  induction r generalizing l with
  | done e =>
    exact ⟨1,Segment.one (by simp [next,e]) (by omega)⟩
  | next s _ ih =>
    obtain ⟨n,h⟩ := ih l
    refine ⟨_,Segment.trans (Segment.one (by simp [next,s]) (by omega)) h⟩
  | @call A B g f h j k u w e _ b _ ih₁ ih₂ =>
    obtain ⟨n,x⟩ := ih₁ (k :: l)
    obtain ⟨p,y⟩ := ih₂ l
    have z := Segment.trans (Segment.mono x (show _ ≤ B + (m.packFs l).size from by
      rw [packFs_cons]; omega)) y
    exact ⟨_,Segment.trans (Segment.one (by simp [next,e]) (by omega)) z⟩

-- Code for a move: a leading tag, plus zero-padded first and second frame encodings.
def tag : FlowMove m.F → ℕ
  | .finish => 0
  | .cont _ => 1
  | .call _ _ => 2
def arg1 : FlowMove m.F → ℕ
  | .finish => 0
  | .cont f | .call f _ => m.packF f
def arg2 : FlowMove m.F → ℕ
  | .call _ f => m.packF f
  | _ => 0
def packMove (r : m.G × FlowMove m.F) :=
  pair (m.packG r.1) (pair (m.tag r.2) (pair (m.arg1 r.2) (m.arg2 r.2)))

/-- Inspect the current activation in the presence of immutable
integer parameter `cp`. -/
def input (cp : ℕ) (g : m.G) (f : m.F) :=
  pair cp (pair (m.packG g) (m.packF f))

def code (cp : ℕ) (c : m.Cfg) :=
  pair cp (pair (m.packG c.1) (m.packFs c.2))

@[simp] theorem next_code (cp : ℕ) (g : m.G) (f : m.F) (l : List m.F) :
    m.code cp (m.next (g,f::l)) =
      let r := m.act g f
      let k := m.tag r.2
      pair cp (pair (m.packG r.1)
        (if k=0 then m.packFs l
         else Bin.pair (m.arg1 r.2) (if k=1 then m.packFs l
           else Bin.pair (m.arg2 r.2) (m.packFs l)))) := by
  obtain ⟨y,a,e⟩ : ∃ y a, m.act g f = (y,a) := ⟨_,_,rfl⟩
  cases a <;> simp [next,e,tag,arg1,arg2,code,packFs]

section Uniform
variable {I X : Type} {x : I → List X} {S cp : I → ℕ}

/-- Local indexed hypothesis. Global pool and program counter may be
any encoded state of the corresponding semantic type. -/
abbrev Points (M : I → Flow) := Σ i, (M i).G × (M i).F

def uniform (M : I → Flow) (x : I → List X) (S cp : I → ℕ) : Prop :=
  Comp (fun i : Points M => x i.1) (fun i => S i.1)
    (fun i => (M i.1).input (cp i.1) i.2.1 i.2.2)
    (fun i => (M i.1).packMove ((M i.1).act i.2.1 i.2.2))

-- Apply the move over a nonempty stack, incorporating local step computation.
theorem uniform_move {M : I → Flow} (p : uniform M x S cp)
    {U : Type} (e : U → I) (g : ∀ i, (M (e i)).G)
    (f : ∀ i, (M (e i)).F) (l : ∀ i, List (M (e i)).F) (s : U → ℕ)
    (h : Comp (fun i => x (e i)) (fun i => S (e i)) s
      (fun i => (M (e i)).code (cp (e i)) (g i,f i :: l i))) :
    Comp (fun i => x (e i)) (fun i => S (e i)) s
      (fun i => (M (e i)).code (cp (e i)) ((M (e i)).next (g i,f i :: l i))) := by
  have u : Comp _ _ s (fun i => (M (e i)).input (cp (e i)) (g i) (f i)) :=
    h.left.pair (h.right.left.pair h.right.right.left)
  have v := u.trans (Comp.pull p (fun i => ⟨e i,g i,f i⟩))
  have a := v.right.left
  have b := v.right.right
  have t := h.right.right.right
  have o := a.eq (Comp.constant h.source 1)
  have q := a.eq (Comp.constant h.source 0)
  refine (h.left.pair (v.left.pair (q.iteB t (b.left.pair (o.iteB t (b.right.pair t))))))
    |>.congr (fun i => ?_)
  -- boolean test via decide_eq_true
  simp

theorem uniform_result {M : I → Flow} (p : uniform M x S cp)
    (g h : ∀ i, (M i).G) (f : ∀ i, (M i).F) (B : I → ℕ) (b : Scaled S B)
    (q : ∀ i, (M i).Executes (B i) (g i) (f i) (h i)) :
    Comp x S (fun i => (M i).input (cp i) (g i) (f i))
      (fun i => (M i).packG (h i)) := by
  classical
  choose n r using fun i => (M i).trajectory (q i) []
  let cfg := fun (i : I) j => (M i).path (g i,[f i]) j
  have seg : ∀ i, cfg i (n i) = (h i,[]) := fun i => (r i).endIs
  have active : ∀ i j, j<n i → (cfg i j).2 ≠ [] ∧
      ((M i).packFs (cfg i j).2.tail).size ≤ B i := fun i j e =>
    (show _ from by
      have w := (r i).active j e
      simpa only [packFs,Nat.size_zero,Nat.add_zero] using w)
  let z : I → ℕ → ℕ := fun i j => (M i).code (cp i) (cfg i j)
  have sizes : Fits (fun i : Through n => S i.1.1) (fun i => z i.1.1 i.1.2) := by
    obtain ⟨c,v⟩ := Comp.source p
    obtain ⟨d,u⟩ := b
    have V (i : I) j (a : (M i).F) :
        ((M i).input (cp i) (cfg i j).1 a).size ≤ c*(S i+1) :=
      v ⟨i,(cfg i j).1,a⟩
    refine ⟨2*c+d+2,?_⟩
    rintro ⟨⟨i,j⟩,e⟩
    change j ≤ n i at e
    change (pair _ (pair _ ((M i).packFs _))).size ≤ (2*c+d+2)*(S i+1)
    rcases e.lt_or_eq with e|e
    · obtain ⟨q,t⟩ := active i j e
      cases l : (cfg i j).2 with
      | nil => contradiction
      | cons a w =>
        have q := V i j a
        unfold input at q
        rw [l,List.tail_cons] at t
        have u := u i
        simp only [pair_size, packFs_cons, fee, add_mul, mul_assoc] at *
        omega
    · subst j
      have v := V i (n i) (f i)
      unfold input at v
      -- input at the endpoint instead contains a frame; enlarge bound
      simp only [pair_size,seg,packFs,Nat.size_zero,add_mul,mul_assoc] at *
      omega
  have L : Comp x S (fun i => z i 0) (fun i => z i (n i)) := by
    refine Comp.loop n z ?_ ?_
    · let e : Before n → I := fun i => i.1.1
      let j : Before n → ℕ := fun i => i.1.2
      let lift : Before n → Through n := fun i => ⟨i.val,i.property.le⟩
      let v := fun (i : Before n) => cfg (e i) (j i)
      let a := fun (i : Before n) => (v i).2.headD (f (e i))
      let t := fun (i : Before n) => (v i).2.tail
      have E (i : Before n) : v i = ((v i).1,a i :: t i) := by
        refine Prod.ext rfl ?_
        have w : (v i).2 ≠ [] := (active (e i) (j i) i.property).1
        change (v i).2 = a i :: t i
        unfold a t
        cases eqn : (v i).2 with
        | nil => contradiction
        | cons _ _ => rfl
      let H : Comp (fun i => x (e i)) (fun i => S (e i))
          (fun i => z (e i) (j i)) (fun i => z (e i) (j i)) :=
        Comp.refl (sizes.pull lift)
      have G := uniform_move p e (fun i => (v i).1) a t _
        (H.congr (fun i => by
          change (M (e i)).code _ (v i) = _
          exact congrArg _ (E i)))
      apply G.congr
      intro i
      change (M (e i)).code _ _ = (M (e i)).code _ ((M (e i)).next (v i))
      exact congrArg _ (congrArg ((M (e i)).next) (E i).symm)
    · let H : Comp (fun i : Through n => x i.1.1) (fun i => S i.1.1)
          (fun i => z i.1.1 i.1.2) (fun i => z i.1.1 i.1.2) := Comp.refl sizes
      refine H.right.right.testnz.congr (fun i => ?_)
      rcases i with ⟨⟨i,j⟩,w⟩
      change j ≤ n i at w
      change (Comp.notZero ((M i).packFs (cfg i j).2)).toNat =
        (decide (j<n i)).toNat
      rcases w.lt_or_eq with l|l
      · have h := ((M i).pack_ne _).mpr (active i j l).1
        simp [Comp.notZero,h,l]
      · subst j; simp [seg,packFs,Comp.notZero]
  have e := Comp.refl (x := x) ((Comp.source p).pull (fun i => ⟨i,g i,f i⟩))
  have w : Comp x S (fun i => (M i).input (cp i) (g i) (f i)) (fun i => z i 0) :=
    e.left.pair (e.right.left.pair
      (e.right.right.pair (Comp.constant e.source 0)))
  exact ((w.trans L).right.left).congr (fun i => by rw [seg])
end Uniform
end Flow
end Fifths

end OAI
end
end

section
section
namespace OAI

/-!
A specialized evaluator supporting the simulation's factored and ordinary
gates. Can treat the latter as special factored gates by allowing the
selector/test function at a coordinate z to depend on z, *including*
the extra coordinate d of augmented words.
-/
namespace Fifths

structure Circuit where
  width : ℕ
  count : ℕ
  nodes : ℕ
  base : Fin nodes → Bool
  -- `head` the distinguished child. All total (unused at base).
  head : Fin nodes → Fin nodes
  child : Fin nodes → ℕ → Fin nodes
  guessing : Fin nodes → ℕ
  first : Fin nodes → ℕ -- on base
  /-- arguments node, z, Y, H -/
  propose : Fin nodes → ℕ → ℕ → ℕ → ℕ
  /-- arguments node, z, Y, i, H, A -/
  allows : Fin nodes → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  semantic : Fin nodes → ℕ

abbrev Slot := Fin 3
namespace Slot
@[simp] def H (j : Slot) := j+1
@[simp] def A (j : Slot) := j+2
@[simp] theorem h_ne (j : Slot) : H j ≠ j := by fin_cases j <;> decide
@[simp] theorem a_ne (j : Slot) : A j ≠ j := by fin_cases j <;> decide
@[simp] theorem sep (j : Slot) : H j ≠ A j := by fin_cases j <;> decide
end Slot

namespace Modulus
variable (P : Modulus)

abbrev Pool := Slot → P.Vec

def plus (R : P.Pool) (t : Slot) (v : P.Vec) : P.Pool :=
  fun j i => if j=t then R j i + v i else R j i
def multiple (b : P.K) (v : P.Vec) : P.Vec := fun i => b * v i
def spike (b : P.K) (z : ℕ) : P.Vec := fun i => if i=z then b else 0

theorem plus_at (R : P.Pool) (t : Slot) (v : P.Vec) :
    P.plus R t v t = fun i => R t i + v i := by funext i; simp [plus]

theorem plus_other (R : P.Pool) {t j : Slot} (v : P.Vec) (h : j ≠ t) :
    P.plus R t v j = R j := by funext i; simp [plus,h]
theorem plus_zero (R : P.Pool) (t : Slot) :
    P.plus R t (fun _ => 0) = R := by
  ext j i
  simp [plus]

theorem plus_twice (R : P.Pool) (t : Slot) (v w : P.Vec) :
    P.plus (P.plus R t v) t w = P.plus R t (fun i => v i + w i) := by
  ext j i
  by_cases h : j = t <;> simp [plus,h,add_assoc]

theorem plus_comm (R : P.Pool) (t j : Slot) (v w : P.Vec) :
    P.plus (P.plus R t v) j w = P.plus (P.plus R j w) t v := by
  ext k i
  unfold plus; split_ifs <;> simp only [add_right_comm]

theorem plus_cancel (R : P.Pool) (t : Slot) (b : P.K) (v : P.Vec) :
    P.plus (P.plus R t (P.multiple b v)) t (P.multiple (-b) v) = R := by
  simp [plus_twice,multiple,plus_zero]

theorem plus_shift (R : P.Pool) (t : Slot) (b : P.K) (v : P.Vec) :
    P.plus R t (P.multiple b v) t = P.shift (R t) v b := by
  rw [plus_at]; rfl

end Modulus

namespace Circuit
variable (C : Circuit)
open Modulus Finset

abbrev Node := Fin C.nodes
def outerDegree := (C.count+1)*C.width
@[implicit_reducible] def P := Modulus.chosen C.outerDegree
abbrev F := C.P.K
abbrev Pool := C.P.Pool
abbrev Vec := C.P.Vec

/-- Last raw bit index is width-1; extra coordinate index width. -/
def value (v : C.Node) : C.Vec := C.P.aug C.width (C.semantic v)
def YCount (v : C.Node) := 2 ^ C.guessing v

def G (v : C.Node) (z y h : ℕ) : C.F := C.propose v z y h
def test (v : C.Node) (z y i h a : ℕ) : C.F := C.allows v z y i h a
def EG (v : C.Node) (z y : ℕ) (h : C.Vec) := C.P.extWord C.width (C.G v z y) h
def ET (v : C.Node) (z y i : ℕ) (h a : C.Vec) := C.P.extTwo C.width (C.test v z y i) h a

/-- Circuits are specification-only objects prior to uniformity hypotheses. -/
structure Good : Prop where
  bounded : ∀ v : C.Node, C.semantic v < 2^C.width
  small : ∀ v : C.Node, C.guessing v ≤ C.width
  leaf : ∀ v : C.Node, C.base v = true → C.semantic v = C.first v
  identityRule : ∀ v : C.Node, C.base v = false → ∀ z ≤ C.width,
    (∑ y ∈ range (C.YCount v), C.G v z y (C.semantic (C.head v)) *
      ∏ i ∈ range C.count, C.test v z y i (C.semantic (C.head v))
        (C.semantic (C.child v i))) = C.value v z

/-- A call changes only the requested slot, by the indicated multiple. -/
structure Request where
  node : C.Node
  scale : C.F
  target : Slot

namespace Request
variable {C}
def otherH (x : C.Request) (s : ℕ) : C.Request :=
  ⟨C.head x.node,s,Slot.H x.target⟩
def otherA (x : C.Request) (i r : ℕ) : C.Request :=
  ⟨C.child x.node i,r,Slot.A x.target⟩
def undo (x : C.Request) : C.Request := {x with scale := -x.scale}
def result (x : C.Request) (p : C.Pool) :=
  C.P.plus p x.target (C.P.multiple x.scale (C.value x.node))
end Request

inductive Pc
  | entry | outer | coord | guess | factor | sample | checkA
  deriving DecidableEq

instance : Fintype Pc :=
  ⟨{.entry, .outer, .coord, .guess, .factor, .sample, .checkA},
    by intro p; cases p <;> simp⟩

def Pc.code : Pc → ℕ
  | .entry => 0
  | .outer => 1
  | .coord => 2
  | .guess => 3
  | .factor => 4
  | .sample => 5
  | .checkA => 6

structure Frame where
  x : C.Request
  pc : Pc
  s : Fin (C.P.n+1)
  z : Fin (C.width+2)
  y : Fin (2^C.width+1)
  i : Fin (C.count+1)
  r : Fin (C.P.n+1)
  u : C.F
  w : C.F

-- Natural stages saturate if applied in arbitrary intermediate phases
-- at an out-of-range endpoint. On real path proofs will show bounds.
def clip (n : ℕ) (k : ℕ) : Fin (n+1) :=
  ⟨min n k,Nat.lt_succ_of_le (min_le_left _ _)⟩
@[simp] theorem clip_ok (n k : ℕ) (h : k ≤ n) :
    (clip n k).val = k := min_eq_right h

def form (x : C.Request) (pc : Pc)
    (s z y i r : ℕ) (u w : C.F) : C.Frame :=
  ⟨x,pc,clip _ s,clip _ z,clip _ y,clip _ i,clip _ r,u,w⟩
def fEntry (x : C.Request) : C.Frame := C.form x .entry 0 0 0 0 0 0 0
def fOuter (x : C.Request) (s : ℕ) : C.Frame := C.form x .outer s 0 0 0 0 0 0
def fCoord (x : C.Request) (s z : ℕ) : C.Frame := C.form x .coord s z 0 0 0 0 0
def fGuess (x : C.Request) (s z y : ℕ) : C.Frame := C.form x .guess s z y 0 0 0 0
def fFactor (x : C.Request) (s z y i : ℕ) (u : C.F) : C.Frame :=
  C.form x .factor s z y i 0 u 0
def fSample (x : C.Request) (s z y i r : ℕ) (u w : C.F) : C.Frame :=
  C.form x .sample s z y i r u w
def fCheck (x : C.Request) (s z y i r : ℕ) (u w : C.F) : C.Frame :=
  C.form x .checkA s z y i r u w

def amount (x : C.Request) (s : ℕ) (u : C.F) :=
  (x.scale * C.P.weight C.outerDegree (s : C.F))*u

/-- Each call pushes one measured frame. No intermediate vector
is scoped as scratch across pushes. After `checkA` release the
lookup work area; only one accumulated scalar is needed (plus u etc).
We compute w' (small) before the reverse push.
-/
def atPc (R : C.Pool) (f : C.Frame) (p : Pc) :
    C.Pool × FlowMove C.Frame :=
  let x := f.x
  let s : ℕ := f.s
  let z : ℕ := f.z
  let y : ℕ := f.y
  let i : ℕ := f.i
  let r : ℕ := f.r
  let u := f.u
  let w := f.w
  match p with
  | .entry =>
    if C.base x.node then
      (C.P.plus R x.target (C.P.multiple x.scale (C.P.aug C.width (C.first x.node))),
       .finish)
    else (R, .cont (C.fOuter x 0))
  | .outer =>
    if s < C.P.n then
      (R, .call (C.fEntry (x.otherH s)) (C.fCoord x s 0))
    else (R, .finish)
  | .coord =>
    if z < C.width+1 then (R, .cont (C.fGuess x s z 0))
    else (R, .call (C.fEntry (x.otherH s).undo) (C.fOuter x (s+1)))
  | .guess =>
    if y < C.YCount x.node then
      (R, .cont (C.fFactor x s z y 0 (C.EG x.node z y (R (Slot.H x.target)))))
    else (R, .cont (C.fCoord x s (z+1)))
  | .factor =>
    if i < C.count then (R, .cont (C.fSample x s z y i 0 u 0))
    else
      (C.P.plus R x.target (C.P.spike (C.amount x s u) z),
       .cont (C.fGuess x s z (y+1)))
  | .sample =>
    if r < C.P.n then
      (R, .call (C.fEntry (x.otherA i r)) (C.fCheck x s z y i r u w))
    else (R, .cont (C.fFactor x s z y (i+1) (u*w)))
  | .checkA =>
    let w' := w + C.P.weight C.width (r : C.F) *
      (C.ET x.node z y i (R (Slot.H x.target)) (R (Slot.A x.target)))
    (R, .call (C.fEntry (x.otherA i r).undo) (C.fSample x s z y i (r+1) u w'))

open Bin
def packPool (R : C.Pool) := pair (C.P.packed C.width (R 0))
  (pair (C.P.packed C.width (R 1)) (C.P.packed C.width (R 2)))

def packX (x : C.Request) := pair x.target.val (pair x.node.val x.scale.val)

def packFrame (f : C.Frame) :=
  pair (C.packX f.x) (pair f.pc.code (pair f.s.val (pair f.z.val (pair f.y.val
    (pair f.i.val (pair f.r.val (pair f.u.val f.w.val)))))))

def flow : Flow :=
  ⟨C.Pool,C.Frame,C.packPool,C.packFrame,fun R f => C.atPc R f f.pc⟩

/-- Uniform fee estimates intentionally very loose. -/
def price (g : ℕ) :=
  100 * ((((((1+C.nodes.size)+C.width.size)+C.count.size)+C.P.n.size)+g)+1)

structure Meter (coins : C.Node → ℕ) : Prop where
  cheap : ∀ v : C.Node, C.base v = false →
    coins (C.head v) + C.price 0 ≤ coins v
  expensive : ∀ v : C.Node, C.base v = false → ∀ i < C.count,
    coins (C.child v i) + C.price (C.guessing v) ≤ coins v

theorem price_bounds (f : C.Frame) (g : ℕ) (h : f.y.val.size ≤ g+1) :
    C.flow.fee f ≤ C.price g := by
  have a : f.pc.code.size ≤ 4 := by cases f.pc <;> decide
  have b : f.x.target.val.size ≤ 2 := by
    have := Nat.size_le_size f.x.target.isLt.le
    exact this.trans (show Nat.size 3 ≤ 2 by decide)
  have c := Nat.size_le_size f.x.node.isLt.le
  have p := Nat.size_le_size (show f.i.val ≤ C.count from Nat.le_of_lt_succ f.i.isLt)
  have r := Nat.size_le_size (show f.s.val ≤ C.P.n from Nat.le_of_lt_succ f.s.isLt)
  have q := Nat.size_le_size (show f.r.val ≤ C.P.n from Nat.le_of_lt_succ f.r.isLt)
  have z := Nat.size_le_size (show f.z.val ≤ C.width+1 from Nat.le_of_lt_succ f.z.isLt)
  have e := Bin.succ_size C.width
  have l (x : C.F) : x.val.size ≤ C.P.n.size := Nat.size_le_size (ZMod.val_lt x).le
  have l₁ := l f.x.scale
  have l₂ := l f.u
  have l₃ := l f.w
  change 2*(C.packFrame f).size + 1 ≤ C.price g
  simp only [packFrame,packX,pair_size,price]
  omega
end Circuit
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Lay out the implicit word graph in flat (epoch,column) order. -/
namespace Fifths
namespace Tour
open Radix Bin Circuit
variable (D : Tour)

/-- First N array columns, then start and k round history columns. -/
def stride := D.N+D.k+1
def total := D.E*D.stride
abbrev Vertex := Fin D.total
theorem stride_pos : 0 < D.stride := Nat.zero_lt_succ _
theorem total_pos : 0 < D.total := Nat.mul_pos (Nat.zero_lt_succ _) D.stride_pos

def epoch (v : D.Vertex) := v.val / D.stride
def col (v : D.Vertex) := v.val % D.stride
def mkV (e j : ℕ) : D.Vertex :=
  ⟨(e*D.stride + j) % D.total,Nat.mod_lt _ D.total_pos⟩
def hV (e j : ℕ) := D.mkV e (D.N+j)

theorem epoch_lt (v : D.Vertex) : D.epoch v < D.E :=
  (Nat.div_lt_iff_lt_mul D.stride_pos).mpr v.isLt
theorem col_lt (v : D.Vertex) : D.col v < D.stride := Nat.mod_lt _ D.stride_pos
theorem re_V (v : D.Vertex) : D.mkV (D.epoch v) (D.col v) = v := by
  apply Fin.ext
  have e := Nat.mod_add_div v.val D.stride
  unfold mkV epoch col
  dsimp
  rw [mul_comm,add_comm,e,Nat.mod_eq_of_lt v.isLt]
theorem mkV_val {e j : ℕ} (p : e<D.E) (h : j < D.stride) :
    (D.mkV e j).val = e*D.stride+j := by
  unfold mkV; dsimp
  apply Nat.mod_eq_of_lt
  unfold total
  nlinarith only [p,h,Nat.zero_le e,D.stride_pos]
theorem epoch_v {e j : ℕ} (p : e < D.E) (h : j < D.stride) :
    D.epoch (D.mkV e j) = e := by
  unfold epoch
  rw [D.mkV_val p h, add_comm, mul_comm,Nat.add_mul_div_left]
  · rw [Nat.div_eq_of_lt h,Nat.zero_add]
  · exact D.stride_pos
theorem col_v {e j : ℕ} (p : e < D.E) (h : j < D.stride) :
    D.col (D.mkV e j) = j := by
  unfold col
  rw [D.mkV_val p h,add_comm]
  simp [Nat.mod_eq_of_lt h]

/-- Round index 0 on array columns too, so all calls can parse
their local functions in uniform space regardless of type. -/
def round (v : D.Vertex) := D.col v - D.N
theorem round_le (v : D.Vertex) : D.round v ≤ D.k := by
  have h := D.col_lt v
  unfold round
  unfold stride at h
  omega

def valueOf (v : D.Vertex) :=
  let e := D.epoch v * D.b
  if D.col v < D.N then (D.story e).cells (D.col v)
  else D.log e (D.round v*D.k)
def firstOf (v : D.Vertex) :=
  if D.col v < D.N then D.tape (D.col v) else D.init

def baseOf (v : D.Vertex) :=
  decide (D.epoch v = 0) && decide (D.col v ≤ D.N)
def guesses (v : D.Vertex) :=
  if D.col v ≤ D.N then 0 else D.guessLength

def header (v : D.Vertex) :=
  if D.col v ≤ D.N then D.hV (D.epoch v - 1) D.k
  else D.hV (D.epoch v) (D.round v - 1)
def childrenOf (v : D.Vertex) (i : ℕ) :=
  if D.col v < D.N then D.mkV (D.epoch v - 1) (D.col v)
  else if D.col v = D.N then D.header v
  else D.mkV (D.epoch v) i

def proposal (v : D.Vertex) (h y : ℕ) :=
  let n := (D.round v-1)*D.k + 1
  h % D.m^n + D.m^n*y -- `y` full guess (possibly invalid at local-only inputs)

def offer (v : D.Vertex) (z y h : ℕ) :=
  if D.col v < D.N then 1
  else if D.col v = D.N then Modulus.augBit D.width (get D.m h D.b) z
  else Modulus.augBit D.width (D.proposal v h y) z

def validAt (v : D.Vertex) (z y i h a : ℕ) :=
  if D.col v < D.N then
    if i = 0 then
      Modulus.augBit D.width (D.replay (D.col v) h a D.b).1 z
    else 1
  else if D.col v = D.N then 1
  else (D.replay i (D.proposal v h y) a (D.round v*D.k)).2.toNat

def circuit : Circuit where
  width := D.width
  count := D.N
  nodes := D.total
  base := D.baseOf
  head := D.header
  child := D.childrenOf
  guessing := D.guesses
  first := D.firstOf
  propose := D.offer
  allows := D.validAt
  semantic := D.valueOf

def target : D.Vertex := D.hV (D.E-1) D.k
-- meter values
def coinsEasy := D.circuit.price 0
def coinsHard := D.circuit.price D.guessLength
def per := D.coinsHard + (D.k+2) * D.coinsEasy
def coins (v : D.Vertex) :=
  let a := D.epoch v * D.per
  if D.col v < D.N then a
  else a + D.coinsHard + (D.round v+1)*D.coinsEasy

-- flat-coordinates API
theorem hc {e j} (p : e < D.E) (h : j ≤ D.k) :
    D.col (D.hV e j) = D.N+j := D.col_v p (by unfold stride; omega)
theorem he {e j} (p : e < D.E) (h : j ≤ D.k) :
    D.epoch (D.hV e j) = e := D.epoch_v p (by unfold stride; omega)
theorem hr {e j} (p : e < D.E) (h : j ≤ D.k) :
    D.round (D.hV e j) = j := by rw [round,D.hc p h]; omega
theorem ac {e j} (p : e < D.E) (h : j < D.N) :
    D.col (D.mkV e j) = j := D.col_v p (lt_of_lt_of_le h (by unfold stride; omega))
theorem ae {e j} (p : e < D.E) (h : j < D.N) :
    D.epoch (D.mkV e j) = e := D.epoch_v p (lt_of_lt_of_le h (by unfold stride; omega))
theorem at_array {e i} (h : e < D.E) (g : i < D.N) :
    D.valueOf (D.mkV e i) = (D.story (e*D.b)).cells i := by
  simp only [valueOf,D.ae h g,D.ac h g,g,↓reduceIte]
theorem at_history {e j} (h : e < D.E) (g : j ≤ D.k) :
    D.valueOf (D.hV e j) = D.log (e*D.b) (j*D.k) := by
  simp only [valueOf,D.he h g,D.hc h g,D.hr h g,show ¬ D.N+j<D.N by omega,↓reduceIte]

/-- Useful for correctness proofs. -/
theorem either (v : D.Vertex) :
    (∃ e < D.E, ∃ j < D.N, v = D.mkV e j) ∨
    (∃ e < D.E, ∃ j ≤ D.k, v = D.hV e j) := by
  by_cases h : D.col v < D.N
  · exact .inl ⟨D.epoch v,D.epoch_lt v,D.col v,h,(D.re_V v).symm⟩
  · refine .inr ⟨D.epoch v,D.epoch_lt v,D.round v,D.round_le v,?_⟩
    unfold hV round
    rw [show D.N+(D.col v-D.N) = D.col v by omega]
    exact (D.re_V v).symm
end Tour
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Finite-case reasoning in the indexed complexity calculus. -/
namespace Fifths
namespace Comp
variable {X I Y : Type} {x : I → List X} {S a b : I → ℕ}

theorem divideCases [Fintype Y] (code : Y → ℕ) (inj : Function.Injective code)
    {w : I → Y} (r : Comp x S a (fun i => code (w i)))
    (h : ∀ y, Comp (fun i : {i // w i = y} => x i) (fun i => S i) (fun i => a i)
      (fun i => b i)) : Comp x S a b := by
  classical
  suffices g : ∀ l : Finset Y,
      Comp (fun i : {i // w i ∈ l} => x i) (fun i => S i) (fun i => a i) (fun i => b i) from
    (g Finset.univ).pull (fun i => ⟨i,Finset.mem_univ (w i)⟩)
  intro l
  induction l using Finset.induction_on with
  | empty =>
    let f := fun i : {i // w i ∈ (∅ : Finset Y)} => i.val
    exact (Comp.constant (r.pull f).source 0).congr (fun i => by have a := i.property; simp at a)
  | @insert y l m ih =>
    let f := fun i : {i // w i ∈ insert y l} => i.val
    have p := r.pull f
    let B (i : {i // w i ∈ insert y l}) := decide (code (w (f i)) = code y)
    refine (casesB (B := B) (p.eq (Comp.constant p.source (code y))) ?_ ?_)
    · exact (h y).pull (fun i : {i // B i = true} => ⟨f i.val,inj (of_decide_eq_true i.property)⟩)
    · exact ih.pull (fun i : {i // B i = false} => ⟨f i.val,by
        have g := Finset.mem_insert.mp i.val.property
        rcases g with g|g
        · have a := i.property
          simp [B,f,g] at a
        · exact g⟩)

theorem chooseCase [Fintype Y] (code : Y → ℕ) (inj : Function.Injective code) {w : I → Y}
    (p : I → Y → ℕ) (r : Comp x S a (fun i => code (w i)))
    (h : ∀ y, Comp x S a (fun i => p i y)) :
    Comp x S a (fun i => p i (w i)) := by
  refine divideCases code inj r ?_
  intro y
  exact ((h y).pull _).congr (fun i => congrArg (p i) i.property.symm)

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Uniform circuit presentation. In contrast to lookup-table evaluation
as a pure algebraic object, actual computation of a Boolean assignment's
function value is needed. -/
namespace Fifths
namespace Circuit
open Bin Modulus Fifths.Comp
variable {I X U : Type}

structure Ready (C : I → Circuit) (x : I → List X) (S cp : I → ℕ) : Prop where
  widthOf : Comp x S cp (fun i => (C i).width)
  countOf : Comp x S cp (fun i => (C i).count)
  fitNodes : Fits S (fun i => (C i).nodes)
  fitRegisters : Fits S (fun i => (C i).P.n ^ ((C i).width+1))
  nav : ∀ {U : Type} (r : U → I) {a} (v : ∀ i, (C (r i)).Node),
    ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a (fun i => (v i).val) →
    ReComp x S r a (fun i => ((C (r i)).base (v i)).toNat) ∧
    ReComp x S r a (fun i => (C (r i)).guessing (v i)) ∧
    ReComp x S r a (fun i => ((C (r i)).head (v i)).val) ∧
    ReComp x S r a (fun i => (C (r i)).first (v i))
  children : ∀ {U : Type} (r : U → I) {a} (v : ∀ i, (C (r i)).Node) k,
    ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a (fun i => (v i).val) → ReComp x S r a k →
    (∀ i, k i ≤ (C (r i)).count) →
    ReComp x S r a (fun i => ((C (r i)).child (v i) (k i)).val)
  proposeOf : ∀ {U : Type} (r : U → I) {a} (v : ∀ i, (C (r i)).Node) z y h,
    ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a (fun i => (v i).val) →
    ReComp x S r a z → ReComp x S r a y → ReComp x S r a h →
    (∀ i, z i ≤ (C (r i)).width+1) → (∀ i, y i ≤ 2^(C (r i)).width) →
    (∀ i, h i < 2^(C (r i)).width) →
    ReComp x S r a (fun i => (C (r i)).propose (v i) (z i) (y i) (h i))
  allowOf : ∀ {U : Type} (r : U → I) {a} (v : ∀ i, (C (r i)).Node) z y k h b,
    ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a (fun i => (v i).val) →
    ReComp x S r a z → ReComp x S r a y → ReComp x S r a k →
    ReComp x S r a h → ReComp x S r a b →
    (∀ i, z i ≤ (C (r i)).width+1) → (∀ i, y i ≤ 2^(C (r i)).width) →
    (∀ i, k i ≤ (C (r i)).count) →
    (∀ i, h i < 2^(C (r i)).width) → (∀ i, b i < 2^(C (r i)).width) →
    ReComp x S r a (fun i => (C (r i)).allows (v i) (z i) (y i) (k i) (h i) (b i))

section Independent
-- Small reusable constructions on represented values.
variable {C : I → Circuit} {x : I → List X} {S a : I → ℕ}

theorem slotMap (s : Slot → Slot) {q : I → Slot}
    (h : Comp x S a (fun i => (q i).val)) :
    Comp x S a (fun i => (s (q i)).val) :=
  chooseCase Fin.val Fin.val_injective (fun _ j => (s j).val) h
    (fun _j => Comp.constant h.source _)

theorem which {R : ∀ i, (C i).Pool}
    (p : Comp x S a (fun i => (C i).packPool (R i)))
    (s : Slot) : Comp x S a
    (fun i => (C i).P.packed (C i).width (R i s)) := by
  fin_cases s
  · exact p.left
  · exact p.right.left
  · exact p.right.right

theorem chooseSlot {R : ∀ i, (C i).Pool}
    (p : Comp x S a (fun i => (C i).packPool (R i)))
    {q : I → Slot}
    (h : Comp x S a (fun i => (q i).val)) :
    Comp x S a (fun i => (C i).P.packed (C i).width (R i (q i))) :=
  chooseCase Fin.val Fin.val_injective (fun i k => (C i).P.packed (C i).width (R i k)) h (which p)

theorem combinePool {R : ∀ i, (C i).Pool}
    (p : ∀ s : Slot, Comp x S a (fun i => (C i).P.packed (C i).width (R i s))) :
    Comp x S a (fun i => (C i).packPool (R i)) :=
  (p 0).pair ((p 1).pair (p 2))

variable (s : Fits S (fun i => (C i).P.n ^ ((C i).width+1)))
    (p : Comp x S a (fun i => (C i).P.n))
    (q : Comp x S a (fun i => (C i).width))
include s p q

theorem plusComp {R : ∀ i, (C i).Pool}
    (w : Comp x S a (fun i => (C i).packPool (R i))) {t : I → Slot}
    (v : Comp x S a (fun i => (t i).val)) {d : ∀ i, (C i).Vec}
    (h : Comp x S a (fun i => (C i).P.packed (C i).width (d i))) :
    Comp x S a (fun i => (C i).packPool ((C i).P.plus (R i) (t i) (d i))) := by
  apply combinePool
  intro k
  have e := which w k
  have l : Comp x S a (fun i => (C i).P.packed (C i).width
      (fun j => R i k j + d i j)) := by
    apply vector s p q _
    intro U r a j u c g
    let f := fun i => (C (r i)).P
    have x := u.trans (p.pull r)
    refine fieldAdd (P := f) x ?_ ?_
    · exact coord (s.pull r) x (u.trans (e.pull r)) c g
    · exact coord (s.pull r) x (u.trans (h.pull r)) c g
  refine ((v.eq (Comp.constant v.source k.val)).iteB l e).congr (fun i => ?_)
  by_cases g : k = t i
  · simp [← g,plus_at]
  · have f := Fin.val_injective.ne (Ne.symm g)
    simp [f,(C i).P.plus_other _ _ g]

theorem jump {b : ∀ i, (C i).F} (w : Comp x S a (fun i => (b i).val))
    {g : I → ℕ} (h : Comp x S a g) :
    Comp x S a (fun i => (C i).P.packed (C i).width
      ((C i).P.multiple (b i) ((C i).P.aug (C i).width (g i)))) := by
  apply vector s p q _
  intro U r a j e c m
  have x := e.trans (p.pull r)
  exact fieldMul x (e.trans (w.pull r)) (valCast x
    (wordBit (s.pull r) x (e.trans (q.pull r)) (e.trans (h.pull r)) c m))

theorem jumpOne {b : ∀ i, (C i).F} (w : Comp x S a (fun i => (b i).val))
    {g : I → ℕ} (h : Comp x S a g) :
    Comp x S a (fun i => (C i).P.packed (C i).width
      ((C i).P.spike (b i) (g i))) := by
  apply vector s p q _
  intro U r a j e c m
  have x := e.trans (p.pull r)
  refine ((c.eq (e.trans (h.pull r))).iteB (e.trans (w.pull r)) (valZero x)).congr
    (fun i => ?_)
  by_cases f : j i = g (r i) <;> simp [spike,f]

theorem formComp (k : Pc) {X' : ∀ i, (C i).Request} (w : Comp x S a
      (fun i => (C i).packX (X' i)))
    (r : Comp x S a (fun i => (C i).count))
    {s' z y j m : I → ℕ} {b g : ∀ i, (C i).F} (c₁ : Comp x S a s') (c₂ : Comp x S a z)
    (c₃ : Comp x S a y) (c₄ : Comp x S a j) (c₅ : Comp x S a m)
    (c₆ : Comp x S a (fun i => (b i).val)) (c₇ : Comp x S a (fun i => (g i).val)) :
    Comp x S a (fun i => (C i).packFrame ((C i).form (X' i) k (s' i) (z i) (y i)
      (j i) (m i) (b i) (g i))) :=
  w.pair ((Comp.constant w.source k.code).pair
    ((p.min c₁).pair ((q.plus1.min c₂).pair
      ((((Comp.constant p.source 2).pow q (fitBitsD s)).min c₃).pair
        ((r.min c₄).pair ((p.min c₅).pair (c₆.pair c₇)))))))
end Independent

namespace Ready
variable {C : I → Circuit} {x : I → List X} {S cp : I → ℕ}

theorem uniformDegree (c : Ready C x S cp) :
    Comp x S cp (fun i => (C i).outerDegree) :=
  c.countOf.plus1.mul c.widthOf

theorem modulusN (c : Ready C x S cp) :
    Comp x S cp (fun i => (C i).P.n) :=
  c.uniformDegree.chosenN

theorem frameSpace (c : Ready C x S cp) {r : U → I} (f : ∀ i, (C (r i)).Frame) :
    Fits (fun i => S (r i)) (fun i => (C (r i)).packFrame (f i)) := by
  have h₁ := c.fitNodes.pull r
  have h₂ := c.modulusN.target.pull r
  have h₃ := c.widthOf.target.pull r
  have h₄ := c.countOf.target.pull r
  have h₅ := (fitBitsD c.fitRegisters).pull r
  have w (g : ∀ i, (C (r i)).F) := fitElement (P := fun i => (C (r i)).P) h₂ g
  have q : Fits (fun i => S (r i)) (fun i => (C (r i)).packX (f i).x) :=
    ((Fits.const _ 3).mono (fun i => (f i).x.target.isLt.le)).pair
      ((h₁.mono (fun i => (f i).x.node.isLt.le)).pair (w _))
  refine q.pair (((Fits.const _ 7).mono ?_).pair
    ((h₂.mono ?_).pair (((h₃.add (Fits.const _ 1)).mono ?_).pair
       ((h₅.mono ?_).pair ((h₄.mono ?_).pair ((h₂.mono ?_).pair ((w _).pair (w _))))))))
  · intro i; cases (f i).pc <;> decide
  all_goals intro i
  · exact Nat.le_of_lt_succ (f i).s.isLt
  · exact Nat.le_of_lt_succ (f i).z.isLt
  · exact Nat.le_of_lt_succ (f i).y.isLt
  · exact Nat.le_of_lt_succ (f i).i.isLt
  · exact Nat.le_of_lt_succ (f i).r.isLt

theorem poolSpace (c : Ready C x S cp) {r : U → I} (R : ∀ i, (C (r i)).Pool) :
    Fits (fun i => S (r i)) (fun i => (C (r i)).packPool (R i)) := by
  have f (j : Slot) := fitPacked (P := fun i => (C (r i)).P)
    (c.fitRegisters.pull r) (fun i => R i j)
  exact (f 0).pair ((f 1).pair (f 2))
end Ready
end Circuit
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Tour
open Bin Modulus Fifths.Comp Radix
variable {I X U : Type}

attribute [local irreducible] Fifths.Modulus.chosen Fifths.Bin.pair
structure Runnable (D : I → Tour) (x : I → List X) (S cp : I → ℕ) : Prop where
  kOf : Comp x S cp (fun i => (D i).k)
  cOf : Comp x S cp (fun i => (D i).c)
  nOf : Comp x S cp (fun i => (D i).N)
  fitReg : Fits S (fun i => (D i).circuit.P.n ^ ((D i).width+1))
  initOf : Comp x S cp (fun i => (D i).init)
  tapeOf : ∀ {U : Type} (r : U → I) {a b : U → ℕ}, ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a b → ReComp x S r a (fun i => (D (r i)).tape (b i))
  selectOf : ∀ {U : Type} (r : U → I) {a b : U → ℕ}, ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a b → (∀ i, b i < (D (r i)).m) →
    ReComp x S r a (fun i => (D (r i)).sel (b i))
  visitOf : ∀ {U : Type} (r : U → I) {a b h : U → ℕ}, ReComp x S r a (fun i => cp (r i)) →
    ReComp x S r a b → ReComp x S r a h → (∀ i, b i < (D (r i)).m) →
    (∀ i, h i < (D (r i)).m^(D (r i)).b) →
    ReComp x S r a (fun i => let q := (D (r i)).visit (b i) (h i); Bin.pair q.1 q.2)

variable {D : I → Tour} {x : I → List X} {S cp : I → ℕ}
namespace Runnable

theorem strideOf (h : Runnable D x S cp) :
    Comp x S cp (fun i => (D i).stride) :=
  (h.nOf.add h.kOf).plus1
theorem totalOf (h : Runnable D x S cp) :
    Comp x S cp (fun i => (D i).total) :=
  h.kOf.plus1.mul h.strideOf
theorem bOf (h : Runnable D x S cp) :
    Comp x S cp (fun i => (D i).b) := h.kOf.mul h.kOf
theorem widthOf (h : Runnable D x S cp) :
    Comp x S cp (fun i => (D i).width) := h.cOf.mul h.bOf.plus1

theorem powFit (h : Runnable D x S cp) :
    Fits S (fun i => (D i).m ^ ((D i).b+1)) := by
  refine (fitBitsD h.fitReg).congr (fun i => (D i).powers _)

theorem powersFit (h : Runnable D x S cp) {u : U → ℕ} (r : U → I)
    (q : ∀ i, u i ≤ (D (r i)).b+1) :
    Fits (fun i => S (r i)) (fun i => (D (r i)).m ^ u i) :=
  (h.powFit.pull r).mono (fun i => Nat.pow_le_pow_right (D (r i)).m_pos (q i))

theorem mOf (h : Runnable D x S cp) :
    Comp x S cp (fun i => (D i).m) := by
  have g := powersFit h id (fun i => Nat.succ_le_succ (Nat.zero_le (D i).b))
  exact (Comp.constant h.cOf.source 2).pow h.cOf (g.congr (fun i => by simp [m]))

theorem last_bit (h : Runnable D x S cp) {r : U → I} {a b k : U → ℕ}
    (p : ReComp x S r a (fun i => cp (r i)))
    (q : ReComp x S r a b) (z : ReComp x S r a k) (g : ∀ i, k i ≤ (D (r i)).width+1) :
    ReComp x S r a (fun i => Modulus.augBit (D (r i)).width (b i) (k i)) := by
  have w := p.trans (h.widthOf.pull r)
  have f := (((fitBitsD h.fitReg).pull r).mul (Fits.const _ 2)).mono (g := fun i => 2^k i)
    (fun i => by
      simpa only [pow_succ] using Nat.pow_le_pow_right (show 0 < 2 by omega) (g i))
  have l := digit (Comp.constant p.source 2) q z f
  exact ((z.lt w).iteB l ((z.eq w).iteB
    (Comp.constant p.source 1) (Comp.constant p.source 0))).congr (fun i => by simp [augBit])

def replayCode (r : ℕ × Bool) : ℕ := Bin.pair r.1 r.2.toNat

theorem replay_comp (h : Runnable D x S cp)
    (g : ∀ i, (D i).FiniteWords)
    {r : U → I} {a b Z j n : U → ℕ}
    (p : ReComp x S r a (fun i => cp (r i)))
    (q : ReComp x S r a b) (z : ReComp x S r a Z)
    (v : ReComp x S r a j) (w : ReComp x S r a n)
    (l : ∀ i, n i ≤ (D (r i)).b) :
    ReComp x S r a (fun i => replayCode ((D (r i)).replay (j i) (Z i) (b i) (n i))) := by
  let R := fun (i : U) (y) => (D (r i)).replay (j i) (Z i) (b i) y
  have E (i : U) (m : ℕ) : (R i m).1 < (D (r i)).m^(D (r i)).b :=
    (D (r i)).replay_lt (g _) _ _ _ _
  have A := p.trans (h.mOf.pull r)
  have B := A.pow (p.trans (h.bOf.pull r)) (h.powersFit r (fun i => Nat.le_succ _))
  let f : U → ℕ → ℕ := fun i y => replayCode (R i y)
  refine fold f w ((q.mod B).pair (Comp.constant p.source 1)) ?_ ?_
  · let s : Through n → U := fun i => i.1.1
    exact ((B.target.pull s).mono (fun i => (E _ _).le)).pair
      ((Fits.const _ 1).mono (fun i => Bool.toNat_le _))
  intro e c₁ c₂ c₃
  let s : Before n → U := fun i => i.1.1
  let t : Before n → I := fun i => r (s i)
  let k := fun (i : Before n) => i.1.2
  have ap := c₁.trans (p.pull s)
  have az := c₁.trans (z.pull s)
  have bm := ap.trans (h.mOf.pull t)
  have u (i : Before n) : i.1.2+1 ≤ (D (t i)).b :=
    le_trans (Nat.succ_le_of_lt i.2) (l (s i))
  have b₁ := digit bm az c₂ (h.powersFit t (fun i => by
    have := u i; omega))
  have b₂ := digit bm az c₂.plus1 (h.powersFit t (fun i => Nat.le_succ_of_le (u i)))
  have d := h.selectOf t ap b₁ (fun i => get_lt (D (t i)).m_pos _ _)
  have o := h.visitOf t ap b₁ c₃.left
    (fun i => get_lt (D (t i)).m_pos _ _) (fun i => E (s i) (k i))
  let Y := fun i => get (D (t i)).m (Z (s i)) (k i)
  refine ((d.eq (c₁.trans (v.pull s))).iteB
    (o.right.pair (c₃.right.both (o.left.eq b₂))) c₃).congr ?_
  intro i
  change _ = replayCode ((D (t i)).replayStep (j (s i)) (Z (s i)) (k i) (R (s i) (k i)))
  dsimp only [replayStep]
  split -- determine which if (guard)
  · rename_i a
    rw [ite_eq_left (of_decide_eq_true a)]
    rfl
  · rename_i a
    rw [ite_eq_right (fun y => a (decide_eq_true y))]


section
variable (h : Runnable D x S cp)
    {r : U → I} {v : ∀ i, (D (r i)).Vertex} {a : U → ℕ}
    (p : ReComp x S r a (fun i => cp (r i)))
    (b : ReComp x S r a (fun i => (v i).val))
include h p

theorem makeV {e j : U → ℕ} (l : ReComp x S r a e) (q : ReComp x S r a j) :
    ReComp x S r a (fun i => ((D (r i)).mkV (e i) (j i)).val) :=
  ((l.mul (p.trans (h.strideOf.pull r))).add q).mod (p.trans (h.totalOf.pull r))

include b
theorem colOf :
    ReComp x S r a (fun i => (D (r i)).col (v i)) :=
  b.mod (p.trans (h.strideOf.pull r))
theorem epochOf :
    ReComp x S r a (fun i => (D (r i)).epoch (v i)) :=
  b.div (p.trans (h.strideOf.pull r))

theorem headOf :
    ReComp x S r a (fun i => ((D (r i)).header (v i)).val) := by
  have d := p.trans (h.kOf.pull r)
  have N := p.trans (h.nOf.pull r)
  have c := h.colOf p b
  have e := h.epochOf p b
  refine ((c.le N).iteB (h.makeV p e.minus1 (N.add d))
    (h.makeV p e (N.add (c.sub N).minus1))).congr ?_
  intro i
  by_cases q : (D (r i)).col (v i) ≤ (D (r i)).N <;> simp [hV,header,q,round]

theorem proposalOf {y f : U → ℕ} (l : ReComp x S r a f) (g : ReComp x S r a y) :
    ReComp x S r a (fun i => (D (r i)).proposal (v i) (f i) (y i)) := by
  have d := p.trans (h.kOf.pull r)
  have N := p.trans (h.nOf.pull r)
  have e := (((h.colOf p b).sub N).minus1.mul d).plus1
  have u := (p.trans (h.mOf.pull r)).pow e (h.powersFit r (fun i => ?_))
  · exact (l.mod u).add (u.mul g)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (D (r i)).k
    (Nat.le_trans (Nat.sub_le ((D (r i)).round (v i)) 1) ((D (r i)).round_le (v i)))) 1
end

theorem ready (h : Runnable D x S cp) (f : ∀ i, (D i).FiniteWords) :
    Circuit.Ready (fun i => (D i).circuit) x S cp := by
  refine ⟨h.widthOf,h.nOf,h.totalOf.target,h.fitReg,?_,?_,?_,?_⟩
  · intro U r a v p b
    have c := h.colOf p b
    have N := p.trans (h.nOf.pull r)
    have k := c.le N
    refine ⟨((h.epochOf p b).eq (Comp.constant c.source 0)).both k, ?_,h.headOf p b,?_⟩
    · exact (k.iteB (Comp.constant c.source 0)
        (p.trans (((h.cOf.mul h.kOf)).pull r))).congr (fun i => by simp [circuit,guesses,guessLength])
    · exact ((c.lt N).iteB (h.tapeOf r p c) (p.trans (h.initOf.pull r))).congr
        (fun i => by simp [circuit,firstOf])
  · intro U r a v k p b c _
    have d := h.epochOf p b
    have y := h.colOf p b
    have N := p.trans (h.nOf.pull r)
    refine ((y.lt N).iteB (h.makeV p d.minus1 y) ((y.eq N).iteB (h.headOf p b)
      (h.makeV p d c))).congr (fun i => ?_)
    by_cases l : (D (r i)).col (v i) < (D (r i)).N
    · simp [circuit,childrenOf,l]
    · by_cases m : (D (r i)).col (v i) = (D (r i)).N <;> simp [circuit,childrenOf,l,m]
  · intro U r a v z y u p b c d e l _ _
    have w := h.colOf p b
    have N := p.trans (h.nOf.pull r)
    have j := p.trans (h.bOf.pull r)
    have m := p.trans (h.mOf.pull r)
    have A := digit m e j (h.powersFit r (fun i => Nat.le_succ (D (r i)).b))
    have q := h.proposalOf p b e d
    have o := h.last_bit p A c l
    have s := h.last_bit p q c l
    exact ((w.lt N).iteB (Comp.constant w.source 1) ((w.eq N).iteB o s)).congr
      (fun i => by simp [circuit,offer])
  · intro U r a v z y k l w p b c d e g u m _ _ _ _
    have N := p.trans (h.nOf.pull r)
    have B := p.trans (h.bOf.pull r)
    have j := h.colOf p b
    have A := h.replay_comp f p u g j B (fun _ => le_refl _)
    have o := h.proposalOf p b g d
    have q := h.replay_comp f p u o e ((j.sub N).mul (p.trans (h.kOf.pull r)))
      (fun i => Nat.mul_le_mul_right (D (r i)).k ((D (r i)).round_le (v i)))
    have J := h.last_bit p A.left c m
    have T := Comp.constant (x := fun i => x (r i)) p.source 1
    exact ((j.lt N).iteB ((e.eq (Comp.constant p.source 0)).iteB J T)
      ((j.eq N).iteB T q.right)).congr (fun i => by simp [circuit,validAt,round])
end Runnable
end Fifths.Tour

end OAI
end
end

section
section
namespace OAI

namespace Fifths.SM

/-! I/O adaptors. Scan the extra read-only tape into a stack; return
the heads home. Terminal values of fixed bit bound can be returned
directly in finite control. -/
variable {X K : Type} [DecidableEq K]

section Load

def inputSeek (d : Dir) (ops : K → StOp := fun _ => .keep) : StChange Unit K :=
  ⟨{darg := fun _ => d}, ops⟩

def endStep (r : Reads X Unit) (_ : K → Option Bool) :
    Option Unit × StChange Unit K :=
  match r.sarg () with
  | .right => (some (), .none)
  | _ => (none,inputSeek .R (fun _ => .keep))

def readStep (k : K) (r : Reads X Unit) (_ : K → Option Bool) :
    Option Unit × StChange Unit K :=
  match r.sarg () with
  | .left => (some (), .none)
  | .right => (none, inputSeek .L (fun _ => .keep))
  | .sym b => (none, inputSeek .L (Function.update (fun _ => .keep) k (.push b)))

def loader (k : K) : SM X Unit K Unit :=
  (act endStep).loop.seq (act (readStep k)).loop

def just (k : K) (l : List Bool) (p : ℕ) : Store Unit K :=
  ⟨{parg := fun _ => p}, fun y => if y = k then l else []⟩

theorem just_ok (k : K) (l : List Bool) (p) {B} (o : l.length ≤ B) :
    (just k l p).ok B := by
  intro y
  by_cases h : y = k <;> simp [just,h,o]

theorem loader_end (i : Inputs X Unit) (k : K) (B : ℕ) :
    (act endStep).loop.Exec i B (just k [] 0) (just k [] ((i.arg ()).length+1)) () := by
  let n := (i.arg ()).length
  have o (p : ℕ) : (just k [] p).ok B := just_ok _ _ _ (by simp)
  suffices h : ∀ l p, p+l = n+1 → (act endStep).loop.Exec i B (just k [] p)
      (just k [] (n+1)) () from h (n+1) 0 (by simp)
  intro l
  induction l with
  | zero =>
    intro p e
    have q : p = n+1 := by omega
    subst p
    refine loop_stop _ (exec_act (c := .none) ?_ (o _) (o _))
    have g : ((just k [] (n+1)).ro.see i).sarg () = .right :=
      (Mark.see_right ..).mpr (Nat.lt_succ_self n)
    simp [endStep,g]
  | succ l ih =>
    intro p e
    let s := just k [] p
    have g : (s.ro.see i).sarg () ≠ .right := by
      change Mark.see (i.arg ()) p ≠ _
      rw [ne_eq,Mark.see_right]
      have h : p ≤ n := by omega
      exact not_lt.mpr h
    let c : StChange Unit K := inputSeek .R (fun _ => .keep)
    have f : endStep (s.ro.see i) s.see = (none,c) := by
      cases h : (s.ro.see i).sarg ()
      · simp [endStep,h,c]
      · simp [endStep,h,c]
      · contradiction
    have j : s.perform i c = just k [] (p+1) := by
      refine Store.ext' ?_ ?_
      · dsimp [s,Store.perform,Readers.walk,c,just,inputSeek]
        congr
        funext y
        cases y
        have h : ¬ n < p := by omega
        simp [Mark.walk,show ¬(i.arg ()).length < p from h]
      · intro _; rfl
    have h := exec_act f (show s.ok B from o p) (j.symm ▸ o _)
    rw [j] at h
    exact loop_continue _ h (ih (p+1) (by omega))

theorem loader_start (i : Inputs X Unit) (k : K) {B : ℕ}
    (p : (i.arg ()).length ≤ B) :
    (act (readStep k)).loop.Exec i B
      (just k [] ((i.arg ()).length+1)) (just k (i.arg ()) 0) () := by
  let w := i.arg ()
  have g : ∀ l r : List Bool, w = l.reverse ++ r →
      (act (readStep k)).loop.Exec i B (just k r l.length) (just k w 0) () := by
    intro l
    induction l with
    | nil =>
      intro r e
      have eqn : r = w := by simpa using e.symm
      subst r
      have o : (just k w 0).ok B := just_ok _ _ _ p
      exact loop_stop _ (exec_act (c := .none) rfl o o)
    | cons a l ih =>
      intro r e
      have f : w = l.reverse ++ a :: r := by simpa using e
      have h : (a::r).length ≤ B := by
        change w.length ≤ B at p
        rw [f,List.length_append] at p
        omega
      let s := just k r (a::l).length
      have o : s.ok B := just_ok _ _ _ (by simp at h; omega)
      let c : StChange Unit K := inputSeek .L (Function.update (fun _ => .keep) k (.push a))
      have eqn : readStep k (s.ro.see i) s.see = (none,c) := by
        have m : (s.ro.see i).sarg () = .sym a := by
          change Mark.see w (_+1) = _
          simp [Mark.see,f]
        simp [readStep,m,c]
      have j : s.perform i c = just k (a::r) l.length := by
        refine Store.ext' ?_ ?_
        · dsimp [s,Store.perform,c,inputSeek,just,Readers.walk,Mark.walk]
        · intro y
          by_cases e : y = k <;> simp [Store.perform,c,inputSeek,s,just,e,StOp.apply]
      have v := exec_act eqn o (j.symm ▸ just_ok _ _ _ h)
      rw [j] at v
      exact loop_continue _ v (ih (a::r) f)
  let s := just k [] (w.length+1)
  have o : s.ok B := just_ok _ _ _ (by simp)
  let c : StChange Unit K := inputSeek .L (fun _ => .keep)
  have eqn : readStep k (s.ro.see i) s.see = (none,c) := by
    have m : (s.ro.see i).sarg () = .right :=
      (Mark.see_right ..).mpr (Nat.lt_succ_self w.length)
    simp [readStep,m,c]
  have j : s.perform i c = just k [] w.reverse.length := by
    refine Store.ext' ?_ ?_
    · dsimp [s,c,inputSeek,just,Store.perform,Readers.walk,Mark.walk]
      simp
    · intro _; rfl
  have v := exec_act eqn o (j.symm ▸ just_ok _ _ _ (show [].length ≤ B from Nat.zero_le _))
  rw [j] at v
  exact loop_continue _ v (g w.reverse [] (by simp))

theorem exec_loader (i : Inputs X Unit) (k : K) {B}
    (p : (i.arg ()).length ≤ B) :
    (loader k).Exec i B (Store.init (fun _ => [])) (just k (i.arg ()) 0) () := by
  have e : just k [] 0 = Store.init (fun _ => []) := by
    refine Store.ext' rfl ?_; simp [just,Store.init]
  rw [← e]
  exact exec_seq (loader_end i k _) (loader_start i k p)
end Load

section Decode
variable {J Y : Type}

/-- The (fixed) program is specialized to a maximum length. -/
def understand (k : K) : ℕ → (List Bool → Y) → SM X J K Y
  | 0,d => pure (d [])
  | n+1,d => (pop k).bind fun
    | none => pure (d [])
    | some b => understand k n (fun l => d (b :: l))

-- Zero length when trivial case, get empty; also restore to empty.
theorem exec_understand {i : Inputs X J} {s : Store J K} {B} (k : K) (n : ℕ)
    (d : List Bool → Y) (o : s.ok B) (h : (s.st k).length ≤ n) :
    (understand k n d).Exec i B s (s.set k []) (d (s.st k)) := by
  induction n generalizing s d with
  | zero =>
    have e : s.st k = [] := by simpa using h
    have f : s.set k [] = s := by rw [← e]; simp
    rw [e,f]
    exact exec_pure o
  | succ n ih =>
    have p := exec_pop (i := i) k o
    cases e : s.st k with
    | nil =>
      simp only [e,List.tail_nil,List.head?_nil] at p
      unfold understand
      refine exec_bind _ _ p ?_
      exact exec_pure p.endOk
    | cons b l =>
      simp only [e,List.tail_cons,List.head?_cons] at p
      unfold understand
      refine exec_bind _ _ p ?_
      have q := ih (fun l => d (b::l)) p.endOk (by simp; simpa [e] using h)
      simpa only [Store.set_set,Store.set_same] using q
end Decode
end Fifths.SM

end OAI
end
end

section
section
namespace OAI

/-! Compilation of stack space-bounded algorithms to Turing machines. -/
namespace Fifths

namespace Tape
def packStack : List Bool → Tape (Option Bool)
  | [] => init none
  | b :: l =>
    let t := packStack l
    ⟨t.pos + 1, Function.update t.sym (t.pos + 1) (some b)⟩

@[simp] theorem packStack_see (l : List Bool) : (packStack l).see = l.head? := by
  cases l <;> simp [packStack, see, init]
theorem packStack_pos (l : List Bool) : (packStack l).pos = (l.length : ℤ) := by
  induction l <;> simp [packStack, init, *]
theorem packStack_over (l : List Bool) (p : ℤ) (h : (packStack l).pos < p) :
    (packStack l).sym p = none := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    dsimp only [packStack] at h ⊢
    rw [Function.update_of_ne (ne_of_gt h)]
    apply ih; omega

end Tape

namespace StOp
abbrev Cell := Option Bool

/-- Empty has its head on a blank. All other heads read the top. -/
def first (o : StOp) (r : Cell) : WriteMove Cell := match o with
  | keep => ⟨r,.N⟩
  | push _ => ⟨r,.R⟩
  | pop => ⟨none, if r.isSome then .L else .N⟩

def second (o : StOp) (r : Cell) : WriteMove Cell :=
  ⟨match o with | push b => some b | _ => r, .N⟩

def middle (l : List Bool) (o : StOp) : Tape Cell :=
  (Tape.packStack l).perform (o.first l.head?)

theorem middle_pos (l : List Bool) (o : StOp) :
    (middle l o).pos = ((o.apply l).length : ℤ) := by
  cases o <;> cases l <;>
    simp [middle, first, Tape.perform, Tape.packStack_pos, apply]

theorem second_middle (l : List Bool) (o : StOp) :
    (middle l o).perform (o.second (middle l o).see) =
      Tape.packStack (o.apply l) := by
  open Tape in
  have hs (t : Tape Cell) :
      t.perform ⟨t.see, .N⟩ = t := by simp [perform, see]
  cases o with
  | keep =>
    change (middle l _).perform ⟨_, .N⟩ = Tape.packStack l
    rw [hs]
    unfold middle
    rw [← Tape.packStack_see]
    exact hs _
  | push b =>
    unfold middle
    rw [← Tape.packStack_see]
    simp only [first, Tape.see, second, Tape.perform, Dir.delta, Function.update_eq_self,
      add_zero, apply, Tape.packStack]
  | pop =>
    change (middle l _).perform ⟨_, .N⟩ = _
    rw [hs]
    cases l with
    | nil =>
      change (Tape.packStack []).perform ⟨(Tape.packStack []).see, .N⟩ = _
      exact hs _
    | cons b l =>
      have h := Tape.packStack_over l ((Tape.packStack l).pos + 1) (by omega)
      simp [middle, Tape.packStack, Tape.perform, first, apply, ← h]

end StOp

namespace SM
variable {X J K Y : Type} [Fintype K] (M : SM X J K Y)

def toTM : TM X J Y where
  Q := M.Q ⊕ M.Q × (K → StOp)
  K := K
  W := fun _ => StOp.Cell
  blank := fun _ => none
  start := Sum.inl M.start
  table := fun q r t =>
    match q with
    | .inl q =>
      match M.table q r t with
      | .inl y => .inl y
      | .inr c => .inr
        ⟨Sum.inr (c.next, c.ops), c.advance, fun k => StOp.first (c.ops k) (t k)⟩
    | .inr (q, ops) => .inr ⟨.inl q, {}, fun k => StOp.second (ops k) (t k)⟩

def encoded (s : M.Cfg) : M.toTM.Cfg :=
  ⟨Sum.inl s.1, s.2.ro, fun k => Tape.packStack (s.2.st k)⟩

def midCfg (i : Inputs X J) (s : M.Cfg) (a : SAction M.Q J K) : M.toTM.Cfg :=
  ⟨Sum.inr (a.next, a.ops), s.2.ro.walk i a.advance,
   fun k => StOp.middle (s.2.st k) (a.ops k)⟩

def window (B : ℕ) : M.toTM.Window :=
  ⟨fun _ => 0, fun _ => B⟩

theorem toTM_step (i : Inputs X J) (w : M.Cfg) :
    M.toTM.step i (M.encoded w) =
      match M.table w.1 (w.2.ro.see i) w.2.see with
      | Sum.inl y => Sum.inl y
      | Sum.inr a => Sum.inr (M.midCfg i w a) := by
  dsimp only [TM.step, toTM, encoded]
  have h : (fun k => (Tape.packStack (w.2.st k)).see) = w.2.see := by
    ext; simp [Store.see]
  rw [h]
  cases M.table w.1 (w.2.ro.see i) w.2.see with
  | inl => rfl
  | inr c =>
    simp [midCfg, StOp.middle]
    rfl

theorem toTM_mid (i : Inputs X J) (s : M.Cfg) (a : SAction M.Q J K) :
    M.toTM.step i (M.midCfg i s a) =
      Sum.inr (M.encoded (a.next, s.2.perform i a.toStChange)) := by
  simp only [TM.step, midCfg, toTM, encoded, Readers.stationary, Store.perform,
    StOp.second_middle]

theorem encoded_ok {s : M.Cfg} {B} (o : s.2.ok B) : (M.window B).ok (M.encoded s) := by
  intro k
  change -(0 : ℤ) ≤ (Tape.packStack _).pos ∧ (Tape.packStack (s.2.st k)).pos ≤ B
  simp [Tape.packStack_pos, o k]

theorem mid_ok {s : M.Cfg} {i : Inputs X J} {a : SAction M.Q J K} {B}
    (o : (s.2.perform i a.toStChange).ok B) :
    (M.window B).ok (M.midCfg i s a) := by
  intro k
  change -(0 : ℤ) ≤ (StOp.middle _ _).pos ∧
    (StOp.middle (s.2.st k) (a.ops k)).pos ≤ B
  simp only [StOp.middle_pos]
  have h : ((a.ops k).apply (s.2.st k)).length ≤ B := o k
  omega

theorem toTM_run {i : Inputs X J} {B} {s t : M.Cfg} {y}
    (e : M.Run i B s t y) :
    Runs (M.toTM.step i) (M.window B).ok (M.encoded s) (M.encoded t) y := by
  induction e with
  | @stop s y o eqn =>
    apply Runs.stop (M.encoded_ok o)
    unfold step at eqn
    cases h : M.table s.1 (s.2.ro.see i) s.2.see with
    | inl => rw [toTM_step, h]; simpa [h] using eqn
    | inr => rw [h] at eqn; contradiction
  | @step s w t y o eqn tail ih =>
    unfold step at eqn
    cases h : M.table s.1 (s.2.ro.see i) s.2.see with
    | inl => rw [h] at eqn; contradiction
    | inr a =>
      simp only [h, Sum.inr.injEq] at eqn
      subst w
      exact .step (M.encoded_ok o) (by rw [toTM_step, h])
        (.step (M.mid_ok tail.startOk) (M.toTM_mid i s a) ih)

def multiplier : ℕ :=
  ∑ k : M.toTM.K, M.toTM.width k

theorem window_bits (B) : (M.window B).bits = M.multiplier * (B+1) := by
  simp only [TM.Window.bits, window, zero_add, multiplier, Finset.sum_mul]; ac_rfl
theorem toTM_within {i : Inputs X J} {B} {t : Store J K} {y}
    (e : M.Exec i B (.init (fun _ => [])) t y) :
    M.toTM.Within i y (M.multiplier * (B+1)) := by
  obtain ⟨q,e⟩ := e
  exact ⟨M.window B, le_of_eq (M.window_bits B), _, M.toTM_run e⟩

end SM
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths
variable {X I J K Y : Type}


namespace SM
open Bin

-- From an injective natural coding on a fixed finite alphabet.
noncomputable def decode (base : Y) (e : Y ↪ ℕ) (l : List Bool) : Y := by
  classical exact if h : ∃ y, e y = val l then Classical.choose h else base

theorem decode_code (base : Y) (e : Y ↪ ℕ) (y : Y) :
    decode base e (e y).bits = y := by
  classical
  unfold decode
  split
  next h => exact e.injective ((Classical.choose_spec h).trans (val_bits _))
  next h => exact (h ⟨y,(val_bits _).symm⟩).elim

def charLength [Fintype Y] (e : Y → ℕ) :=
  ∑ y : Y, (e y).size
theorem char_le [Fintype Y] (e : Y → ℕ) (y) : (e y).size ≤ charLength e :=
  Finset.single_le_sum (f := fun y => (e y).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

noncomputable def emit [DecidableEq K] [Fintype Y] (k : K) (base : Y) (e : Y ↪ ℕ) :
    SM X J K Y :=
  understand k (charLength e) (decode base e)

theorem exec_emit [DecidableEq K] [Fintype Y] (k : K) {i : Inputs X J} {s : Store J K}
    (base : Y) (e : Y ↪ ℕ) (y : Y) (h : s.st k = (e y).bits)
    {B} (o : s.ok B) : (emit k base e).Exec i B s (s.set k []) y := by
  have a : (s.st k).length ≤ charLength e := by rw [h,Nat.size_eq_bits_len]; exact char_le _ _
  unfold emit
  simpa only [h, decode_code] using exec_understand (i := i) k _ (decode base e) o a

/-- Uniform conversion with new constant. -/
theorem scaledTM [Fintype K] (M : SM X J K Y) {x : I → Inputs X J} {y : I → Y}
    {S : I → ℕ} (c : ℕ)
    (r : ∀ i, ∃ t, M.Exec (x i) (c*(S i+1)) (.init (fun _ => [])) t (y i)) :
    ∃ d, ∀ i, M.toTM.Within (x i) (y i) (d*(S i+1)) := by
  let q := M.multiplier
  refine ⟨q*(c+1), fun i => ?_⟩
  obtain ⟨t,h⟩ := r i
  apply (M.toTM_within h).mono
  change q * (c*(S i+1)+1) ≤ q*(c+1)*(S i+1)
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul]; omega
end SM

namespace Comp
open Bin Function
variable [Fintype Y] {x : I → List X} {y : I → Y} {S a : I → ℕ}

/-- Binary result of a uniform register computation can also be
returned directly in finite control. -/
theorem withBinary (base : Y) (d : Y ↪ ℕ) (h : Comp x S a (fun i => d (y i))) :
    ∃ (M : TM X Unit Y) (c : ℕ), ∀ i,
      M.Within (binaryIn (x i) (fun _ => a i)) (y i) (c*(S i+1)) := by
  classical
  obtain ⟨K,p,M,c,r⟩ := h
  have := p
  let k : Unit ⊕ K := .inl ()
  let N := (SM.loader k).seq ((M.withArgs Unit).seq (SM.emit k base d))
  refine ⟨N.toTM, SM.scaledTM N c (fun i => ?_)⟩
  let u := binaryIn (x i) (fun (_ : Unit) => a i)
  let B := c*(S i+1)
  have g : (M.withArgs Unit).Exec u B
      (SM.storeArgs (J := Unit) (fun _ => 0) (singleton K (a i)))
      (SM.storeArgs (J := Unit) (fun _ => 0) (singleton K (d (y i)))) () :=
    M.args_exec (fun _ => 0) (r i)
  have v := SM.exec_loader u k (show (u.arg ()).length ≤ B from g.startOk k)
  have e : SM.just k (u.arg ()) 0 = SM.storeArgs (J := Unit) (fun _ => 0) (singleton K (a i)) := by
    refine Store.ext' rfl ?_
    rintro (t|t)
    · cases t; simp only [SM.just, k, ↓reduceIte]
      rfl
    · simp only [SM.just, k, Sum.inr_ne_inl, ite_false, if_false]
      rfl
  rw [e] at v
  exact ⟨_,SM.exec_seq v (SM.exec_seq g (SM.exec_emit k base d _ rfl g.endOk))⟩

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

/-! Sliding representation of a tape/configuration for emulating a
multi-work-tape program with stacks. -/
namespace Fifths

structure WorkSplit (A : Type) where
  center : A
  lo : List A
  hi : List A

namespace WorkSplit
variable {A : Type}

def init (b : A) : WorkSplit A := ⟨b, [], []⟩
/-- Full-tape agreement (padding by blank), plus inclusion of both
lists in the allowed tape window. -/
structure Good (z : WorkSplit A) (t : Tape A) (b : A) (l r : ℕ) : Prop where
  see : t.see = z.center
  down : ∀ n : ℕ, t.sym (t.pos - (n+1:ℕ)) = (z.lo[n]?).getD b
  up : ∀ n : ℕ, t.sym (t.pos + (n+1:ℕ)) = (z.hi[n]?).getD b
  lb : -(l:ℤ) ≤ t.pos - z.lo.length
  hb : t.pos + z.hi.length ≤ (r:ℤ)

theorem init_good (b : A) (l r) : (init b).Good (Tape.init b) b l r := by
  constructor
  · rfl
  · simp [Tape.init,init]
  · simp [Tape.init,init]
  · simp [Tape.init,init]
  · simp [Tape.init,init]

theorem good_lengths {z : WorkSplit A} {t b l r} (g : z.Good t b l r) :
    z.lo.length ≤ l+r ∧ z.hi.length ≤ l+r := by
  have a := g.lb
  have c := g.hb
  omega

def slide (z : WorkSplit A) (m : WriteMove A) (b : A) : WorkSplit A :=
  match m.dir with
  | .N => ⟨m.sym,z.lo,z.hi⟩
  | .R => ⟨z.hi.head?.getD b, m.sym :: z.lo, z.hi.tail⟩
  | .L => ⟨z.lo.head?.getD b, z.lo.tail, m.sym :: z.hi⟩

theorem good_slide {z : WorkSplit A} {t b l r} (m : WriteMove A)
    (g : z.Good t b l r)
    (hl : -(l:ℤ) ≤ (t.perform m).pos)
    (hr : (t.perform m).pos ≤ (r:ℤ)) :
    (z.slide m b).Good (t.perform m) b l r := by
  obtain ⟨s,d⟩ := m
  rcases g with ⟨e,a,c,u,v⟩
  cases d
  case N =>
    constructor
    · simp [slide,Tape.perform,Tape.see]
    · intro n
      simp only [Tape.perform,Dir.delta, add_zero, slide]
      rw [Function.update_of_ne (by omega)]
      exact a n
    · intro n
      simp only [Tape.perform,Dir.delta, add_zero, slide]
      rw [Function.update_of_ne (by omega)]
      exact c n
    · simpa [Tape.perform,slide] using u
    · simpa [Tape.perform,slide] using v
  case R =>
    constructor
    · simp only [slide,Tape.perform,Tape.see,Dir.delta]
      rw [Function.update_of_ne (by omega)]
      specialize c 0
      cases h : z.hi <;> simpa [h] using c
    · intro n; cases n with
      | zero => simp [Tape.perform,slide]
      | succ n =>
        simp only [Tape.perform,slide,Dir.delta,List.getElem?_cons_succ]
        rw [show t.pos + 1 - (((n+1+1:ℕ)):ℤ) = t.pos - (((n+1:ℕ)):ℤ) by omega,
          Function.update_of_ne (by omega)]
        exact a n
    · intro n
      simp only [Tape.perform,slide,Dir.delta]
      rw [show t.pos + 1 + (((n+1:ℕ)):ℤ) = t.pos + (((n+1+1:ℕ)):ℤ) by omega,
        Function.update_of_ne (by omega)]
      specialize c (n+1)
      cases h : z.hi <;> simpa [h] using c
    · simp only [Tape.perform, slide, Dir.delta, List.length_cons]
      omega
    · cases h : z.hi with
      | nil => simpa [Tape.perform,slide,h] using hr
      | cons a m =>
        simp only [Tape.perform,slide,Dir.delta,h,List.tail_cons]
        rw [h, List.length_cons] at v
        omega
  case L =>
    constructor
    · simp only [slide,Tape.perform,Tape.see,Dir.delta]
      rw [Function.update_of_ne (by omega)]
      specialize a 0
      cases h : z.lo <;> simpa [h,sub_eq_add_neg] using a
    · intro n
      simp only [Tape.perform,slide,Dir.delta]
      rw [show t.pos + -1 - (((n+1:ℕ)):ℤ) = t.pos - (((n+1+1:ℕ)):ℤ) by omega,
        Function.update_of_ne (by omega)]
      specialize a (n+1)
      cases h : z.lo <;> simpa [h] using a
    · intro n; cases n with
      | zero => simp [Tape.perform,slide]
      | succ n =>
        simp only [Tape.perform,slide,Dir.delta,List.getElem?_cons_succ]
        rw [show t.pos + -1 + (((n+1+1:ℕ)):ℤ) = t.pos + (((n+1:ℕ)):ℤ) by omega,
          Function.update_of_ne (by omega)]
        exact c n
    · cases h : z.lo with
      | nil => simpa [Tape.perform,slide,h] using hl
      | cons a m =>
        simp only [Tape.perform,slide,Dir.delta,h,List.tail_cons]
        rw [h, List.length_cons] at u
        omega
    · simp only [Tape.perform,slide,Dir.delta,List.length_cons]
      omega
end WorkSplit

/-- Unlike the work splits, never push either marker. -/
structure ArgSplit where
  center : Mark Bool
  lo : List Bool
  hi : List Bool

namespace ArgSplit
def init (w : List Bool) : ArgSplit := ⟨.left, [], w⟩

inductive Good : ArgSplit → List Bool → ℕ → Prop
  | left (h) : Good ⟨.left, [], h⟩ h 0
  | right (l : List Bool) : Good ⟨.right, l, []⟩ l.reverse (l.length+1)
  | sym (b l h) : Good ⟨.sym b, l, h⟩ (l.reverse ++ b::h) (l.length+1)

theorem good_see {z : ArgSplit} {w p} (g : z.Good w p) :
    Mark.see w p = z.center := by
  cases g with
  | left => rfl
  | right l =>
    simp [Mark.see]
  | sym b l h =>
    simp [Mark.see]

theorem good_lengths {z : ArgSplit} {w p} (g : z.Good w p) :
    z.lo.length ≤ w.length ∧ z.hi.length ≤ w.length := by
  cases g with
  | left => simp
  | right l => simp
  | sym b l h => simp; omega

def slide (z : ArgSplit) (d : Dir) : ArgSplit :=
  match d, z.center with
  | .N, _ | .R, .right | .L, .left => z
  | .R, c =>
    ⟨(z.hi.head?.map Mark.sym).getD .right,
     match c with | .sym b => b :: z.lo | _ => z.lo, z.hi.tail⟩
  | .L, c =>
    ⟨(z.lo.head?.map Mark.sym).getD .left,
     z.lo.tail, match c with | .sym b => b :: z.hi | _ => z.hi⟩

theorem good_slide {z : ArgSplit} {w p} (g : z.Good w p) (d) :
    (z.slide d).Good w (Mark.walk w p d) := by
  cases d with
  | N => exact g
  | R =>
    cases g with
    | left =>
      cases w with
      | nil => exact Good.right []
      | cons b h => exact Good.sym b [] h
    | right l => simpa [Mark.walk,slide] using Good.right l
    | sym b l h =>
      cases h with
      | nil =>
        simpa [Mark.walk,slide] using Good.right (b::l)
      | cons a h =>
        simpa [Mark.walk,slide] using Good.sym a (b::l) h
  | L =>
    cases g with
    | left => exact Good.left w
    | right l =>
      cases l with
      | nil => exact Good.left []
      | cons b l => simpa [Mark.walk,slide] using Good.sym b l []
    | sym b l h =>
      cases l with
      | nil => exact Good.left (b::h)
      | cons a l => simpa [Mark.walk,slide] using Good.sym a l (b::h)
end ArgSplit
end Fifths

end OAI
end
end

section
section
namespace OAI

/-!
Calls to fixed accessor programs can be used in binary stack computations.
The arguments are small (the conversion charges space for them too). Do
not simulate the public input head with a counter: pass it straight
through, and rewind when done.
-/
namespace Fifths

namespace WorkSplit
variable {A : Type}

noncomputable def bit (a x : A) : Bool :=
  @decide (x = a) (Classical.propDecidable _)

noncomputable def buf (z : WorkSplit A) (a : A) (d : Bool) : List Bool :=
  (if d then z.hi else z.lo).map (bit a)

noncomputable def read (b : A) (t : A → Option Bool) : A := by
  classical exact if h : ∃ a, t a = some true then Classical.choose h else b
theorem read_eq (b : A) (l : List A) :
    read b (fun a => (l.map (bit a)).head?) = l.head?.getD b := by
  classical
  cases l with
  | nil => simp [read]
  | cons x l =>
    unfold read
    dsimp
    split
    · rename_i h
      simp [bit]
    · rename_i h
      exfalso; apply h; exact ⟨x, by simp [bit]⟩

noncomputable def stepCenter (b _c : A) (t : A → Bool → Option Bool) (m : WriteMove A) :
    A := match m.dir with
  | .N => m.sym
  | .L => read b (fun a => t a false)
  | .R => read b (fun a => t a true)

noncomputable def stepOp (m : WriteMove A) (a : A) (d : Bool) : StOp :=
  match m.dir, d with
  | .N, _ => .keep
  | .L, false | .R, true => .pop
  | .L, true | .R, false => .push (bit a m.sym)
theorem stepCenter_eq (b : A) (z : WorkSplit A) (m : WriteMove A) :
    stepCenter b z.center (fun a d => (z.buf a d).head?) m =
      (z.slide m b).center := by
  obtain ⟨s, d⟩ := m
  cases d
  · exact read_eq b z.lo
  · rfl
  · exact read_eq b z.hi
theorem stepOp_eq (b : A) (z : WorkSplit A) (m : WriteMove A) (a : A) (d : Bool) :
    (stepOp m a d).apply (z.buf a d) = (z.slide m b).buf a d := by
  obtain ⟨s,f⟩ := m
  cases f <;> cases d <;> simp [stepOp,StOp.apply,buf,slide]
end WorkSplit

namespace ArgSplit
def buf (z : ArgSplit) (d : Bool) : List Bool := if d then z.hi else z.lo

def stepCenter (c : Mark Bool) (t : Bool → Option Bool) (f : Dir) : Mark Bool :=
  match f,c with
  | .N, c | .L, .left | .R, .right => c
  | .L, _ => ((t false).map Mark.sym).getD .left
  | .R, _ => ((t true).map Mark.sym).getD .right

def stepOp (c : Mark Bool) (f : Dir) (d : Bool) : StOp :=
  match f,c with
  | .N, _ | .L, .left | .R, .right => .keep
  | .L, c => if d then match c with | .sym b => .push b | _ => .keep
    else .pop
  | .R, c => if d then .pop
    else match c with | .sym b => .push b | _ => .keep

theorem stepCenter_eq (z : ArgSplit) (f : Dir) :
    stepCenter z.center (fun d => (z.buf d).head?) f = (z.slide f).center := by
  obtain ⟨c,l,h⟩ := z
  cases f <;> cases c <;> rfl

theorem stepOp_eq (z : ArgSplit) (f : Dir) (d : Bool) :
    (stepOp z.center f d).apply (z.buf d) = (z.slide f).buf d := by
  obtain ⟨c,l,h⟩ := z
  cases d <;> cases f <;> cases c <;> rfl
end ArgSplit

namespace TM
variable {X J Y : Type} (M : TM X J Y)

abbrev stkIdx := (((k : M.K) × M.W k) × Bool) ⊕ (J × Bool)
abbrev stkQ := M.Q × ((∀ k : M.K, M.W k) × (J → Mark Bool))

namespace SRep
-- Encoding of a represented configuration in stacks
end SRep

section
variable [Finite J]
noncomputable def asSM : SM X Empty M.stkIdx Y where
  Q := M.stkQ
  start := (M.start, M.blank, fun _ => .left)
  table := fun q r top =>
    match M.table q.1 ⟨r.sx,q.2.2⟩ q.2.1 with
    | .inl y => .inl y
    | .inr a =>
      .inr (.withState
        ⟨{dx := a.advance.dx},
         fun k => match k with
         | .inl (⟨k,w⟩,d) => WorkSplit.stepOp (a.moves k) w d
         | .inr (j,d) => ArgSplit.stepOp (q.2.2 j) (a.advance.darg j) d⟩
        (a.next,
         fun k => WorkSplit.stepCenter (M.blank k) (q.2.1 k)
           (fun w d => top (.inl (⟨k,w⟩, d))) (a.moves k),
         fun j => ArgSplit.stepCenter (q.2.2 j)
           (fun d => top (.inr (j,d))) (a.advance.darg j)))

structure SRep (s : M.Cfg) (i : Inputs X J) (w : M.Window) where
  ws : ∀ k, WorkSplit (M.W k)
  aspl : J → ArgSplit
  wg : ∀ k, (ws k).Good (s.work k) (M.blank k) (w.l k) (w.h k)
  ag : ∀ j, (aspl j).Good (i.arg j) (s.ro.parg j)

namespace SRep
variable {M} {s : M.Cfg} {i : Inputs X J} {w : M.Window}

noncomputable def cfg (z : M.SRep s i w) : M.asSM.Cfg :=
  ((s.state, (fun k => (z.ws k).center), fun j => (z.aspl j).center),
   ⟨{px := s.ro.px}, fun k => match k with
     | .inl (⟨k,a⟩,d) => (z.ws k).buf a d
     | .inr (j,d) => (z.aspl j).buf d⟩)

def after (z : M.SRep s i w)
    (a : TAction M.Q J M.K M.W)
    (q : ∀ k : M.K, -(w.l k : ℤ) ≤ ((s.work k).perform (a.moves k)).pos ∧
      ((s.work k).perform (a.moves k)).pos ≤ w.h k) :
    M.SRep ⟨a.next, s.ro.walk i a.advance, fun k => (s.work k).perform (a.moves k)⟩ i w :=
  ⟨fun k => (z.ws k).slide (a.moves k) (M.blank k),
   fun j => (z.aspl j).slide (a.advance.darg j),
   fun k => WorkSplit.good_slide _ (z.wg k) (q k).1 (q k).2,
   fun j => ArgSplit.good_slide (z.ag j) _⟩

theorem cfg_ok (z : M.SRep s i w) {B} (h : w.bits ≤ B)
    (g : ∀ j, (i.arg j).length ≤ B) : z.cfg.2.ok B := by
  rintro (⟨⟨k,a⟩,d⟩|⟨j,d⟩)
  · have e := WorkSplit.good_lengths (z.wg k)
    have := le_trans (w.span_le k) h
    cases d <;> simp [cfg,WorkSplit.buf] <;> omega
  · have e := ArgSplit.good_lengths (z.ag j)
    specialize g j
    cases d <;> simp [cfg,ArgSplit.buf] <;> omega

-- step uses represented centers; rewrite the original table facts only.
omit [Finite J] in
theorem sees (z : M.SRep s i w) :
    Reads.mk (Mark.see i.publicWord s.ro.px) (fun j => (z.aspl j).center) =
      s.ro.see i := by
  dsimp only [Readers.see]
  congr
  ext j
  exact (ArgSplit.good_see (z.ag j)).symm

omit [Finite J] in
theorem centers (z : M.SRep s i w) :
    (fun k => (z.ws k).center) = fun k => (s.work k).see := by
  funext k; exact (z.wg k).see.symm

theorem halt (z : M.SRep s i w) {y}
    (e : M.table s.state (s.ro.see i) (fun k => (s.work k).see) = Sum.inl y) :
    M.asSM.step ⟨i.publicWord, Empty.elim⟩ z.cfg = Sum.inl y := by
  dsimp only [SM.step, asSM,cfg,Readers.see]
  rw [z.sees,z.centers,e]

theorem continue_step (z : M.SRep s i w) {a}
    (q : ∀ k : M.K, -(w.l k : ℤ) ≤ ((s.work k).perform (a.moves k)).pos ∧
      ((s.work k).perform (a.moves k)).pos ≤ w.h k)
    (e : M.table s.state (s.ro.see i) (fun k => (s.work k).see) = Sum.inr a) :
    M.asSM.step ⟨i.publicWord, Empty.elim⟩ z.cfg = Sum.inr (z.after a q).cfg := by
  dsimp only [SM.step, asSM,cfg,Readers.see]
  -- rewrite only table call (centers elsewhere needed)
  have f : M.table s.state
      ⟨Mark.see i.publicWord s.ro.px, fun j => (z.aspl j).center⟩
      (fun k => (z.ws k).center) = Sum.inr a := by rw [z.sees,z.centers,e]
  rw [f]
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, SAction.withState, after,
    Store.see, ArgSplit.stepCenter_eq, WorkSplit.stepCenter_eq]
  refine Store.ext' rfl ?_
  rintro (⟨⟨k,m⟩,d⟩ | ⟨j,d⟩)
  · exact WorkSplit.stepOp_eq _ _ _ _ _
  · exact ArgSplit.stepOp_eq _ _ _

theorem emulate {B} (bw : w.bits ≤ B) (g : ∀ j, (i.arg j).length ≤ B)
    {t y} (r : Runs (M.step i) w.ok s t y) (z : M.SRep s i w) :
    ∃ u, M.asSM.Run ⟨i.publicWord, Empty.elim⟩ B z.cfg u y := by
  induction r with
  | @stop s y _ e =>
    refine ⟨_, Runs.stop (z.cfg_ok bw g) ?_⟩
    unfold TM.step at e
    cases h : M.table s.state (s.ro.see i) (fun k => (s.work k).see) with
    | inl v => apply halt; rw [h]; simp_all only [Sum.inl.injEq]
    | inr v => rw [h] at e; contradiction
  | @step s s' t y _ e tail ih =>
    unfold TM.step at e
    cases h : M.table s.state (s.ro.see i) (fun k => (s.work k).see) with
    | inl v => rw [h] at e; contradiction
    | inr a =>
      simp only [h,Sum.inr.injEq] at e
      subst s'
      obtain ⟨u,r⟩ := ih (z.after a tail.startOk)
      exact ⟨u,.step (z.cfg_ok bw g) (z.continue_step tail.startOk h) r⟩
end SRep

/-- Work stacks empty. Argument j on its right stack. -/
def loaded (x : J → List Bool) : M.stkIdx → List Bool :=
  Sum.elim (fun _ => []) (fun p => if p.2 then x p.1 else [])

theorem asSM_exec {i : Inputs X J} {B y}
    (r : M.Within i y B) (g : ∀ j, (i.arg j).length ≤ B) :
    ∃ s, M.asSM.Exec ⟨i.publicWord, Empty.elim⟩ B
      (.init (M.loaded i.arg)) s y := by
  obtain ⟨w,h,t,r⟩ := r
  let z : M.SRep M.initial i w :=
    { ws := fun k => WorkSplit.init (M.blank k)
      aspl := fun j => ArgSplit.init (i.arg j)
      wg := fun k => WorkSplit.init_good _ _ _
      ag := fun j => .left _ }
  have e : z.cfg = (M.asSM.start, .init (M.loaded i.arg)) := by
    apply Prod.ext
    · rfl
    · refine Store.ext' rfl ?_
      rintro (⟨⟨k,a⟩,d⟩ | ⟨j,d⟩)
      · cases d <;> rfl
      · cases d <;> rfl
  obtain ⟨⟨q,u⟩,r⟩ := z.emulate h g r
  rw [e] at r
  exact ⟨u,q,r⟩
end

end TM
namespace SM
variable {X Y J K : Type}

section
variable [DecidableEq K]

def clears : List K → SM X J K Unit
  | [] => pure ()
  | k :: l => (clear k).seq (clears l)

def wiped (l : List K) (s : Store J K) : Store J K :=
  ⟨s.ro, fun k => if k ∈ l then [] else s.st k⟩

theorem clears_exec {s : Store J K} (l : List K)
    {B} {i : Inputs X J} (o : s.ok B) :
    (clears l).Exec i B s (wiped l s) () := by
  induction l generalizing s with
  | nil =>
    have e : wiped [] s = s := by
      refine Store.ext' rfl ?_; simp [wiped]
    rw [e]
    exact exec_pure o
  | cons k l ih =>
    have e : wiped l (s.set k []) = wiped (k::l) s := by
      refine Store.ext' rfl ?_
      intro y
      by_cases h : y = k <;> simp [wiped,h]
    rw [← e]
    exact exec_seq (exec_clear k o) (ih (Store.set_ok o (by simp)))
end

/-- Wipe stacks and rewind public input, yielding the initial empty
stack configuration (no arg tapes). -/
noncomputable def cleanup [Fintype K] : SM X Empty K Unit := by
  classical exact (clears Finset.univ.toList).seq rewind

theorem cleanup_exec [Fintype K] {s : Store Empty K} {B}
    {i : Inputs X Empty} (o : s.ok B) :
    cleanup.Exec i B s (Store.init (fun _ => [])) () := by
  classical
  have r := clears_exec (i := i) Finset.univ.toList o
  have e : (wiped Finset.univ.toList s).atX 0 = (Store.init (fun _ => [])) := by
    refine Store.ext' ?_ ?_
    · dsimp only [Store.atX, Store.init, wiped, Readers.home]
      congr
      exact Subsingleton.elim _ _
    · simp [Store.atX, Store.init, wiped]
  have v := exec_seq r (exec_rewind r.endOk)
  rw [e] at v
  exact v
end SM
namespace TM
variable {X J Y : Type} [Fintype J] [Finite Y] (M : TM X J Y)

/-- Any ordinary space-bounded TM with small arguments can be used as a
subroutine. The result is a binary stack machine seeing just the public
input, expecting the (small) arguments from the caller on designated
stacks. No length counter for x. -/
noncomputable def subroutine : SM X Empty M.stkIdx Y :=
  M.asSM.bind (fun y => SM.cleanup.seq (SM.pure y))
theorem subroutine_exec {i : Inputs X J} {B y}
    (r : M.Within i y B) (g : ∀ j, (i.arg j).length ≤ B) :
    M.subroutine.Exec ⟨i.publicWord, Empty.elim⟩ B (.init (M.loaded i.arg))
      (Store.init (fun _ => [])) y := by
  obtain ⟨s,r⟩ := M.asSM_exec r g
  have e := SM.cleanup_exec (i := Inputs.mk i.publicWord Empty.elim) r.endOk
  exact SM.exec_bind M.asSM (fun y => SM.cleanup.seq (SM.pure y))
    r (SM.exec_seq e (SM.exec_pure e.endOk))
end TM
end Fifths

end OAI
end
end

section
section
namespace OAI

/-!
TM access interface inside indexed register computations. Charge the
arguments too. Tolerance of a scaled bound containing their lengths
lets us go both directions.
-/
namespace Fifths
variable {I X J K H Y : Type}

namespace Bin
def tuple (f : J → ℕ) : List J → ℕ
  | [] => 0
  | j::l => pair (f j) (tuple f l)
theorem tuple_fits (f : J → ℕ) (l : List J) (j : J) (h : j ∈ l) :
    (f j).size ≤ (tuple f l).size := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl e => subst j; rw [tuple,pair_size]; omega
    | inr e =>
      exact le_trans (ih e) (by rw [tuple,pair_size]; omega)
end Bin

namespace SM
open Bin Function
variable [DecidableEq K]

def scatter (k t : K) (p : J → K) : List J → SM X H K Unit
  | [] => pure ()
  | j::l => (sendFirst k (p j) t).seq (scatter k t p l)

def spread (p : J → K) (f : J → ℕ) (s : Store H K) (l : List J) : Store H K :=
  l.foldl (fun u j => u.set (p j) (f j).bits) s

@[simp] theorem spread_nil (p : J → K) (f) (s : Store H K) : spread p f s [] = s := rfl
@[simp] theorem spread_cons (p : J → K) (f) (s : Store H K) (j) (l) :
    spread p f s (j::l) = spread p f (s.set (p j) (f j).bits) l := rfl
theorem spread_ro (p : J → K) (f) (s : Store H K) (l) :
    (spread p f s l).ro = s.ro := by
  induction l generalizing s <;> simp [*]

theorem spread_outside (p : J → K) (f) (s : Store H K) (l) (k)
    (o : ∀ j ∈ l, k ≠ p j) :
    (spread p f s l).st k = s.st k := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    simp at o
    simp [ih _ o.2,o.1]
theorem spread_inside (p : J ↪ K) (f : J → ℕ) (s : Store H K) (l : List J)
    (j) (e : j ∈ l) :
    (spread p f s l).st (p j) = (f j).bits := by
  classical
  induction l generalizing s with
  | nil => simp at e
  | cons a l ih =>
    rw [spread_cons]
    by_cases h : j ∈ l
    · exact ih _ h
    · simp [h] at e
      have o : ∀ x ∈ l, p j ≠ p x := fun x hx eqn => h (by rwa [p.injective eqn])
      rw [spread_outside _ _ _ _ _ o, e]
      simp

theorem exec_scatter {i : Inputs X H} {s : Store H K} {B}
    (k t : K) (b : t ≠ k) (p : J ↪ K)
    (u : ∀ j, p j ≠ k) (v : ∀ j, p j ≠ t) (f : J → ℕ)
    (l : List J) (n : l.Nodup) (o : s.ok B)
    (e : s.st k = (tuple f l).bits)
    (g : s.st t = []) (q : ∀ j ∈ l, s.st (p j) = []) :
    (scatter k t p l).Exec i B s (spread p f (s.set k []) l) () := by
  induction l generalizing s with
  | nil =>
    simp only [tuple,Nat.zero_bits] at e
    rw [spread_nil,← e,Store.set_self]
    exact exec_pure o
  | cons j l ih =>
    rw [List.nodup_cons] at n
    simp at q
    rw [tuple,pair_bits] at e
    let w := (s.set k (tuple f l).bits).set (p j) (f j).bits
    have h : (sendFirst k (p j) t).Exec i B s w () :=
      exec_sendFirst k (p j) t (u j) b (v j).symm o _ _ e q.1 g
    have r := ih n.2 h.endOk (by simp [w,Ne.symm (u j)])
      (by simp [w,Ne.symm (v j),b,g]) (by
        intro a e
        have x : a ≠ j := fun g => n.1 (g ▸ e)
        simp [w,p.injective.ne x,u,q.2 a e])
    have y : w.set k [] = (s.set k []).set (p j) (f j).bits := by
      unfold w
      rw [Store.set_swap _ (u j).symm]; simp
    rw [y] at r
    exact exec_seq h r
end SM

namespace Comp
open Bin Function
variable {x : I → List X} {S a : I → ℕ}

theorem tuple {f : I → J → ℕ} (l : List J)
    (h : ∀ j, Comp x S a (fun i => f i j)) (g : Fits S a) :
    Comp x S a (fun i => Bin.tuple (f i) l) := by
  induction l with
  | nil => exact Comp.constant g 0
  | cons j l ih => exact (h j).pair ih

/-- A standard binary-argument TM can take part in a computation.
Input word remains the one bounded-read-only-head interface. This is
used for calls to any fixed accessor. -/
theorem call [Fintype J] [Fintype Y] (M : TM X J Y) (code : Y → ℕ)
    (p : Fits S a) {f : I → J → ℕ} (h : ∀ j, Comp x S a (fun i => f i j))
    {y : I → Y} (d : ℕ)
    (r : ∀ i, M.Within (binaryIn (x i) (f i)) (y i) (d*(S i+1))) :
    Comp x S a (fun i => code (y i)) := by
  classical
  let L := (Finset.univ : Finset J).toList
  have l (j : J) : j ∈ L := by simp [L]
  let A i := Bin.tuple (f i) L
  have c : Comp x S a A := Comp.tuple L h p
  refine c.trans ?_
  obtain ⟨e,v⟩ := c.target
  let W := Unit ⊕ M.stkIdx
  let k : Unit ⊕ W := .inl ()
  let t : Unit ⊕ W := .inr (.inl ())
  let q : M.stkIdx ↪ Unit ⊕ W := Embedding.inr.trans Embedding.inr
  let g : J ↪ Unit ⊕ W :=
    { toFun := fun j => q (.inr (j,true))
      inj' := by
        intro a b z
        injection q.injective z with e
        exact congrArg Prod.fst e }
  have w₁ (j : J) : g j ≠ k := by simp [g,q,k]
  have w₂ (j : J) : g j ≠ t := by simp [g,q,t]
  let D : SM X Empty (Unit ⊕ W) Unit := SM.scatter k t g L
  let E := M.subroutine.pad q
  refine Comp.checked
    (D.seq (E.bind fun y => SM.prepend k (code y).bits))
    (d+e+SM.charLength code) (fun i => ?_)
  let B := (d+e+SM.charLength code)*(S i+1)
  let s := singleton W (A i)
  have sb : (A i).size ≤ B :=
    le_trans (v i) (Nat.mul_le_mul_right _ (by omega))
  have o : s.ok B := Store.ok_extra.mpr (file_ok.mpr sb)
  let inputs := binaryIn (x i) (f i)
  have j := SM.exec_scatter (i := files (x i)) k t (by simp [k,t]) g w₁ w₂
    (f i) L (Finset.nodup_toList _) o rfl rfl (fun _ _ => rfl)
  let loaded : Store Empty M.stkIdx := .init (M.loaded inputs.arg)
  let z (k : Unit ⊕ W) := ([] : List Bool)
  let nils : Store Empty (Unit ⊕ W) := .init z
  have n : s.set k [] = nils := by
    refine Store.ext' rfl ?_
    rintro (k|m)
    · cases k
      exact Store.set_same _ _ _
    · change (s.set _ _).st _ = s.st (.inr m)
      simp [k]
  have l₁ : loaded.pad q z = SM.spread g (f i) (s.set k []) L := by
    rw [n]; apply Store.pad_eq
    · rw [SM.spread_ro]; rfl
    · rintro (a | ⟨a,b⟩)
      · rw [SM.spread_outside _ _ _ _ _ (by simp [g,q])]
        rfl
      · cases b with
        | false =>
          rw [SM.spread_outside _ _ _ _ _ (by simp [g,q])]
          rfl
        | true =>
          exact (SM.spread_inside g (f i) nils L a (l a)).symm
    · intro v h
      rw [SM.spread_outside]
      · rfl
      · intro j _ p
        exact h ⟨.inr (j,true),p.symm⟩
  have l₂ : (Store.init (fun _ : M.stkIdx => [])).pad q z = nils :=
    Store.pad_eq _ _ rfl (fun _ => rfl) (fun _ _ => rfl)
  rw [← l₁] at j
  have m := M.subroutine_exec (i := inputs) (TM.Within.mono (r i)
      (show d * (S i+1) ≤ B from Nat.mul_le_mul_right _ (by omega)))
    (fun j => by
      change (f i j).bits.length ≤ B
      exact (Nat.size_eq_bits_len _).le.trans ((Bin.tuple_fits (f i) L j (l j)).trans sb))
  have u := M.subroutine.pad_exec q m (d := z) (fun _ => Nat.zero_le B)
  rw [l₂] at u
  -- write output code on main slot k and restore all others
  have p₀ : ((code (y i)).bits ++ nils.st k).length ≤ B := by
    rw [show nils.st k = [] from rfl,List.append_nil,Nat.size_eq_bits_len]
    exact (SM.char_le code _).trans <|
      le_trans (Nat.le_add_left _ (d+e))
        (Nat.le_mul_of_pos_right _ (show 0 < S i+1 by omega))
  have a := SM.exec_prepend (i := files (x i)) k _ u.endOk p₀
  have b₁ : nils.set k ((code (y i)).bits ++ nils.st k) =
      singleton W (code (y i)) := by
    rw [show nils.st k = [] from rfl,List.append_nil,← n,Store.set_set]
    refine Store.ext' rfl ?_
    rintro (t|w)
    · cases t; exact Store.set_same _ _ _
    · change (s.set _ _).st _ = s.st (.inr w)
      simp [k]
  rw [b₁] at a
  exact SM.exec_seq j (SM.exec_bind _ (fun y => SM.prepend k (code y).bits) u a)

end Comp
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths

namespace Entry
open Fifths.Comp
variable {X I A B J : Type} {x : I → List X} {S a : I → ℕ}

/-- Computes a value from a fixed finite type. -/
def Tells [Fintype A] (x : I → List X) (S a : I → ℕ) (v : I → A) : Prop :=
  Comp x S a fun i => Entry.code (v i)

variable [Fintype A] [Fintype B]
  {v : I → A} {w : I → B}

theorem finite_map (f : A → ℕ) (h : Tells x S a v) :
    Comp x S a (fun i => f (v i)) :=
  chooseCase code (code_inj _) (fun _ b => f b) h
    (fun _ => Comp.constant (Comp.source h) _)

theorem tell_both (p : Tells x S a v) (q : Tells x S a w) :
    Tells x S a (fun i => (v i,w i)) :=
  chooseCase code (code_inj _) (fun i b => code (b,w i)) p
    (fun b => finite_map (fun c => code (b,c)) q)

theorem tell_all [Fintype J] [DecidableEq J] {v : I → J → A} (o : Fits S a)
    (p : ∀ j, Tells x S a (fun i => v i j)) : Tells x S a v := by
  classical
  let L := (Finset.univ : Finset J).toList
  let e := fun (f : J → A) => Bin.tuple (fun j => code (f j)) L
  have c (l : List J) (a b : J → A)
      (h : Bin.tuple (fun j => code (a j)) l = Bin.tuple (fun j => code (b j)) l) :
      ∀ j ∈ l, a j = b j := by
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [Bin.tuple,Bin.pair_inj] at h
      simp [(code_inj A) h.1]
      exact ih h.2
  have g : Function.Injective e := by
    intro a b h
    funext j
    exact c L a b h j (by simp [L])
  exact chooseCase e g (fun _ b => code b) (w := v)
    (Comp.tuple (f := fun i j => code (v i j)) L p o)
    (fun _ => Comp.constant o _)
end Entry

namespace Single
open Square Entry Fifths.Comp
variable {I X : Type} (M : Single X)




/-- Access condition with a numeric allowance of cells (bits accounting
of TM.Within). -/
def Gives (A : M.Sym) (x : List X) (T s : ℕ) : Prop :=
  ∀ (h : M.Tag) (p : ℤ), Inside T p →
    A.Within (binaryIn x (M.arg T h p)) (M.sensor x h p) s

/-- Sufficient resources and access for a family of offset trials. -/
structure Kit (A : M.Sym) (x : I → List X) (S a : I → ℕ) (W : I → Site) : Prop where
  ofCap : Comp x S a (fun i => (W i).T)
  ofK : Comp x S a (fun i => (W i).k)
  ofPosition : Comp x S a (fun i => (W i).left.val)
  budget : Fits S (fun i => let C := (M.tour (x i) (W i)).circuit
    C.P.n^(C.width+1))
  access : ∃ d : ℕ, ∀ i, M.Gives A (x i) (W i).T (d*(S i+1))

namespace Kit
variable {M} {A : M.Sym} {x : I → List X} {S a b : I → ℕ} {W : I → Site}
variable (p : M.Kit A x S a W)
include p

theorem changeInput {J : Type} (r : J → I) {b : J → ℕ}
    (h : ReComp x S r b (fun i => a (r i))) :
    M.Kit A (fun i => x (r i)) (fun i => S (r i)) b (fun i => W (r i)) :=
  { ofCap := Comp.trans h (p.ofCap.pull r)
    ofK := Comp.trans h (p.ofK.pull r)
    ofPosition := Comp.trans h (p.ofPosition.pull r)
    budget := p.budget.pull r
    access := by obtain ⟨d,h⟩ := p.access; exact ⟨d,fun i => h (r i)⟩ }

theorem read (h : M.Tag) {u : ∀ i, Square (W i).T}
    (q : Comp x S a (fun i => (u i).val)) :
    Tells x S a (fun i => M.sensor (x i) h (disp (u i))) := by
  obtain ⟨d,l⟩ := p.access
  change Comp _ _ _ _
  apply Comp.call A Entry.code q.source (f := fun i => M.arg (W i).T h (disp (u i)))
    ?_ d (fun i => l i h (disp (u i)) (Square.bounded _))
  intro j
  have r := p.ofCap
  cases j with
  | cap => exact r
  | tag => exact Comp.constant q.source _
  | minus =>
    exact (q.lt r).congr (fun i => by simp [arg,disp])
  | magnitude =>
    exact ((q.sub r).add (r.sub q)).congr (fun i => by
      simp only [arg,disp]; omega)

-- Common sizes. radix itself and its b-th power included in S.
theorem ofBlock : Comp x S a (fun i => (W i).b) := p.ofK.mul p.ofK
theorem double : Comp x S a (fun i => 2*(W i).T) :=
  (Comp.constant p.ofCap.source 2).mul p.ofCap
theorem ofBlocks : Comp x S a (fun i => (W i).N) :=
  (p.double.add p.ofBlock).add (Comp.constant p.ofCap.source 2)
theorem ofW : Comp x S a (fun i => M.w (W i).T) :=
  (((p.double.add (Comp.constant p.ofCap.source (Fintype.card M.Q))).add
    (Comp.constant p.ofCap.source (Fintype.card M.A))).plus1).size
theorem ofC : Comp x S a (fun i => M.c (W i).T) :=
  p.ofW.mul (Comp.constant p.ofCap.source M.fields)

theorem granted : Fits S (fun i => M.radix (W i).T ^ ((W i).b+1)) :=
  (fitBitsD (P := fun i => (M.tour (x i) (W i)).circuit.P) p.budget).congr
    (fun i => Tour.powers (M.tour (x i) (W i)) _)

theorem subGranted (h : ∀ i, b i ≤ (W i).b+1) :
    Fits S (fun i => M.radix (W i).T ^ b i) :=
  p.granted.mono (fun i => Nat.pow_le_pow_right (M.rpos _) (h i))
theorem ofRadix : Comp x S a (fun i => M.radix (W i).T) :=
  (Comp.constant p.ofCap.source 2).pow p.ofC ((p.subGranted
    (fun i => Nat.succ_le_succ (Nat.zero_le (W i).b))).congr (fun i => by simp [Single.radix]))
theorem ofQ : Comp x S a (fun i => M.q (W i).T) :=
  (Comp.constant p.ofCap.source 2).pow p.ofW
    (p.ofRadix.target.mono (fun _ => M.moduli _))

theorem neighbors {r : ∀ i, Square (W i).T} (c : Comp x S a (fun i => (r i).val))
    {u : I → Dir} (q : Tells x S a u) :
    Comp x S a (fun i => (Square.adjacent (r i) (u i)).val) := by
  apply chooseCase code (code_inj Dir) (fun i k => (Square.adjacent (r i) k).val) q
  intro k; cases k
  · exact p.double.min c.minus1
  · exact c
  · exact p.double.min c.plus1
end Kit
end Single
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Single
open Square Entry Fifths.Comp Radix
variable {I X : Type}

namespace Kit
variable {M : Single X} {A : M.Sym} {x : I → List X} {S a b B j : I → ℕ} {W : I → Site}
variable (p : M.Kit A x S a W)

structure Controller (M : Single X) (x : I → List X) (S a : I → ℕ) (W : I → Site)
    (c : ∀ i : I, M.Control (W i).T) : Prop where
  time : Comp x S a (fun i => (c i).tick.val)
  state : Tells x S a (fun i => (c i).state)
  index : Comp x S a (fun i => (c i).now.val)
  extraPos : ∀ j : Fin M.heads, Comp x S a (fun i => ((c i).other j).val)

include p
theorem expConst (n : ℕ) :
    Comp x S a (fun i => M.q (W i).T ^ n) := by
  induction n with
  | zero => exact (Comp.constant p.ofQ.source 1).congr (fun _ => by simp)
  | succ n ih => exact (ih.mul p.ofQ).congr (fun _ => by simp [pow_succ])

theorem parsed (z : Comp x S a b) :
    Controller M x S a W (fun i => M.parseCtrl (W i).T (b i)) := by
  have d (n) : Comp x S a (fun i => get (M.q (W i).T) (b i) n) :=
    digit p.ofQ z (Comp.constant z.source n) (p.expConst n).target
  constructor
  · exact p.ofCap.min (d 0)
  · refine ((d 1).mod (Comp.constant z.source (Fintype.card M.Q))).congr ?_
    intro i
    exact (Entry.code_parse ..).symm
  · exact p.double.min (d 2)
  · intro j
    exact p.double.min (d (j.val+3))

theorem composeCtrl (c : ∀ i : I, M.Control (W i).T)
    (l : Controller M x S a W c) :
    Comp x S a (fun i => M.packCtrl (c i)) := by
  have h (k : ℕ) : Comp x S a (fun i => M.key (c i) k) := by
    by_cases e : k=0
    · exact l.time.congr fun i => by simp [key,e]
    by_cases t : k=1
    · exact (Comp.congr l.state) (fun i => by simp [key,t])
    by_cases r : k=2
    · exact l.index.congr fun i => by simp [key,r]
    by_cases v : k-3 < M.heads
    · exact (l.extraPos ⟨_,v⟩).congr fun i => by simp [key,v,r,t,e]
    · exact (Comp.constant l.time.source 0).congr fun i => by simp [key,v,r,t,e]
  suffices g : ∀ n : ℕ, Comp x S a (fun i => pack (M.q (W i).T) (M.key (c i)) n) from g _
  intro n
  induction n with
  | zero => exact Comp.constant l.time.source 0
  | succ n ih => exact ih.add ((p.expConst n).mul (h n))

theorem start :
    Comp x S a (fun i => (M.tour (x i) (W i)).init) := by
  let q := fun i => M.capture (W i).T 0 (M.atTime (x i) 0)
  have h : ∀ r : I, (atDisp (W r).T 0).val = (W r).T := by
    intro r
    unfold atDisp
    rw [cut_ok] <;> omega
  exact composeCtrl p q
    { time := (Comp.constant p.ofCap.source 0).congr (fun i => by simp [q,capture])
      state := Comp.constant (x := x) p.ofCap.source (code M.beginState)
      index := p.ofCap.congr fun i => (h i).symm
      extraPos := fun _ => p.ofCap.congr fun i => (h i).symm }

theorem basisStep {c : ∀ i, M.Control (W i).T}
    (o : Controller M x S a W c) (w : Comp x S a B)
    (encode : SingleAct M.Q M.A M.heads → ℕ) :
    Comp x S a (fun i => encode (M.localTable (x i) (W i) (c i) (B i))) := by
  have q : Comp x S a (fun i => (W i).slot (c i).now) :=
    (p.ofPosition.add o.index).mod p.ofBlock
  have h := digit p.ofRadix w q (p.subGranted (fun i =>
    Nat.le_succ_of_le ((W i).slot_lt _).le))
  let work (i : I) := parse M.A
    (get (M.radix (W i).T) (B i) ((W i).slot (c i).now))
  let others (i : I) := fun j => M.sensor (x i) (some j) (disp ((c i).other j))
  have f : Tells x S a work :=
    (h.mod (Comp.constant h.source (Fintype.card M.A))).congr (fun i =>
      (Entry.code_parse ..).symm)
  have g : Tells x S a others := tell_all h.source (fun j => p.read _ (o.extraPos j))
  exact finite_map (fun t => encode (M.move t.1 t.2.1 t.2.2))
    (tell_both o.state (tell_both f g))

theorem refreshable (o : Comp x S a B) (q : Comp x S a j) {v : I → M.A}
    (h : Tells x S a v) :
    Comp x S a (fun i => M.refresh (W i) (B i) (j i) (v i)) := by
  let b i := (W i).b
  apply digits p.ofRadix p.ofBlock (p.subGranted (fun i => Nat.le_succ (b i))) (fun i => M.rpos _)
    (fun i k => if k=j i then code (v i) else get (M.radix (W i).T) (B i) k)
  · intro i k _
    split
    · exact M.sym_lt ..
    · exact get_lt (M.rpos _) _ _
  intro e g w
  let f := fun i : Before b => i.1.1
  have u := p.changeInput f g
  have z := digit u.ofRadix (g.trans (o.pull f)) w
    (u.subGranted (fun i => Nat.le_succ_of_le i.2.le))
  exact ((w.eq (g.trans (q.pull f))).iteB (g.trans (Comp.pull h f)) z).congr fun i => by
    simp [f]

theorem stepCode (o : Comp x S a B) (q : Comp x S a j) (h : Comp x S a b) :
    Comp x S a (fun i =>
      let v := M.localStep (x i) (W i) (j i) (b i,B i)
      Bin.pair v.1 v.2) := by
  let u := fun i => M.parseCtrl (W i).T (b i)
  have c := p.parsed h
  have y := (p.ofPosition.add c.index)
  let r := fun i => M.localTable (x i) (W i) (u i) (B i)
  have v : Controller M x S a W (fun i => M.traceCtrl (u i) (r i)) :=
    { time := p.ofCap.min c.time.plus1
      state := p.basisStep c o (fun t => code t.out)
      index := p.neighbors c.index (p.basisStep c o (fun t => code t.write.dir))
      extraPos := fun j => p.neighbors (c.extraPos j)
        (p.basisStep c o (fun t => code (t.others j))) }
  have w := p.refreshable o (y.mod p.ofBlock) (v := fun i => (r i).write.sym)
    (p.basisStep c o (fun t => code t.write.sym))
  have g := (c.time.lt p.ofCap).both ((y.div p.ofBlock).eq q)
  exact (g.iteB ((p.composeCtrl _ v).pair w) (h.pair o)).congr (fun i => by
    by_cases l : (u i).tick.val < (W i).T ∧ (W i).home (u i).now = j i <;>
      simp only [u,Site.home] at l <;> simp only [localStep,u,r,Bool.and_eq_true,decide_eq_true_eq,Site.slot,Site.home,l,true_and,↓reduceIte])

theorem selecting (q : Comp x S a j) :
    Comp x S a (fun i => M.chooseBlock (W i) (j i)) :=
  (p.ofPosition.add (p.parsed q).index).div p.ofBlock

theorem sweeping (o : Comp x S a B) (q : Comp x S a j)
    (b₀ : ∀ i, B i < M.radix (W i).T ^ (W i).b)
    (c₀ : ∀ i, j i < M.radix (W i).T) :
    Comp x S a (fun i =>
      let v := M.sweep (x i) (W i) (j i) (B i) (W i).T
      Bin.pair v.1 v.2) := by
  let z i k := M.sweep (x i) (W i) (j i) (B i) k
  let T := fun i => (W i).T
  apply fold (fun i k => Bin.pair (z i k).1 (z i k).2) p.ofCap (q.pair o)
  · let f := fun i : Through T => i.1.1
    have h i k := M.sweep_bounded (W i) (x i) _ _ k (c₀ i) (b₀ i)
    exact ((p.ofRadix.target.pull f).mono fun i => (h (f i) i.1.2).1.le).pair
      (((p.subGranted (fun i => Nat.le_succ (W i).b)).pull f).mono fun i =>
        (h (f i) i.1.2).2.le)
  intro e h _ v
  let f := fun i : Before T => i.1.1
  have c := p.changeInput f h
  exact c.stepCode v.right (h.trans ((p.selecting q).pull f)) v.left

end Kit
end Fifths.Single

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Single
open Finset Square
variable {X : Type} (M : Single X)

def across (x : List X) (W : Site) (n : ℕ) := M.place x W n != M.place x W (n+1)
def crossings (x : List X) (W : Site) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (M.across x W j).toNat
theorem crossings_mono (x : List X) (W : Site) : Monotone (M.crossings x W) :=
  monotone_nat_of_le_succ (fun t => by simp [crossings, sum_range_succ])

section
variable (x : List X) (W : Site)

theorem tick_value {n : ℕ} (h : n ≤ W.T) :
    (M.parseCtrl W.T (M.view x W n).ctrl).tick.val = n := by
  simp only [view, M.roundtrip]
  exact Square.cut_ok _ _ h
theorem waited (n i : ℕ) (l : n ≤ W.T)
    (p : ¬(n<W.T ∧ M.place x W n = i)) :
    M.localStep x W i ((M.view x W n).ctrl,(M.view x W n).cells i) =
      ((M.view x W n).ctrl,(M.view x W n).cells i) := by
  dsimp only [localStep]
  rw [M.tick_value x W l]
  have e := M.so_select x W n
  unfold chooseBlock at e
  rw [e,ite_eq_right p]

/-- Sweep from time t with the currently selected block. If neither
cap nor crossing reached, advanced just one tick per local iteration.
At a crossing bank its credit. Unselected buffers unchanged throughout.
-/
theorem sweep_time (t : ℕ) (l : t ≤ W.T) (n : ℕ) :
    let i := M.place x W t
    ∃ j, t ≤ j ∧ j ≤ W.T ∧
      M.sweep x W (M.view x W t).ctrl ((M.view x W t).cells i) n =
        ((M.view x W j).ctrl,(M.view x W j).cells i) ∧
      (∀ u, u ≠ i → (M.view x W t).cells u = (M.view x W j).cells u) ∧
      (j = W.T ∨
       M.place x W j = i ∧ j = t+n ∨
       M.place x W j ≠ i ∧ M.crossings x W t < M.crossings x W j) := by
  induction n with
  | zero =>
    exact ⟨t,le_rfl,l,rfl,fun _ _ => rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨j,p,h,s,v,g⟩ := ih
    rw [sweep,s,M.so_select]
    rcases g with a|⟨a,b⟩|⟨a,b⟩
    · have d : ¬ (j<W.T ∧ M.place x W j = M.place x W t) := by omega
      exact ⟨j,p,h,M.waited x W j _ h d,v,.inl a⟩
    · by_cases q : j = W.T
      · exact ⟨j,p,h,M.waited x W j _ h (by omega),v,.inl q⟩
      have e : j < W.T := by omega
      obtain ⟨w,y⟩ := M.realize x W j (M.place x W t) e a
      refine ⟨j+1,by omega,e,w,fun u r => (v u r).trans (y u r),?_⟩
      by_cases z : M.place x W (j+1) = M.place x W t
      · exact .inr (.inl ⟨z,by omega⟩)
      · have r : M.crossings x W j < M.crossings x W (j+1) := by
          have g : M.across x W j = true := by simp [across, a,Ne.symm z]
          simp [crossings,sum_range_succ,g]
        exact .inr (.inr ⟨z,lt_of_le_of_lt (M.crossings_mono x W p) r⟩)
    · exact ⟨j,p,h,M.waited x W j _ h (fun h => a h.2),v,.inr (.inr ⟨a,b⟩)⟩

theorem visited (t : ℕ) (l : t≤W.T) :
    ∃ j, t ≤ j ∧ j ≤ W.T ∧
      (M.tour x W).step (M.view x W t) = M.view x W j ∧
      (j = W.T ∨ M.crossings x W t < M.crossings x W j) := by
  obtain ⟨j,p,h,e,u,q⟩ := M.sweep_time x W t l W.T
  refine ⟨j,p,h,?_,?_⟩
  · dsimp only [Tour.step,tour]
    rw [M.so_select,e]
    have a : Function.update (M.view x W t).cells (M.place x W t) ((M.view x W j).cells (M.place x W t)) =
        (M.view x W j).cells := by
      funext k
      by_cases e : k=M.place x W t
      · subst k; simp
      · rw [Function.update_of_ne e]; exact u k e
    dsimp only
    rw [a]
  · rcases q with q|⟨q,f⟩|⟨q,f⟩
    · exact .inl q
    · left; omega
    · exact .inr f
theorem story_ok (n : ℕ) :
    ∃ t, t ≤ W.T ∧ (M.tour x W).story n = M.view x W t ∧
      (t = W.T ∨ n ≤ M.crossings x W t) := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,rfl,.inr (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨t,h,p,g⟩ := ih
    rw [Tour.story,p]
    obtain ⟨j,v,l,e,k⟩ := M.visited x W t h
    exact ⟨j,l,e, by omega⟩

noncomputable def doneAt (z : ℕ) : Bool :=
  decide ((M.parseCtrl W.T z).tick.val = W.T)
noncomputable def predict (z : ℕ) : M.Outcome :=
  M.finish (M.parseCtrl W.T z).state

theorem reported {n}
    (p : M.doneAt W ((M.tour x W).story n).ctrl = true) :
    M.predict W ((M.tour x W).story n).ctrl = M.outcome x W.T := by
  obtain ⟨j,l,e,q⟩ := M.story_ok x W n
  unfold doneAt at p
  rw [e, M.tick_value x W l] at p
  rw [e, of_decide_eq_true p]
  simp [predict,view,M.roundtrip,outcome,capture]
theorem closes {n} (l : M.crossings x W W.T < n) :
    M.doneAt W ((M.tour x W).story n).ctrl = true := by
  obtain ⟨j,h,e,k⟩ := M.story_ok x W n
  have q := M.crossings_mono x W h
  unfold doneAt; rw [e,M.tick_value x W h,decide_eq_true_eq]
  omega
end

-- At most one crossing per unit move when summing across offsets.
private theorem divides_shift {b u m : ℕ}
    (h : (u+m)/b ≠ (u+(m+1))/b) : b ∣ u+m+1 := by
  by_contra l
  rw [← add_assoc,Nat.succ_div] at h
  simp [l] at h
private theorem unique_cross {b u v m n : ℕ} (_p : 0 < b) (l : u<b) (h : v<b)
    (x : m ≤ n+1) (y : n ≤ m+1)
    (a : (u+m)/b ≠ (u+n)/b) (c : (v+m)/b ≠ (v+n)/b) : u=v := by
  have f : ∀ u v s : ℕ, u < v → v < b →
      ¬ (b ∣ u+s+1 ∧ b ∣ v+s+1) := by
    rintro u v s q h ⟨a,c⟩
    have r : b ∣ v-u := by
      rw [show v-u=(v+s+1)-(u+s+1) by omega]
      exact Nat.dvd_sub c a
    have := Nat.le_of_dvd (show 0<v-u by omega) r
    omega
  suffices g : ∃ s, b ∣ u+s+1 ∧ b ∣ v+s+1 by
    obtain ⟨s,r,t⟩ := g
    rcases lt_trichotomy u v with a|a|a
    · exact (f u v s a h ⟨r,t⟩).elim
    · exact a
    · exact (f v u s a l ⟨t,r⟩).elim
  rcases le_total m n with e|e
  · have g : n=m+1 := by
      by_contra h; have g : m=n := by omega
      exact a (by rw [g])
    rw [g] at a c
    exact ⟨m,divides_shift a,divides_shift c⟩
  · have g : m=n+1 := by
      by_contra h; have g : m=n := by omega
      exact a (by rw [g])
    rw [g] at a c
    exact ⟨n,divides_shift a.symm,divides_shift c.symm⟩

section
variable (x : List X) (T k : ℕ) (kp : 0<k)
private theorem atMostOne (j : ℕ) (e : j < T) :
    (∑ a : Fin (k*k), (M.across x (Site.mk T k kp a) j).toNat) ≤ 1 := by
  let u := M.seenPos x T j
  let v := M.seenPos x T (j+1)
  have y : disp u = (M.atTime x j).tape.pos := M.seenBack x e.le
  have z : disp v = (M.atTime x (j+1)).tape.pos := M.seenBack x e
  have g : ∃ d : Dir, disp v = disp u + d.delta := by
    rw [y,z]; exact ⟨_,rfl⟩
  obtain ⟨d,p⟩ := g
  have r := d.bounds
  unfold disp at p
  let f := fun a : Fin (k*k) => M.across x (Site.mk T k kp a) j
  have m (a : Fin (k*k)) (e : f a = true) :
      (a.val+u.val)/(k*k) ≠ (a.val+v.val)/(k*k) := by
    simpa [f,across,place,Site.home,Site.b,u,v] using e
  change (∑ a, (f a).toNat) ≤ 1
  by_cases l : ∃ a, f a = true
  · obtain ⟨w,h⟩ := l
    rw [sum_eq_single_of_mem w (mem_univ w)]
    · simp [h]
    · intro a _ b
      cases e : f a
      · rfl
      exact (b (Fin.ext (unique_cross (Nat.mul_pos kp kp) a.isLt w.isLt
        (by omega) (by omega) (m a e) (m w h)))).elim
  · push Not at l
    have h (a) := Bool.eq_false_iff.mpr (l a)
    simp [h]

theorem offsets :
    (∑ a : Fin (k*k), M.crossings x (Site.mk T k kp a) T) ≤ T := by
  unfold crossings; rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range T, 1 := sum_le_sum (fun i v =>
      M.atMostOne x T k kp i (mem_range.mp v))
    _ = T := by simp

theorem sufficient (h : T ≤ k^5) :
    ∃ a : Fin (k*k), M.doneAt (Site.mk T k kp a)
      (((M.tour x (Site.mk T k kp a)).story ((k+1)*(k*k))).ctrl) = true := by
  suffices h : ∃ a : Fin (k*k), M.crossings x (Site.mk T k kp a) T <
        (k+1)*(k*k) from
    let ⟨a,q⟩ := h; ⟨a,M.closes x _ q⟩
  by_contra! b
  have f : k*k*((k+1)*(k*k)) ≤ T := by
    have p : (∑ _a : Fin (k*k), (k+1)*(k*k)) ≤ _ :=
      sum_le_sum (fun i _ => b i)
    simpa using p.trans (M.offsets x T k kp)
  have v : 0 < k^4 := pow_pos kp _
  rw [show k*k*((k+1)*(k*k)) = k^5 + k^4 by ring] at f
  omega

end
end Fifths.Single

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Circuit
namespace Ready
open Modulus Bin Fifths.Comp
variable {I U X : Type}

section
variable {C : I → Circuit} {x : I → List X} {S a : I → ℕ}
  {R : ∀ i, (C i).Pool} {f g : ∀ i, (C i).Frame}

theorem endCode (r : Comp x S a (fun i => (C i).packPool (R i))) :
    Comp x S a (fun i => (C i).flow.packMove ((R i),FlowMove.finish)) :=
  r.pair ((Comp.constant r.source 0).pair
    ((Comp.constant r.source 0).pair (Comp.constant r.source 0)))

theorem carryCode (r : Comp x S a (fun i => (C i).packPool (R i)))
    (s : Comp x S a (fun i => (C i).packFrame (f i))) :
    Comp x S a (fun i => (C i).flow.packMove ((R i),FlowMove.cont (f i))) := by
  simp only [Flow.packMove,Flow.tag,Flow.arg1,Flow.arg2,flow]
  exact r.pair ((Comp.constant r.source 1).pair (s.pair (Comp.constant r.source 0)))

theorem callCode (r : Comp x S a (fun i => (C i).packPool (R i)))
    (s : Comp x S a (fun i => (C i).packFrame (f i)))
    (t : Comp x S a (fun i => (C i).packFrame (g i))) :
    Comp x S a (fun i => (C i).flow.packMove ((R i),FlowMove.call (f i) (g i))) := by
  simp only [Flow.packMove,Flow.tag,Flow.arg1,Flow.arg2,flow]
  exact r.pair ((Comp.constant r.source 2).pair (s.pair t))
end

section
variable {C : I → Circuit} {x : I → List X} {S cp : I → ℕ}
set_option maxHeartbeats 1500000 in
theorem byPc (b : Ready C x S cp) (ok : ∀ i, (C i).Good)
    (r : U → I) (a : U → ℕ)
    (R : ∀ i, (C (r i)).Pool) (f : ∀ i, (C (r i)).Frame)
    (CP : ReComp x S r a (fun i => cp (r i)))
    (RC : ReComp x S r a (fun i => (C (r i)).packPool (R i)))
    (FC : ReComp x S r a (fun i => (C (r i)).packFrame (f i)))
    (k : Pc) :
    ReComp x S r a (fun i => (C (r i)).flow.packMove ((C (r i)).atPc (R i) (f i) k)) := by
  let D := fun i => C (r i)
  let Q := fun i => (f i).x
  let M := ReComp x S r a
  let sc := fun i => (f i).s.val
  let z := fun i => (f i).z.val
  let y := fun i => (f i).y.val
  let j := fun i => (f i).i.val
  let t := fun i => (f i).r.val
  have fr : M (fun i => (D i).packX (Q i)) := Comp.left FC
  have w₁ : M sc := Comp.left (Comp.right (Comp.right FC))
  have f₂ := Comp.right (Comp.right (Comp.right FC))
  have w₂ : M z := f₂.left
  have w₃ : M y := f₂.right.left
  have w₄ : M j := f₂.right.right.left
  have w₅ : M t := f₂.right.right.right.left
  have w₆ := f₂.right.right.right.right.left
  have w₇ := f₂.right.right.right.right.right
  have p := Comp.trans CP (b.modulusN.pull r)
  have pn := Comp.trans CP (b.countOf.pull r)
  have q := Comp.trans CP (b.widthOf.pull r)
  have vv := b.fitRegisters.pull r
  have origin : M (fun _ => 0) := Comp.constant p.source 0
  have zero := valZero p
  have e0 (v : ∀ i : U, (D i).Request)
      (l : M (fun i => (D i).packX (v i))) :
      M (fun i => (D i).packFrame ((D i).fEntry (v i))) :=
    formComp vv p q _ l pn origin origin origin origin origin zero zero
  let u0 := fun i => (Q i).node
  have kT := Comp.left fr
  have kN := Comp.left (Comp.right fr)
  have HH := slotMap Slot.H kT
  have AA := slotMap Slot.A kT
  have np := b.nav r u0 CP kN
  have psc := valCast p w₁
  have pr := valCast p w₅
  have B₁ : ∀ i, z i ≤ (D i).width+1 := fun i => Nat.le_of_lt_succ (f i).z.isLt
  have B₂ : ∀ i, y i ≤ 2^(D i).width := fun i => Nat.le_of_lt_succ (f i).y.isLt
  have B₃ : ∀ i, j i ≤ (D i).count := fun i => Nat.le_of_lt_succ (f i).i.isLt
  have A := b.children r u0 _ CP kN w₄ B₃
  cases k with
  | entry =>
    have inc := jump vv p q (Comp.right (Comp.right fr)) np.2.2.2
    have rt := plusComp vv p q RC kT inc
    have e := formComp vv p q .outer fr pn origin origin origin origin origin zero zero
    have v := Comp.iteB np.1 (endCode rt) (carryCode RC e)
    apply v.congr
    intro i
    change (if (D i).base (Q i).node then _ else _) =
      (D i).flow.packMove ((D i).atPc (R i) (f i) _)
    cases h : (D i).base (Q i).node <;>
      (simp only [h,Bool.false_eq_true,↓reduceIte,atPc,Q] at *; rfl)
  | outer =>
    have h := e0 (fun i => (Q i).otherH (sc i)) (HH.pair (Comp.pair np.2.2.1 psc))
    have g := formComp vv p q .coord fr pn w₁ origin origin origin origin zero zero
    have v := Comp.iteB (Comp.lt w₁ p) (callCode RC h g) (endCode RC)
    apply v.congr
    intro i
    dsimp only [atPc]
    split <;> rename_i ex
    · split
      · rfl
      · rename_i ho
        exact (ho (of_decide_eq_true ex)).elim
    · split
      · rename_i ho
        exact (ex (decide_eq_true ho)).elim
      · rfl
  | coord =>
    have h := e0 (fun i => ((Q i).otherH (sc i)).undo)
      (HH.pair (Comp.pair np.2.2.1 (fieldNeg p psc)))
    have g := formComp vv p q .guess fr pn w₁ w₂ origin origin origin zero zero
    have l := formComp vv p q .outer fr pn (Comp.plus1 w₁) origin origin origin origin zero zero
    have v := Comp.iteB (Comp.lt w₂ q.plus1) (carryCode RC g) (callCode RC h l)
    refine v.congr (fun i => ?_)
    dsimp only [atPc]
    split <;> rename_i ex
    · split
      · rfl
      · rename_i ho
        exact (ho (of_decide_eq_true ex)).elim
    · split
      · rename_i ho
        exact (ex (decide_eq_true ho)).elim
      · rfl
  | guess =>
    have fs := chooseSlot RC HH
    have h : M (fun i => ((D i).EG (u0 i) (z i) (y i)
        (R i (Slot.H (Q i).target))).val) := by
      apply lookupOne vv p q (fun i => (D i).G (u0 i) (z i) (y i)) fs
      intro V k e j P Q w
      exact valCast (P.trans (p.pull k))
        (b.proposeOf (fun i => r (k i)) (fun i => u0 (k i)) _ _ _
          (Comp.trans P (Comp.pull CP k)) (P.trans (kN.pull k))
          (P.trans (Comp.pull w₂ k)) (P.trans (Comp.pull w₃ k)) Q
          (fun i => B₁ (k i)) (fun i => B₂ (k i)) w)
    have e := formComp vv p q .factor fr pn w₁ w₂ w₃ origin origin h zero
    have l := formComp vv p q .coord fr pn w₁ (Comp.plus1 w₂) origin origin origin zero zero
    have powb := (Comp.constant p.source 2).pow np.2.1 ((fitBitsD vv).mono
      (fun i => Nat.pow_le_pow_right (by omega) ((ok (r i)).small (u0 i))))
    apply (Comp.iteB (Comp.lt w₃ powb) (carryCode RC e) (carryCode RC l)).congr
    intro i
    dsimp only [atPc]
    split <;> rename_i ex
    · split
      · rfl
      · rename_i ho
        exact (ho (of_decide_eq_true ex)).elim
    · split
      · rename_i ho
        exact (ex (decide_eq_true ho)).elim
      · rfl
  | factor =>
    have v := formComp vv p q .sample fr pn w₁ w₂ w₃ w₄ origin w₆ zero
    have w := fieldNeg p (fieldPow p psc (p.minus1.sub
      (Comp.trans CP (b.uniformDegree.pull r))))
    have h := fieldMul p (fieldMul p (Comp.right (Comp.right fr)) w) w₆
    have f := formComp vv p q .guess fr pn w₁ w₂ (Comp.plus1 w₃) origin origin zero zero
    apply (Comp.iteB (Comp.lt w₄ pn) (carryCode RC v)
      (carryCode (plusComp vv p q RC kT (jumpOne vv p q h w₂)) f)).congr
    intro i
    dsimp only [atPc]
    split <;> rename_i ex
    · split
      · rfl
      · rename_i ho
        exact (ho (of_decide_eq_true ex)).elim
    · split
      · rename_i ho
        exact (ex (decide_eq_true ho)).elim
      · rfl
  | sample =>
    have g := e0 (fun i => (Q i).otherA (j i) (t i)) (AA.pair (Comp.pair A pr))
    have h := formComp vv p q .checkA fr pn w₁ w₂ w₃ w₄ w₅ w₆ w₇
    have l := formComp vv p q .factor fr pn w₁ w₂ w₃ (Comp.plus1 w₄) origin
      (fieldMul p w₆ w₇) zero
    apply (Comp.iteB (Comp.lt w₅ p) (callCode RC g h) (carryCode RC l)).congr
    intro i
    dsimp only [atPc]
    split <;> rename_i ex
    · split
      · rfl
      · rename_i ho
        exact (ho (of_decide_eq_true ex)).elim
    · split
      · rename_i ho
        exact (ex (decide_eq_true ho)).elim
      · rfl
  | checkA =>
    have fs := chooseSlot RC HH
    have fa := chooseSlot RC AA
    have h : M (fun i => ((D i).ET (u0 i) (z i) (y i) (j i)
        (R i (Slot.H (Q i).target)) (R i (Slot.A (Q i).target))).val) := by
      apply lookupTwo vv p q (fun i => (D i).test (u0 i) (z i) (y i) (j i)) fs fa
      intro V k e u v P Q t l c
      exact valCast (P.trans (p.pull k))
        (b.allowOf (fun i => r (k i)) (fun i => u0 (k i)) _ _ _ _ _
          (Comp.trans P (Comp.pull CP k)) (P.trans (kN.pull k))
          (P.trans (Comp.pull w₂ k)) (P.trans (Comp.pull w₃ k)) (P.trans (Comp.pull w₄ k))
          Q t (fun i => B₁ (k i)) (fun i => B₂ (k i)) (fun i => B₃ (k i)) l c)
    have w := fieldNeg p (fieldPow p pr (p.minus1.sub q))
    have l := formComp vv p q .sample fr pn w₁ w₂ w₃ w₄ (Comp.plus1 w₅) w₆
      (fieldAdd p w₇ (fieldMul p w h))
    have g := e0 (fun i => ((Q i).otherA (j i) (t i)).undo)
      (AA.pair (Comp.pair A (fieldNeg p pr)))
    exact callCode RC g l
end
end Ready
end Circuit
end Fifths

end OAI
end
end

section
section
namespace OAI

/-!
Verification of the activation flow at a given circuit, using induction
on the meter. The induction contract is from *every* initial pool.
-/
namespace Fifths
namespace Circuit
open Bin Finset Modulus
variable {C : Circuit}

theorem Ylimit (g : C.Good) (x : C.Node) : C.YCount x ≤ 2^C.width :=
  Nat.pow_le_pow_right (by omega) (g.small x)

theorem fee_form (C : Circuit) (x : C.Request) (pc : Pc) (s z y i r j : ℕ)
    (u w : C.F) (h : y ≤ 2^j) :
    C.flow.fee (C.form x pc s z y i r u w) ≤ C.price j := by
  apply C.price_bounds _ j
  change (min _ y).size ≤ j+1
  exact le_trans (Nat.size_le_size (le_trans (min_le_right _ _) h)) (le_of_eq Nat.size_pow)

theorem width_below (C : Circuit) : C.width+1 < C.P.n :=
  lt_of_le_of_lt (by unfold outerDegree; nlinarith) (Modulus.chosen_large C.outerDegree)

def solved (B : C.Node → ℕ) (v : C.Node) : Prop :=
  ∀ (x : C.Request), x.node = v → ∀ R : C.Pool,
    C.flow.Executes (B v) R (C.fEntry x) (x.result R)

structure HasKids (B : C.Node → ℕ) (v : C.Node) : Prop where
  notBase : C.base v = false
  funds : C.Meter B
  h : solved B (C.head v)
  arrays : ∀ i < C.count, solved B (C.child v i)

section
variable {B : C.Node → ℕ} (g : C.Good)
    {x : C.Request} (kids : HasKids B x.node)

def sampleTerm (x : C.Request) (R : C.Pool) (z y i r : ℕ) : C.F :=
  C.P.weight C.width (r:C.F) *
    (C.ET x.node z y i (R (Slot.H x.target))
      (C.P.shift (R (Slot.A x.target)) (C.value (C.child x.node i)) r))

def predVal (x : C.Request) (H : C.Vec) (z y i : ℕ) : C.F :=
  C.ET x.node z y i H (C.value (C.child x.node i))

-- Evaluation of a gate on its distinguished (possibly shifted)
-- register, evaluating each factor already at semantic child vectors.
def summand (x : C.Request) (H : C.Vec) (z y : ℕ) : C.F :=
  C.EG x.node z y H * (∏ i ∈ range C.count, predVal x H z y i)
def formula (x : C.Request) (H : C.Vec) (z : ℕ) : C.F :=
  ∑ y ∈ range (C.YCount x.node), summand x H z y
def cropped (x : C.Request) (H : C.Vec) (s n : ℕ) : C.Vec :=
  fun z => if z<n then C.amount x s (formula x H z) else 0
def advanceR (x : C.Request) (R : C.Pool) (s : ℕ) : C.Vec :=
  cropped x (C.P.shift (R (Slot.H x.target))
    (C.value (C.head x.node)) s) s (C.width+1)

include g kids
/-- Forward and reverse call on an array. Caller labors over arbitrary
pool R; hash coefficient is between those calls. -/
theorem sample_one (R : C.Pool) {s z y i r : ℕ}
    (a : s < C.P.n) (b : z ≤ C.width) (c : y < C.YCount x.node)
    (d : i < C.count) (e : r < C.P.n)
    (u w : C.F) :
    C.flow.Continues (B x.node) R (C.fSample x s z y i r u w) R
      (C.fSample x s z y i (r+1) u (w + sampleTerm x R z y i r)) := by
  have b' : z ≤ C.width+1 := by omega
  have c' := c.le.trans (Ylimit g _)
  let A := x.otherA i r
  let t := C.fCheck x s z y i r u w
  have step : C.flow.act R (C.fSample x s z y i r u w) =
      (R,.call (C.fEntry A) t) := by
    simp only [flow,fSample,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b',
      clip_ok _ _ c',clip_ok _ _ d.le,clip_ok _ _ e.le,ite_eq_left e,A,t]
  have qa (p : C.Frame) (l : C.flow.fee p ≤ C.price (C.guessing x.node)) :
      C.flow.fee p + B (C.child x.node i) ≤ B x.node := by
    have := kids.funds.expensive x.node kids.notBase i d
    omega
  refine Flow.Continues.call step (kids.arrays i d A rfl R)
    (qa _ (fee_form _ _ _ _ _ _ _ _ _ _ _ c.le)) ?_
  let w' := w + sampleTerm x R z y i r
  have ar : (A.result R) (Slot.A x.target) =
      C.P.shift (R (Slot.A x.target)) (C.value (C.child x.node i)) (r:C.F) :=
    C.P.plus_shift R _ _ _
  have hr : (A.result R) (Slot.H x.target) = R (Slot.H x.target) :=
    C.P.plus_other R _ (Slot.sep _)
  have step' : C.flow.act (A.result R) t =
      (A.result R,.call (C.fEntry A.undo) (C.fSample x s z y i (r+1) u w')) := by
    simp only [t,flow,fCheck,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b',
      clip_ok _ _ c',clip_ok _ _ d.le,clip_ok _ _ e.le,hr,ar,A,w',sampleTerm]
  refine Flow.Continues.call step' (kids.arrays i d A.undo rfl (A.result R))
    (qa _ (fee_form _ _ _ _ _ _ _ _ _ _ _ c.le)) ?_
  rw [show A.undo.result (A.result R) = R from C.P.plus_cancel ..]
  exact .stop

/-- The sum of the interpolated two-word test over sample points. -/
theorem sample_seq (R : C.Pool) {s z y i : ℕ} (n : ℕ)
    (a : s < C.P.n) (b : z ≤ C.width) (c : y < C.YCount x.node)
    (d : i < C.count) (e : n ≤ C.P.n)
    (u : C.F) :
    C.flow.Continues (B x.node) R (C.fSample x s z y i 0 u 0) R
      (C.fSample x s z y i n u (∑ r ∈ range n, sampleTerm x R z y i r)) := by
  induction n with
  | zero => rw [sum_range_zero]; exact .stop
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (by omega)).trans (sample_one g kids R a b c d (by omega) u _)

theorem factor_one (R : C.Pool) {s z y i : ℕ}
    (a : s < C.P.n) (b : z ≤ C.width) (c : y < C.YCount x.node)
    (d : i < C.count) (u : C.F) :
    C.flow.Continues (B x.node) R (C.fFactor x s z y i u) R
      (C.fFactor x s z y (i+1) (u * predVal x (R (Slot.H x.target)) z y i)) := by
  have b' : z ≤ C.width+1 := by omega
  have c' := c.le.trans (Ylimit g _)
  have step : C.flow.act R (C.fFactor x s z y i u) =
      (R,.cont (C.fSample x s z y i 0 u 0)) := by
    simp only [flow,fFactor,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b',
      clip_ok _ _ c',clip_ok _ _ d.le,ite_eq_left d]
  refine Flow.Continues.next step ?_
  have m := sample_seq g kids R C.P.n a b c d le_rfl u
  let H := R (Slot.H x.target)
  let v := predVal x H z y i
  have w : (∑ r ∈ range C.P.n, sampleTerm x R z y i r) = v :=
    ((C.P.extTwo_shiftS C.width (C.test x.node z y i) H
      (R (Slot.A x.target)) (C.value (C.child x.node i))).evaluate (width_below _))
  rw [w] at m
  refine m.trans (Flow.Continues.next ?_ .stop)
  simp only [flow,fSample,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b',
    clip_ok _ _ c',clip_ok _ _ d.le,clip_ok _ _ le_rfl,lt_self_iff_false,ite_false, if_false,v,H]

theorem factor_seq (R : C.Pool) {s z y : ℕ}
    (a : s < C.P.n) (b : z ≤ C.width) (c : y < C.YCount x.node)
    (n : ℕ) (d : n ≤ C.count) (u : C.F) :
    C.flow.Continues (B x.node) R (C.fFactor x s z y 0 u) R
      (C.fFactor x s z y n (u * (∏ i ∈ range n, predVal x (R (Slot.H x.target)) z y i))) := by
  induction n with
  | zero =>
    simp only [range_zero,prod_empty,mul_one]
    exact .stop
  | succ n ih =>
    rw [prod_range_succ,← mul_assoc]
    exact (ih (by omega)).trans (factor_one g kids R a b c (by omega) _)


theorem guess_one (R : C.Pool) {s z y : ℕ}
    (a : s < C.P.n) (b : z < C.width+1) (c : y < C.YCount x.node) :
    C.flow.Continues (B x.node) R (C.fGuess x s z y)
      (C.P.plus R x.target (C.P.spike
        (C.amount x s (summand x (R (Slot.H x.target)) z y)) z)) (C.fGuess x s z (y+1)) := by
  have c' := c.le.trans (Ylimit g _)
  let u := C.EG x.node z y (R (Slot.H x.target))
  have step : C.flow.act R (C.fGuess x s z y) =
      (R,.cont (C.fFactor x s z y 0 u)) := by
    simp only [flow,fGuess,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b.le,
      clip_ok _ _ c',ite_eq_left c,u]
  refine Flow.Continues.next step ((factor_seq g kids R a (by omega) c C.count le_rfl u).trans
    (Flow.Continues.next ?_ .stop))
  simp only [flow,fFactor,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b.le,clip_ok _ _ c',
    clip_ok _ _ le_rfl,lt_self_iff_false,ite_false, if_false,summand,u]

theorem guess_seq (R : C.Pool) {s z : ℕ} (n : ℕ)
    (a : s < C.P.n) (b : z < C.width+1) (c : n ≤ C.YCount x.node) :
    C.flow.Continues (B x.node) R (C.fGuess x s z 0)
      (C.P.plus R x.target (C.P.spike
        (C.amount x s (∑ y ∈ range n, summand x (R (Slot.H x.target)) z y)) z))
      (C.fGuess x s z n) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty,amount,mul_zero]
    have h : C.P.spike 0 z = fun _ => 0 := by ext; simp [spike]
    rw [h,plus_zero]
    exact .stop
  | succ n ih =>
    let E := C.amount x s (∑ y ∈ range n, summand x (R (Slot.H x.target)) z y)
    let R' := C.P.plus R x.target (C.P.spike E z)
    have d : n < C.YCount x.node := by omega
    have f := guess_one g kids R' a b d
    rw [show R' (Slot.H x.target) = R (Slot.H x.target) from
      C.P.plus_other R _ (Slot.h_ne _)] at f
    let j := summand x (R (Slot.H x.target)) z n
    rw [sum_range_succ]
    have t :
        C.P.plus R' x.target (C.P.spike (C.amount x s j) z) =
        C.P.plus R x.target (C.P.spike
          (C.amount x s ((∑ y ∈ range n, summand x (R (Slot.H x.target)) z y)+j)) z) := by
      dsimp only [R']
      rw [plus_twice]
      apply congrArg (C.P.plus R x.target)
      funext i
      by_cases b : i=z <;> simp [b,spike,amount,E,mul_add]
    rw [← t]
    exact (ih d.le).trans f

theorem coord_one (R : C.Pool) {s z : ℕ}
    (a : s < C.P.n) (b : z < C.width+1) :
    C.flow.Continues (B x.node) R (C.fCoord x s z)
      (C.P.plus R x.target (C.P.spike
        (C.amount x s (formula x (R (Slot.H x.target)) z)) z))
      (C.fCoord x s (z+1)) := by
  have c' := Ylimit g x.node
  have step : C.flow.act R (C.fCoord x s z) =
      (R,.cont (C.fGuess x s z 0)) := by
    simp only [flow,fCoord,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b.le,ite_eq_left b]
  refine Flow.Continues.next step ((guess_seq g kids R (C.YCount x.node) a b le_rfl).trans
    (Flow.Continues.next ?_ .stop))
  simp only [flow,fGuess,form,atPc,clip_ok _ _ a.le,clip_ok _ _ b.le,clip_ok _ _ c',
    lt_self_iff_false,ite_false, if_false,formula]

theorem coord_seq (R : C.Pool) {s : ℕ} (a : s < C.P.n) (n : ℕ) (b : n ≤ C.width+1) :
    C.flow.Continues (B x.node) R (C.fCoord x s 0)
      (C.P.plus R x.target (cropped x (R (Slot.H x.target)) s n)) (C.fCoord x s n) := by
  induction n with
  | zero =>
    have h : cropped x (R (Slot.H x.target)) s 0 = fun _ => 0 := by ext; simp [cropped]
    rw [h,plus_zero]
    exact .stop
  | succ n ih =>
    let u := cropped x (R (Slot.H x.target)) s n
    let R' := C.P.plus R x.target u
    have e : n < C.width+1 := by omega
    have f := coord_one g kids R' a e
    let H := R (Slot.H x.target)
    have t :
        C.P.plus R' x.target (C.P.spike
          (C.amount x s (formula x (R' (Slot.H x.target)) n)) n) =
        C.P.plus R x.target (cropped x H s (n+1)) := by
      unfold R'; rw [plus_other _ R u (Slot.h_ne _),plus_twice]
      apply congrArg (C.P.plus R x.target)
      ext i
      by_cases y : i=n
      · subst i; simp [spike,u,cropped,H]
      · by_cases v : i<n
        · simp [u,cropped,v,spike,y,H,show i<n+1 by omega]
        · simp [u,cropped,v,spike,y,show ¬ i<n+1 by omega]
    rw [t] at f
    exact (ih e.le).trans f

theorem outer_one (R : C.Pool) {s : ℕ} (a : s < C.P.n) :
    C.flow.Continues (B x.node) R (C.fOuter x s)
      (C.P.plus R x.target (advanceR x R s)) (C.fOuter x (s+1)) := by
  let h := x.otherH s
  have step : C.flow.act R (C.fOuter x s) =
      (R, .call (C.fEntry h) (C.fCoord x s 0)) := by
    simp only [flow,fOuter,form,atPc,clip_ok _ _ a.le,ite_eq_left a,h]
  have q (p : C.Frame) (l : C.flow.fee p ≤ C.price 0) :
      C.flow.fee p + B (C.head x.node) ≤ B x.node := by
    have := kids.funds.cheap x.node kids.notBase
    omega
  refine Flow.Continues.call step (kids.h h rfl R)
    (q _ (fee_form _ _ _ _ _ _ _ _ _ _ _ (show 0 ≤ 2^0 from Nat.zero_le _))) ?_
  let R' := h.result R
  let u := cropped x (R' (Slot.H x.target)) s (C.width+1)
  let R'' := C.P.plus R' x.target u
  have e := coord_seq g kids R' a (C.width+1) le_rfl
  have j : C.flow.act R'' (C.fCoord x s (C.width+1)) =
      (R'', .call (C.fEntry h.undo) (C.fOuter x (s+1))) := by
    simp only [flow,fCoord,form,atPc,clip_ok _ _ a.le,clip_ok _ _ le_rfl,lt_self_iff_false,
      ite_false, if_false,h]
  apply e.trans
  refine Flow.Continues.call j (kids.h h.undo rfl R'')
    (q _ (fee_form _ _ _ _ _ _ _ _ _ _ _ (show 0 ≤ 2^0 from Nat.zero_le _))) ?_
  have b : u = advanceR x R s := congrArg
    (fun H => cropped x H s (C.width+1)) (C.P.plus_shift R (Slot.H x.target) _ _)
  rw [show h.undo.result R'' = C.P.plus R x.target (advanceR x R s) from ?_]
  · exact .stop
  show C.P.plus (C.P.plus R' x.target u) _ _ = _
  rw [plus_comm,b]
  exact congrArg (fun t => C.P.plus t x.target _) (show h.undo.result R' = R from C.P.plus_cancel ..)

theorem outer_seq (R : C.Pool) (n : ℕ) (a : n ≤ C.P.n) :
    C.flow.Continues (B x.node) R (C.fOuter x 0)
      (C.P.plus R x.target (fun z => ∑ s ∈ range n, advanceR x R s z))
      (C.fOuter x n) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty,plus_zero]
    exact .stop
  | succ n ih =>
    let u := fun z => ∑ s ∈ range n, advanceR x R s z
    let R' := C.P.plus R x.target u
    have b : n < C.P.n := by omega
    have f := outer_one g kids R' b
    rw [show advanceR x R' n = advanceR x R n from ?_] at f
    · refine (ih b.le).trans ?_
      simpa only [sum_range_succ,R',plus_twice,u] using f
    · unfold advanceR R'
      rw [plus_other _ _ u (Slot.h_ne _)]

theorem extracted (R : C.Pool) :
    (fun z => ∑ s ∈ range C.P.n, advanceR x R s z) =
    C.P.multiple x.scale (C.value x.node) := by
  funext z
  by_cases l : z < C.width+1
  · let V := C.value (C.head x.node)
    let H := R (Slot.H x.target)
    have p (y : ℕ) : C.P.Line C.outerDegree
        (fun r => summand x (C.P.shift H V r) z y) (summand x V z y) := by
      have q := C.P.extWord_shift C.width (C.G x.node z y) H V
      have r (i : ℕ) :
          C.P.Line C.width (fun r => predVal x (C.P.shift H V r) z y i)
            (predVal x V z y i) :=
        C.P.extTwo_shiftF C.width (C.test x.node z y i) H V _
      unfold outerDegree
      rw [show (C.count+1)*C.width = C.width + C.count * C.width by ring]
      exact q.mul (Line.prods C.count r)
    have u : C.P.Line C.outerDegree
        (fun s => formula x (C.P.shift H V s) z) (formula x V z) :=
      Line.sums _ p
    have h : formula x V z = C.value x.node z := by
      unfold formula V
      have r := g.identityRule x.node kids.notBase z (by omega)
      simpa [V,summand,predVal,EG,ET,value,extWord_aug,extTwo_aug,g.bounded] using r
    unfold advanceR cropped
    simp only [l,↓reduceIte,amount,multiple,mul_assoc,← mul_sum]
    exact congrArg (fun v => x.scale * v)
      ((u.evaluate (chosen_large _)).trans h)
  · unfold advanceR cropped value
    simp [l,multiple,aug,augBit,show ¬z < C.width by omega,show z ≠ C.width by omega]

theorem recurse_node (R : C.Pool) :
    C.flow.Executes (B x.node) R (C.fEntry x) (x.result R) := by
  refine Flow.Executes.next (m := C.flow) (f := C.fEntry x) (h := R) (j := C.fOuter x 0) ?_ ?_
  · simp only [flow,fEntry,form,atPc,kids.notBase,Bool.false_eq_true,ite_false, if_false]
  · have p := outer_seq g kids R C.P.n le_rfl
    rw [extracted g kids R] at p
    refine p.then_exec (.done ?_)
    simp only [flow,fOuter,form,atPc,clip_ok _ _ le_rfl,lt_self_iff_false,
      ite_false, if_false, Request.result]

end

theorem answers (C : Circuit) (B : C.Node → ℕ) (g : C.Good) (m : C.Meter B)
    (v : C.Node) : solved B v := by
  suffices h : ∀ n, ∀ y : C.Node, B y < n → solved B y from h (B v+1) v (by omega)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro v l x e R
    subst v
    cases q : C.base x.node with
    | true =>
      apply Flow.Executes.done
      simp only [flow,fEntry,form,atPc,q,↓reduceIte,value,Request.result,g.leaf _ q]
    | false =>
      refine recurse_node g ⟨q,m,?_,?_⟩ R
      · apply ih
        have := m.cheap x.node q
        unfold price at this
        omega
      · intro i e
        apply ih
        have := m.expensive _ q _ e
        unfold price at this
        omega

end Circuit
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Circuit
open Bin Fifths.Comp Modulus
variable {I X : Type} {C : I → Circuit} {x : I → List X} {S cp : I → ℕ}

set_option maxHeartbeats 300000
attribute [local irreducible] Bin.pair Modulus.chosen
private theorem pic : Function.Injective Pc.code := by
  intro a b h
  cases a <;> cases b <;> simp_all only [Pc.code] <;> contradiction

theorem Ready.flow_uniform (c : Ready C x S cp) (g : ∀ i, (C i).Good) :
    Flow.uniform (fun i => (C i).flow) x S cp := by
  let v := Flow.Points (fun i => (C i).flow)
  let r := fun i : v => i.1
  let D := fun i : v => C (r i)
  let R : ∀ i : v, (D i).Pool := fun i => i.2.1
  let f : ∀ i : v, (D i).Frame := fun i => i.2.2
  let a := fun i : v => (D i).flow.input (cp (r i)) (R i) (f i)
  have s : Fits (fun i : v => S (r i)) a :=
    (c.widthOf.source.pull r).pair ((c.poolSpace R).pair (c.frameSpace f))
  have h := Comp.refl (x := fun i => x (r i)) s
  have p₁ : Comp.ReComp x S r a (fun i => cp (r i)) := h.left
  have p₂ : Comp.ReComp x S r a (fun i => (D i).packPool (R i)) := h.right.left
  have p₃ : Comp.ReComp x S r a (fun i => (D i).packFrame (f i)) := h.right.right
  have z : ReComp x S r a (fun i => (f i).pc.code) := Comp.left (Comp.right p₃)
  exact chooseCase Pc.code pic
    (fun i k => (D i).flow.packMove ((D i).atPc (R i) (f i) k))
    z (fun k => c.byPc g _ _ _ _ p₁ p₂ p₃ k)

/-- Compute the designated word using only the requested budget.
All sizes in `Ready`, `Scaled` and `Comp` are uniform. -/
theorem evaluate (c : Ready C x S cp) (g : ∀ i, (C i).Good)
    (B : ∀ i, (C i).Node → ℕ) (funding : ∀ i, (C i).Meter (B i))
    (v : ∀ i, (C i).Node)
    (w : Comp x S cp (fun i => (v i).val))
    (h : Scaled S (fun i => B i (v i))) :
    Comp x S cp (fun i => (C i).semantic (v i)) := by
  let q : ∀ i, (C i).Request := fun i => ⟨v i,1,0⟩
  let R : ∀ i, (C i).Pool := fun _ _ _ => 0
  let f := fun i => (C i).fEntry (q i)
  let t := fun i => (q i).result (R i)
  have e := Flow.uniform_result (c.flow_uniform g) R t f _ h
    (fun i => (C i).answers (B i) (g i) (funding i) (v i) (q i) rfl (R i))
  let P := fun i => (C i).P
  have cp₁ := c.modulusN
  have d := c.fitRegisters
  have b : Comp x S cp (fun i => (C i).packPool (R i)) := by
    apply combinePool
    intro s
    apply vector d cp₁ c.widthOf _
    intro U r a j v _ _
    exact valZero (Comp.trans v (cp₁.pull r))
  have o := Comp.constant (x := x) w.source 0
  have m : Comp x S cp (fun i => (C i).packX (q i)) :=
    o.pair (w.pair (valOne cp₁))
  have f₁ : Comp x S cp (fun i => (C i).packFrame (f i)) :=
    formComp d cp₁ c.widthOf _ m c.countOf o o o o o (valZero cp₁) (valZero cp₁)
  have s₁ : Comp x S cp (fun i => (C i).flow.input (cp i) (R i) (f i)) :=
    (Comp.refl w.source).pair (b.pair f₁)
  have m₀ : Comp x S cp (fun i => (C i).packPool (t i)) :=
    s₁.trans e
  have L (i : I) (k : ℕ) : t i 0 k =
      (C i).P.aug (C i).width ((C i).semantic (v i)) k := by
    simp [q,R,t,Request.result,plus,multiple,value]
  have H : Comp x S cp (fun i => Radix.pack 2 (fun k => (t i 0 k).val) (C i).width) := by
    refine digits (Comp.constant w.source 2) c.widthOf (fitBitsD d)
      (fun i => by omega) (fun i k => (t i 0 k).val)
      (fun i k _ => ?_) ?_
    · rw [L, aug_val]; exact aug_bounded ..
    · intro e g v
      let a := fun i : Before (fun i => (C i).width) => i.1.1
      exact coord (d.pull a) (g.trans (cp₁.pull a))
        (g.trans ((which m₀ 0).pull a)) v (fun i => i.2.le)
  exact H.congr fun i => by simp [L, Modulus.fromAug,(g i).bounded]

end Circuit
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Tour
open Modulus Finset Radix
variable (D : Tour)

attribute [local irreducible] Modulus.chosen Bin.pair

def Required (v : D.Vertex) (z : ℕ) : Prop :=
  let h := D.valueOf (D.header v)
  (∑ y ∈ range (2^D.guesses v),
    (D.offer v z y h : D.circuit.F) *
      ∏ i ∈ range D.N, (D.validAt v z y i h (D.valueOf (D.childrenOf v i)) :
        D.circuit.F)) = (Modulus.augBit D.width (D.valueOf v) z : D.circuit.F)

section
variable (g : D.FiniteWords)
include g

theorem value_bounded (v : D.Vertex) : D.valueOf v < 2^D.width := by
  rw [width,D.powers]
  unfold valueOf
  split
  · apply lt_of_lt_of_le ((D.finite_story g _).2 _)
    exact Nat.pow_le_pow_right D.m_pos (by omega)
  · apply lt_of_lt_of_le (D.log_lt g _ _)
    exact Nat.pow_le_pow_right D.m_pos <| Nat.add_le_add_right
      (Nat.mul_le_mul_right D.k (D.round_le v)) 1

theorem req_array {e i : ℕ} (h : e+1 < D.E) (p : i < D.N) (z : ℕ) :
    D.Required (D.mkV (e+1) i) z := by
  let v := D.mkV (e+1) i
  have f : D.col v = i := D.ac h p
  have k : D.epoch v = e+1 := D.ae h p
  have l : e<D.E := by omega
  let t := e*D.b
  have a : D.valueOf (D.header v) = D.log t D.b := by
    unfold header
    simp only [f,k,p.le,↓reduceIte,Nat.add_sub_cancel]
    exact D.at_history l le_rfl
  have b (j : ℕ) : D.valueOf (D.childrenOf v j) = (D.story t).cells i := by
    unfold childrenOf
    simp only [f,p,↓reduceIte,k,Nat.add_sub_cancel]
    exact D.at_array l p
  have c : D.valueOf v = (D.story (t+D.b)).cells i := by
    rw [show D.valueOf v = _ from D.at_array h p]
    simp [t,add_mul]
  have w := D.replay_true g D.b (D.log_agrees g t D.b) i
  have j : (D.replay i (D.log t D.b) ((D.story t).cells i) D.b).1 =
      (D.story (t+D.b)).cells i := congrArg Prod.fst w
  change D.Required v z
  unfold Required
  simp only [guesses,offer,validAt,f,p,p.le,a,b,c,j,↓reduceIte,pow_zero, Nat.cast_one,
    range_one, sum_singleton]
  simp [D.blocks, apply_ite (fun k : ℕ => (k : D.circuit.F))]

omit g in
theorem log_zero (t : ℕ) : D.log t 0 = (D.story t).ctrl := by
  simp [log,pack]

theorem req_copy {e : ℕ} (h : e+1 < D.E) (z : ℕ) :
    D.Required (D.hV (e+1) 0) z := by
  let v := D.hV (e+1) 0
  have f : D.col v = D.N := D.hc h (Nat.zero_le _)
  have k : D.epoch v = e+1 := D.he h (Nat.zero_le _)
  have l : e<D.E := by omega
  let t := e*D.b
  have a : D.valueOf (D.header v) = D.log t D.b := by
    unfold header; simp only [f,k,le_refl,↓reduceIte,Nat.add_sub_cancel]
    exact D.at_history l le_rfl
  have b : get D.m (D.valueOf (D.header v)) D.b = D.valueOf v := by
    rw [a,D.log_agrees g t D.b D.b le_rfl,show D.valueOf v = _ from
      D.at_history h (Nat.zero_le _)]
    simp [log_zero D,t,add_mul]
  change D.Required v z
  simp [Required,offer,validAt,b,guesses,f]

theorem req_round {e j : ℕ} (l : e < D.E) (h : j+1 ≤ D.k) (z : ℕ) :
    D.Required (D.hV e (j+1)) z := by
  let v := D.hV e (j+1)
  have c : D.col v = D.N + (j+1) := D.hc l h
  have r : D.round v = j+1 := D.hr l h
  have a : D.N < D.col v := by omega
  let t := e*D.b
  have ep : D.epoch v = e := D.he l h
  let n := j*D.k
  let H := D.valueOf (D.header v)
  have Hv : H = D.log t n := by
    unfold H header
    simp only [not_le.mpr a,↓reduceIte,ep,r,Nat.add_sub_cancel]
    exact D.at_history l (show j ≤ D.k by omega)
  let Z := fun y => D.proposal v H y
  have Zv (y) : Z y = D.log t n + D.m^(n+1)*y := by
    simp [Z,proposal,r,Hv,n,Nat.mod_eq_of_lt (D.log_lt g t (j*D.k))]
  let w := D.suffix t n
  have q : Z w = D.log t (n+D.k) := by rw [Zv,D.log_extend]
  have m (i) (p : i<D.N) :
      D.valueOf (D.childrenOf v i) = (D.story t).cells i := by
    unfold childrenOf
    simp only [Nat.not_lt.mpr a.le,a.ne.symm,↓reduceIte,ep]
    exact D.at_array l p
  have p (i y) (u : i<D.N) :
      D.validAt v z y i H (D.valueOf (D.childrenOf v i)) =
        (D.replayOn i (Z y) t (n+D.k)).2.toNat := by
    simp [validAt,Nat.not_lt.mpr a.le,a.ne.symm,replayOn,Z,r,m i u,n,add_mul]
  have offer_bit (y) : D.offer v z y H = Modulus.augBit D.width (Z y) z := by
    simp only [offer,Nat.not_lt.mpr a.le,a.ne.symm,↓reduceIte,Z]
  have s : 2^D.guesses v = D.m^D.k := by
    rw [guesses, ite_eq_right (not_le.mpr a),guessLength,D.powers]
  have tv : D.valueOf v = D.log t (n+D.k) := by
    rw [show D.valueOf v = _ from D.at_history l h]
    simp [t,n,add_mul]
  change D.Required v z
  dsimp only [Required]
  rw [s,sum_eq_single_of_mem w (mem_range.mpr (D.suffix_lt g _ _))]
  · rw [offer_bit w, tv]
    rw [prod_eq_one]
    · rw [mul_one,q]
    · intro i u
      rw [p i w (mem_range.mp u),q,D.replay_true g _ (D.log_agrees g t _) i]
      simp
  intro y b o
  have i : ∃ i < D.N, (D.replayOn i (Z y) t (n+D.k)).2 = false := by
    by_contra! u
    have y₀ : get D.m (Z y) 0 = (D.story t).ctrl := by
      rw [Zv, get_join_zero D.m (n+1) _ _ (by omega)]
      simpa only [Nat.add_zero] using D.log_agrees g t n 0 (by omega)
    have k := D.passes_agree g (n := n+D.k) y₀ (fun i p => ?_) -- placeholder
    · have q' : D.log t (n+D.k) = Z y := D.agrees_log g (by
        rw [Zv]
        rw [show n+D.k+1 = n+1+D.k by omega]
        exact join_lt (D.log_lt g t n) (mem_range.mp b)) k
      apply o
      have g' : D.m^(n+1)*w = D.m^(n+1)*y :=
        Nat.add_left_cancel (show _ from by rw [← Zv, ← Zv, q,q'])
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos D.m_pos _) g').symm
    · exact (Bool.eq_true_of_not_eq_false (u _ p))
  obtain ⟨i,h,k⟩ := i
  rw [prod_eq_zero (mem_range.mpr h),mul_zero]
  rw [p i y h,k]; simp

end

theorem certified (g : D.FiniteWords) : D.circuit.Good := by
  refine ⟨D.value_bounded g, fun v => ?_,fun v => ?_,fun v => ?_⟩
  · change D.guesses v ≤ D.width
    unfold guesses
    split
    · omega
    · apply Nat.mul_le_mul_left
      have := D.k_le; omega
  · intro h
    change D.baseOf v = true at h
    simp only [baseOf,Bool.and_eq_true,decide_eq_true_eq] at h
    change D.valueOf v = D.firstOf v
    unfold firstOf valueOf
    simp only [h.1,zero_mul]
    split
    · rfl
    next e =>
      have q := le_antisymm h.2 (le_of_not_gt e)
      simp [round,q, D.log_zero, story]
  · intro h z _
    change D.Required v z
    change D.baseOf v = false at h
    obtain (⟨e,l,j,b,rfl⟩ | ⟨e,l,j,b,rfl⟩) := D.either v
    · cases e with
      | zero => simp [baseOf,D.ac l b,D.ae l b,b.le] at h
      | succ e => exact D.req_array g l b z
    · cases j with
      | zero =>
        cases e with
        | zero => simp [baseOf,D.hc l b,D.he l b] at h
        | succ e => exact D.req_copy g l z
      | succ j => exact D.req_round g l b z
end Tour
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Tour
variable (D : Tour)

attribute [local irreducible] Fifths.Circuit.price
theorem coins_array {e i} (l : e<D.E) (h : i < D.N) :
    D.coins (D.mkV e i) = e*D.per := by
  simp [coins, D.ae l h,D.ac l h,h]

theorem coins_history {e i} (l : e<D.E) (h : i ≤ D.k) :
    D.coins (D.hV e i) = e*D.per + D.coinsHard + (i+1)*D.coinsEasy := by
  simp [coins,D.he l h,D.hc l h,D.hr l h]

-- Both kinds at once. Charge a retained Y only on a call into an array
-- column of this epoch.
theorem supplied (v : D.Vertex) (p : D.baseOf v = false) :
    D.coins (D.header v) + D.coinsEasy ≤ D.coins v ∧
    (∀ i < D.N, D.coins (D.childrenOf v i) + D.circuit.price (D.guesses v) ≤ D.coins v) := by
  rcases D.either v with ⟨e,l,j,b,rfl⟩|⟨e,l,j,b,rfl⟩
  · cases e with
    | zero => simp [baseOf,D.ae l b,D.ac l b,b.le] at p
    | succ e =>
      have h : e<D.E := by omega
      simp only [coins_array D l b,guesses,header,childrenOf,D.ac l b,D.ae l b,b,b.le,
        ↓reduceIte,Nat.add_sub_cancel,coins_array D h b,coins_history D h le_rfl,show D.circuit.price 0 = D.coinsEasy from rfl]
      constructor
      · unfold per
        nlinarith
      · intro i _
        unfold per
        nlinarith
  · cases j with
    | zero =>
      cases e with
      | zero => simp [baseOf,D.he l b,D.hc l b] at p
      | succ e =>
        have f : D.col (D.hV (e+1) 0) = D.N := D.hc l b
        have h : e<D.E := by omega
        simp only [coins_history D l b,guesses,header,childrenOf,f,D.he l b,le_refl,
          lt_self_iff_false,↓reduceIte,Nat.add_sub_cancel,coins_history D h le_rfl,show D.circuit.price 0 = D.coinsEasy from rfl]
        constructor
        · unfold per; nlinarith
        · intro i _
          unfold per; nlinarith
    | succ j =>
      have f : D.col (D.hV e (j+1)) > D.N := by rw [D.hc l b]; omega
      have q : j ≤ D.k := by omega
      simp only [header,guesses,childrenOf,D.he l b,D.hr l b,not_le.mpr f,Nat.not_lt.mpr f.le,
        Ne.symm f.ne,↓reduceIte,Nat.add_sub_cancel,coins_history D l b,coins_history D l q,
        show D.circuit.price D.guessLength = D.coinsHard from rfl]
      constructor
      · nlinarith
      · intro i u; rw [D.coins_array l u]; omega

theorem covers : D.circuit.Meter D.coins where
  cheap := fun v h => (D.supplied v h).1
  expensive := fun v h => (D.supplied v h).2

theorem coins_total (v : D.Vertex) : D.coins v ≤ D.E * D.per := by
  obtain (⟨e,l,j,b,rfl⟩|⟨e,l,j,b,rfl⟩) := D.either v
  · rw [D.coins_array l b]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt l)
  · rw [D.coins_history l b]
    calc
      _ ≤ (e+1)*D.per := by unfold per; nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ l
end Fifths.Tour

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Tour

def visits (D : Tour) := D.E * D.b

theorem finalDigit (D : Tour) (g : D.FiniteWords) :
    Radix.get D.m (D.valueOf D.target) D.b = (D.story D.visits).ctrl := by
  unfold target
  rw [D.at_history (by unfold E; omega) le_rfl]
  have e := D.log_agrees g ((D.E-1)*D.b) D.b D.b le_rfl
  simpa [visits,E,add_mul,b] using e

attribute [local irreducible] Fifths.Bin.pair Fifths.Modulus.chosen

/-- Epoch application. No simulation-specific assumptions beyond
bounded words, uniform interface, and appropriate amount of space. -/
theorem follows {I X : Type} {D : I → Tour} {x : I → List X} {S cp}
    (q : Runnable D x S cp) (g : ∀ i, (D i).FiniteWords)
    (h : Scaled S (fun i => (D i).E * (D i).per)) :
    Comp x S cp (fun i => ((D i).story (D i).visits).ctrl) := by
  let C := fun i => (D i).circuit
  have b : Comp x S cp (fun i => (D i).target.val) :=
    q.makeV (r := id) (Comp.refl q.kOf.source) q.kOf.plus1.minus1 (q.nOf.add q.kOf)
  have l := Circuit.evaluate (q.ready g) (fun i => (D i).certified (g i))
    (fun i => (D i).coins) (fun i => (D i).covers) (fun i => (D i).target)
    b (h.of_le (fun i => (D i).coins_total _))
  have y := Comp.digit q.mOf l q.bOf (q.powersFit id (fun i => Nat.le_succ (D i).b))
  exact y.congr (fun i => (D i).finalDigit (g i))

end Fifths.Tour

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Single
open Square Entry Fifths.Comp Radix Tour
variable {I X : Type}

namespace Kit
variable {M : Single X} {A : M.Sym} {x : I → List X} {S a b j : I → ℕ} {W : I → Site}
variable (p : M.Kit A x S a W)
include p

theorem onPaper (h : Comp x S a b) :
    Comp x S a (fun i => (M.tour (x i) (W i)).tape (b i)) := by
  let d (i : I) := M.glimpse (W i) (M.sensor (x i) none) (b i)
  let n i := (W i).b
  apply digits p.ofRadix p.ofBlock (p.subGranted (fun i => Nat.le_succ (n i)))
    (fun i => M.rpos _) d (fun i j _ => M.sym_lt _ _)
  intro e g w
  let k : Before n → I := fun i => i.1.1
  let u (i : Before n) := (W (k i)).pin (b (k i)) i.1.2
  have c := p.changeInput k g
  have l := c.ofPosition
  have v := ((g.trans (h.pull k)).mul c.ofBlock).add w
  have z := c.double
  have y := c.read none (u := u) (z.min (v.sub l))
  refine (((l.le v).both (v.le (l.add z))).iteB y
    (Comp.constant v.source (Entry.code (Entry.parse M.A 0)))).congr ?_
  intro i
  change _ = d (k i) _
  dsimp only [d,glimpse,Site.reach]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> rfl

theorem runnability : Runnable (fun i => M.tour (x i) (W i)) x S a :=
  { kOf := p.ofK
    cOf := p.ofC
    nOf := p.ofBlocks
    fitReg := p.budget
    initOf := p.start
    tapeOf := fun {_U} r {_s _t} o h => (p.changeInput r o).onPaper h
    selectOf := fun {_U} r {_s _t} o h _ => (p.changeInput r o).selecting h
    visitOf := fun {_U} r {_s _t _u} o h g a b => (p.changeInput r o).sweeping g h b a }
end Kit

noncomputable def lastWord (M : Single X) (x : List X) (W : Site) : ℕ :=
  let D := M.tour x W
  (D.story D.visits).ctrl

noncomputable def complete (M : Single X) (x : List X) (W : Site) :=
  M.doneAt W (M.lastWord x W)
noncomputable def readout (M : Single X) (x : List X) (W : Site) :=
  M.predict W (M.lastWord x W)
theorem if_complete (M : Single X) (x : List X) (W : Site)
    (h : M.complete x W) : M.readout x W = M.outcome x W.T :=
  M.reported x W h
theorem some_complete (M : Single X) (x : List X) (T k : ℕ) (h : 0<k) (l : T ≤ k^5) :
    ∃ a : Fin (k*k), M.complete x (Site.mk T k h a) = true := by
  exact M.sufficient x T k h l

namespace Kit
variable {M : Single X} {A : M.Sym} {x : I → List X} {S a : I → ℕ} {W : I → Site}
variable (p : M.Kit A x S a W)

include p
theorem solves (b : Scaled S (fun i =>
    let D := M.tour (x i) (W i); D.E * D.per)) :
    Comp x S a (fun i => (M.complete (x i) (W i)).toNat)
    ∧ Tells x S a (fun i => M.readout (x i) (W i)) := by
  have c := Tour.follows p.runnability (fun i => M.tour_bounded (x i) (W i)) b
  have d := p.parsed c
  exact ⟨d.time.eq p.ofCap, finite_map (fun y => code (M.finish y)) d.state⟩
end Kit
end Fifths.Single

end OAI
end
end

section
section
namespace OAI

namespace Fifths
namespace Cost
def lg (T : ℕ) := T.size + 1
theorem lg_pos (T : ℕ) : 0 < lg T := Nat.zero_lt_succ _
def power (T : ℕ) := (T.size+4)/5
def K (T : ℕ) := 2^power T
theorem K_pos (T : ℕ) : 0 < K T := by unfold K; positivity
theorem bigK (T : ℕ) : T ≤ K T ^ 5 := by
  unfold K; rw [← pow_mul]
  exact le_trans (Nat.lt_size_self T).le (Nat.pow_le_pow_right (by omega)
    (by unfold power; omega))

/-- room for any fixed power of the allowed accessor logarithm
and for start-up costs. -/
def bound (d T : ℕ) := K T*K T*lg T^(d+2)
theorem lg_pow_le (d T : ℕ) : lg T^d ≤ bound d T := by
  calc
    _ ≤ lg T^(d+2) := Nat.pow_le_pow_right (lg_pos _) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (K_pos _) (K_pos _))
theorem lg_le (d T : ℕ) : lg T ≤ bound d T := by
  calc
    _ = lg T ^ 1 := by simp
    _ ≤ lg T^(d+2) := Nat.pow_le_pow_right (lg_pos _) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (K_pos _) (K_pos _))
theorem bound_pos (d T : ℕ) : 0 < bound d T := lt_of_lt_of_le (lg_pos _) (lg_le ..)

variable {I X : Type}

theorem ofT {S a T : I → ℕ} {x : I → List X} (p : Comp x S a T) :
    Comp x S a (fun i => K (T i)) := by
  have v := p.size
  have s := p.source
  have q : Comp x S a (fun i => power (T i)) :=
    (v.add (Comp.constant s 4)).div (Comp.constant s 5)
  refine (Comp.constant s 2).pow q ?_
  refine Scaled.of_le ((Scaled.add p.target (Scaled.const _ 2))) (fun i => ?_)
  change (2^power (T i)).size ≤ (T i).size+2
  rw [Nat.size_pow]; unfold power; omega
end Cost

namespace Scaled
variable {I : Type} {S T a b : I → ℕ}

theorem looser (h : Scaled S a) (g : ∀ i, S i ≤ T i) : Scaled T a :=
  h.trans ((Scaled.refl T).of_le g)

theorem prodPos (h : Scaled S a) (g : Scaled T b)
    (l : ∀ i, 0 < S i) (p : ∀ i, 0<T i) :
    Scaled (fun i => S i*T i) (fun i => a i*b i) := by
  refine (h.mulFamily g).trans ⟨4,fun i => ?_⟩
  change (S i+1)*(T i+1) ≤ 4*(S i*T i+1)
  calc
    _ ≤ (S i+S i)*(T i+T i) :=
      Nat.mul_le_mul (Nat.add_le_add_left (l i) _) (Nat.add_le_add_left (p i) _)
    _ ≤ _ := by nlinarith
end Scaled

namespace Single
open Cost Tour
variable {X I : Type} (M : Single X) (W : I → Site) (x : I → List X)

/-- Simultaneous verification of register and stack bounds after
balancing. Uses arbitrary indices to avoid unnecessary restrictions
on profiles of inputs that can be rescanned. -/
theorem estimate (d : ℕ) (p : ∀ i, (W i).k = K (W i).T) :
    (Fits (fun i => bound d (W i).T) fun i =>
       let C := (M.tour (x i) (W i)).circuit; C.P.n ^ (C.width+1)) ∧
    Scaled (fun i => bound d (W i).T) (fun i =>
       let D := M.tour (x i) (W i); D.E * D.per) := by
  let T := fun i => (W i).T
  let k := fun i => (W i).k
  let b := fun i => (W i).b
  let J := fun i => lg (T i)
  let N := fun i => bound d (T i)
  let c := fun i => M.c (T i)
  let D := fun i => M.tour (x i) (W i)
  let C := fun i => (D i).circuit
  let width := fun i => (C i).width
  let kl := fun i => k i * J i
  let bl := fun i => b i * J i
  have kpos (i) : 0 < k i := (W i).positive
  have bpos (i) : 0 < b i := (W i).b_pos
  have jpos (i) : 0 < J i := lg_pos _
  have blpos (i) : 0 < bl i := Nat.mul_pos (bpos _) (jpos _)
  have klpos (i) : 0 < kl i := Nat.mul_pos (kpos _) (jpos _)
  have env (i) : bl i * J i ≤ N i := by
    change (k i * k i * J i) * J i ≤ K _ * K _ * J i^(d+2)
    rw [show k i = K (T i) from p i, mul_assoc,← pow_two (J i)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (jpos _) (show 2 ≤ d+2 by omega))
  have ft : Fits J T :=
    (Scaled.refl J).of_le (fun i => show (T i).size ≤ J i from Nat.le_succ _)
  have fc : Scaled J c := by
    have h : Scaled J (fun i => M.w (T i)) :=
      (((((Fits.const J 2).mul ft).add (Fits.const J (Fintype.card M.Q))).add
        (Fits.const J (Fintype.card M.A))).add (Fits.const J 1))
    exact h.mulConst M.fields
  have fk : Fits J k := by
    apply Scaled.of_le ((Scaled.refl J).add (Scaled.const _ 2))
    intro i
    rw [show k i=K (T i) from p i,Cost.K,Nat.size_pow]; unfold power
    change _ ≤ (T i).size + 1 + 2
    omega
  have fb : Fits J b := fk.mul fk
  have fw : Fits J width :=
    (Fits.of_scaled fc).mul (fb.add (Fits.const _ 1))
  have fn : Fits J (fun i => (D i).N) :=
    ((((Fits.const _ 2).mul ft).add fb).add (Fits.const _ 2))
  have fNodes : Fits J (fun i => (D i).total) :=
    (fk.add (Fits.const _ 1)).mul ((fn.add fk).add (Fits.const _ 1))
  have fP : Fits J (fun i => (C i).P.n) := by
    have h : Fits J (fun i => (C i).outerDegree) :=
      (fn.add (Fits.const _ 1)).mul fw
    exact ((((Fits.const _ 2).mul (h.add (Fits.const _ 1))).add (Fits.const _ 1))).mono
      (fun _ => (Modulus.chosen_small _).le)
  have wt : Scaled bl width := by
    have h := ((Scaled.refl b).add (Scaled.const _ 1)).prodPos fc bpos jpos
    exact h.congr fun i => show (b i+1)*c i = c i*(b i+1) from mul_comm _ _

  constructor
  · change Fits N (fun i => (C i).P.n ^ (width i+1))
    exact Fits.pow _ _ (((wt.add (Scaled.const _ 1)).prodPos fP blpos jpos).looser env)
  have l (f : I → ℕ) (h : Scaled J f) : Scaled kl f :=
    h.looser (fun i => Nat.le_mul_of_pos_left (J i) (kpos _))
  have g : Scaled kl (fun i => (D i).guessLength) := by
    refine ((Scaled.refl k).prodPos fc kpos jpos).congr (fun i => ?_)
    show k i*c i = c i*k i; ac_rfl
  let p1 := fun i =>
    1 + (C i).nodes.size + (C i).width.size + (C i).count.size + (C i).P.n.size
  have r : Scaled J p1 := ((((Scaled.const J 1).add fNodes).add fw).add fn).add fP
  have e : Scaled J (fun i => (D i).coinsEasy) := by
    refine (((r.add (Scaled.const J 0)).add (Scaled.const J 1)).mulConst 100).congr (fun i => ?_)
    show (p1 i+0+1)*100 = 100*(p1 i+0+1)
    ac_rfl
  have u : Scaled kl (fun i => (D i).coinsHard) := by
    refine (((((l p1 r).add g).add (Scaled.const kl 1))).mulConst 100).congr (fun i => ?_)
    show (p1 i+(D i).guessLength+1)*100 = 100*(p1 i+(D i).guessLength+1)
    ac_rfl
  have s : Scaled kl (fun i => (D i).per) :=
    u.add (((Scaled.refl k).add (Scaled.const _ 2)).prodPos e kpos jpos)
  refine (((Scaled.refl k).add (Scaled.const _ 1)).prodPos s kpos klpos).looser
    (fun i => ?_)
  have g (i : I) : k i * kl i = bl i := by change k i*(k i*J i)=k i*k i*J i; ring
  exact le_trans (g i).le (le_trans (Nat.le_mul_of_pos_right (bl i) (jpos _)) (env i))
end Single
end Fifths

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Single
open Entry Cost Fifths.Comp
variable {X I U : Type} (M : Single X)

def choiceSite (T a : ℕ) : Site :=
  let k := K T
  { T := T, k := k, positive := K_pos _
    left := ⟨a%(k*k),Nat.mod_lt _ (Nat.mul_pos (K_pos _) (K_pos _))⟩ }

theorem choice_at {T : ℕ} (a : Fin (K T * K T)) :
    choiceSite T a.val = Site.mk T (K T) (K_pos T) a := by
  have h : (choiceSite T a.val).left.val = a.val :=
    Nat.mod_eq_of_lt a.isLt
  exact congrArg (Site.mk T (K T) (K_pos T)) (Fin.ext h)

/-- Capped evaluator. All offsets, workspace reused. -/
theorem cappedRegister (A : M.Sym) (d : ℕ)
    {x : I → List X} {S T a : I → ℕ}
    (q : Comp x S a T) (h : Scaled S (fun i => Cost.bound d (T i)))
    (l : ∃ B, ∀ i, M.Gives A (x i) (T i) (B*(S i+1))) :
    Tells x S a (fun i => M.outcome (x i) (T i)) := by
  let n : I → ℕ := fun i => K (T i) * K (T i)
  let w := fun i j => choiceSite (T i) j
  let f := fun i j => M.complete (x i) (w i j)
  have u := Cost.ofT q
  have v : Comp x S a n := u.mul u
  have g : ∀ {U : Type} (r : U → I) {e o : U → ℕ},
      ReComp x S r e (fun i => a (r i)) →
      ReComp x S r e o →
      ReComp x S r e (fun i => (f (r i) (o i)).toNat) ∧
      Tells (fun i => x (r i)) (fun i => S (r i)) e
        (fun i => M.readout (x (r i)) (w (r i) (o i))) := by
    intro U r e o p l₀
    let W := fun i => w (r i) (o i)
    let X' := fun i => x (r i)
    let S' := fun i => S (r i)
    have est := M.estimate W X' d (fun _ => rfl)
    have c : M.Kit A X' S' e W :=
      { ofCap := p.trans (q.pull r)
        ofK := p.trans (u.pull r)
        ofPosition := l₀.mod (p.trans (v.pull r))
        budget := est.1.up (h.pull r)
        access := by obtain ⟨B,l⟩ := l; exact ⟨B,fun i => l (r i)⟩ }
    exact c.solves (est.2.trans (h.pull r))

  have k := scanPick f v (fun e p q =>
    (g (fun i : Before n => i.val.1) p q).1)

  have p i : f i (Scan.pick (f i) (n i)) = true := by
    obtain ⟨a,h⟩ := M.some_complete (x i) (T i) _ (K_pos _) (bigK _)
    apply (Scan.pick_spec _ _ ?_).2
    exact ⟨a.val,a.isLt,by rw [← choice_at] at h; exact h⟩
  refine Comp.congr ((g id (Comp.refl q.source) k).2) (fun i => ?_)
  exact congrArg code (M.if_complete _ _ (p i))

theorem capFits (d : ℕ) (T : I → ℕ) :
    Fits (fun i => Cost.bound d (T i)) T := by
  let S := fun i => Cost.bound d (T i)
  exact (Scaled.refl S).of_le (fun i => Nat.le_trans (Nat.le_succ _) (lg_le d (T i)))

end Fifths.Single

end OAI
end
end

section
section
namespace OAI

namespace Fifths.Cost


private theorem logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem one_le (T : ℕ) : 1 ≤ Log T := by
  unfold Log
  apply (le_div_iff₀ logpos).mpr
  rw [one_mul]
  apply Real.log_le_log (by norm_num)
  have : (0:ℝ) ≤ T := by positivity
  linarith

private theorem smallPow {T : ℕ} (h : T ≥ 2) :
    2^(T.size-1) ≤ T ∧ 1 ≤ T.size := by
  have b := Nat.size_pos.mpr (show 0<T by omega)
  exact ⟨Nat.lt_size.mp (by omega), b⟩

theorem lg_real {T : ℕ} (h : T ≥ 2) : (lg T:ℝ) ≤ 3 * Log T := by
  obtain ⟨p,l⟩ := smallPow h
  have q : ((T.size-1:ℕ) : ℝ) ≤ Log T := by
    unfold Log
    apply (le_div_iff₀ logpos).mpr
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact le_trans (by exact_mod_cast p) (show (T:ℝ) ≤ T+2 by linarith)
  have k := one_le T
  rw [Nat.cast_sub l,Nat.cast_one] at q
  unfold lg; push_cast
  linarith

theorem log_integer (T : ℕ) : Log T ≤ lg T := by
  have p : T+2 ≤ 2^lg T := by
    have h := Nat.lt_size_self T
    unfold lg; rw [pow_succ]; omega
  unfold Log
  apply (div_le_iff₀ logpos).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast p)

theorem k_fifth {T : ℕ} (h : T ≥ 2) : K T ^ 5 ≤ 32*T := by
  obtain ⟨p,l⟩ := smallPow h
  unfold K; rw [← pow_mul]
  calc
    _ ≤ 2^(T.size+4) := Nat.pow_le_pow_right (by omega) (by unfold power; omega)
    _ = 32*2^(T.size-1) := by
      nth_rw 1 [show T.size+4 = 5+(T.size-1) by omega]
      rw [pow_add]; norm_num
    _ ≤ 32*T := Nat.mul_le_mul_left 32 p

theorem k_real {T : ℕ} (h : T ≥ 2) : (K T:ℝ)*(K T:ℝ) ≤ 32*(T:ℝ)^exponent := by
  have p : (K T:ℝ)^5 ≤ 32*(T:ℝ) := by exact_mod_cast k_fifth h
  have a : (0:ℝ) ≤ T := by positivity
  have g : ((T:ℝ)^exponent)^(5:ℕ) = (T:ℝ)^(2:ℕ) := by
    rw [← Real.rpow_mul_natCast a]
    rw [show exponent * (↑(5:ℕ):ℝ) = ((2:ℕ):ℝ) by unfold exponent; norm_num,
      Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (show (5:ℕ)≠0 by decide)).mp
  rw [mul_pow,mul_pow,g]
  calc
    _ ≤ (32*(T:ℝ))*(32*(T:ℝ)) := mul_le_mul p p (by positivity) (by positivity)
    _ ≤ _ := by nlinarith

noncomputable def factor (d : ℕ) : ℝ := 32 * 3^(d+2)
theorem fpos (d : ℕ) : 0 < factor d := by unfold factor; positivity
theorem realBound (d : ℕ) {T : ℕ} (h : T≥2) :
    (bound d T:ℝ) ≤ factor d * (T:ℝ)^exponent * (Log T)^(d+2) := by
  have p := k_real h
  have q := lg_real h
  have b := one_le T
  unfold bound
  push_cast
  calc
    _ ≤ (32 * (T:ℝ)^exponent) * (3*Log T)^(d+2) :=
      mul_le_mul p (pow_le_pow_left₀ (by positivity) q _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; unfold factor; ring

-- The `+1` in a scaled natural bound. State concrete
-- constants. These formulas will be used pointwise.
theorem scaledReal (d u : ℕ) {T : ℕ} (h : T≥2) :
    ((u*(bound d T+1):ℕ) : ℝ) ≤
      (((u:ℝ)+1)*2*factor d) * (T:ℝ)^exponent * (Log T)^(d+2) := by
  have g := realBound d h
  have f : (1:ℝ) ≤ bound d T := by exact_mod_cast bound_pos d T
  have p := one_le T
  push_cast
  calc
    _ ≤ ((u:ℝ)+1)*(2*(bound d T:ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ ((u:ℝ)+1)*(2*(factor d * (T:ℝ)^exponent * (Log T)^(d+2))) := by gcongr
    _ = _ := by ring

/-- Absorb a prescribed polylog with real leading constant and
real exponent. -/
theorem absorbs (p q : ℝ) (_h : 1 ≤ p) :
    ∃ d c : ℕ, ∀ T : ℕ,
      p * Log T ^ q ≤ ((c*(bound d T + 1):ℕ):ℝ) := by
  obtain ⟨d,v⟩ := exists_nat_gt q
  obtain ⟨c,u⟩ := exists_nat_gt p
  refine ⟨d,c,?_⟩
  intro T
  have j := one_le T
  have l : Log T ^ q ≤ ((bound d T:ℕ) : ℝ) := calc
    _ ≤ Log T ^ (d:ℝ) := Real.rpow_le_rpow_of_exponent_le j v.le
    _ = Log T ^ d := Real.rpow_natCast ..
    _ ≤ (lg T:ℝ)^d := pow_le_pow_left₀ (by linarith) (log_integer T) _
    _ ≤ (bound d T:ℝ) := by exact_mod_cast lg_pow_le d T
  push_cast
  exact mul_le_mul u.le (by linarith) (Real.rpow_nonneg (by linarith) _) (by positivity)

end Fifths.Cost

end OAI
end
end

section
section
namespace OAI

/-!
One-tape simulation in two-fifths-power space, following OpenAI's
“Simulating One-Tape Time in Two-Fifths-Power Space”. The capped and
unknown-time bounds include all intermediate work storage and keep the
accessor and simulator fixed independently of the input and time cap.
-/

namespace Fifths
namespace Single
open Entry Cost
variable {X : Type} (M : Single X)


/-- Widen all promised runs of the accessor to a pointwise
integer bound. Parameter is integer so tight floors immaterial. -/
theorem accessed (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) :
    ∃ d c : ℕ, ∀ (x : List X) (T : ℕ), M.Access A p q x T →
      M.Gives A x T (c*(bound d T + 1)) := by
  obtain ⟨d,c,h⟩ := absorbs p q hp
  refine ⟨d,c,?_⟩
  intro x T e g u a
  obtain ⟨s,g,l⟩ := e g u a
  exact l.mono (by exact_mod_cast g.trans (h T))

/-- With binary cap as a separate read-only argument. Single
simulator for all promised input/cap pairs. Real pointwise space
bound (in particular a soft-O bound). `exponent` = 2/5. -/
theorem capped_oai [Fintype X] (A : M.Sym) (p q : ℝ) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∃ (N : TM X Unit M.Outcome) (e : ℕ) (c : ℝ), 0 < c ∧
      ∀ (x : List X) (T : ℕ), 2 ≤ T → M.Access A p q x T →
        ∃ b : ℕ, N.Within (binaryIn x (fun _ => T)) (M.outcome x T) b ∧
          (b:ℝ) ≤ c*(T:ℝ)^exponent*(Log T)^e := by
  classical
  obtain ⟨d,c,H⟩ := M.accessed A p q hp
  let I := {i : List X × ℕ // 2 ≤ i.2 ∧ M.Access A p q i.1 i.2}
  let x := fun i : I => i.val.1
  let T := fun i : I => i.val.2
  let S := fun i : I => bound d (T i)
  let f := fun i : I => M.outcome (x i) (T i)
  let e : M.Outcome ↪ ℕ := ⟨Entry.code,Entry.code_inj _⟩
  have l : Comp x S T (fun i => e (f i)) :=
    M.cappedRegister A d (Comp.refl (capFits d T)) (Scaled.refl S)
      ⟨c,fun i => H (x i) (T i) i.property.2⟩
  obtain ⟨N,u,w⟩ := Comp.withBinary (M.finish M.beginState) e l
  refine ⟨N,d+2,((u:ℝ)+1)*2*factor d,?_,?_⟩
  · have := fpos d; positivity
  intro x t g h
  exact ⟨_,w (⟨(x,t),g,h⟩ : I),scaledReal d u g⟩

end Single
end Fifths

end OAI
end
end

theorem solution : type_of% @OAI.Fifths.Single.capped_oai := @OAI.Fifths.Single.capped_oai
