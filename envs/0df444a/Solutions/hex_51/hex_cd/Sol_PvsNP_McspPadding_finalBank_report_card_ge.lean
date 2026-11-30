-- Prove2me | solution 1 for PvsNP.McspPadding.finalBank_report_card_ge
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T07:49:08.593673+00:00
-- url     : https://prove2.me/submissions/0ebddacd-e014-4adc-9227-163859e9729c

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

namespace NativeCofactorProof

theorem evalRegisters_append (g h : List Gate) (w : List Bool) :
    evalRegisters (g ++ h) w = evalRegisters h (evalRegisters g w) :=
  List.foldl_append

theorem evalRegisters_single (g : Gate) (w : List Bool) :
    evalRegisters [g] w = gateValue g w :: w := rfl

theorem evalRegisters_suffix (gs : List Gate) (w : List Bool) :
    ∃ fresh : List Bool, fresh.length = gs.length ∧ evalRegisters gs w = fresh ++ w := by
  induction gs generalizing w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨fresh, hsize, hout⟩ := ih (gateValue g w :: w)
    refine ⟨fresh ++ [gateValue g w], by simp [hsize], ?_⟩
    change evalRegisters gs (gateValue g w :: w) = _
    rw [hout, List.append_assoc]
    rfl

theorem wireAt_shift (gs : List Gate) (w : List Bool) (i : ℕ) :
    wireAt (evalRegisters gs w) (gs.length + i) = wireAt w i := by
  obtain ⟨fresh, hsize, hout⟩ := evalRegisters_suffix gs w
  unfold wireAt
  rw [hout, List.getElem?_append_right (by omega)]
  congr 2
  omega

/-- A relative index either names a wire built in this block, or one of
the virtual inputs supplied by its caller. -/
def relocateOperand (inputAddress : ℕ → ℕ) (built i : ℕ) : ℕ :=
  if i < built then i else built + inputAddress (i-built)

/-- Canonicalize copy opcodes and relocate both relative operands. -/
def relocateGate (inputAddress : ℕ → ℕ) (built : ℕ) (g : Gate) : Gate :=
  (min g.1 5, relocateOperand inputAddress built g.2.1, relocateOperand inputAddress built g.2.2)

def relocateBlock (inputAddress : ℕ → ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | built, g :: gs => relocateGate inputAddress built g :: relocateBlock inputAddress (built+1) gs

@[simp] theorem relocateBlock_length (inputAddress : ℕ → ℕ) (built : ℕ) (gs : List Gate) :
    (relocateBlock inputAddress built gs).length = gs.length := by
  induction gs generalizing built <;> simp [relocateBlock, *]

private theorem wireAt_relocateOperand (inputAddress : ℕ → ℕ) (fresh carrier source : List Bool)
    (h : ∀ i, wireAt carrier (inputAddress i) = wireAt source i) (i : ℕ) :
    wireAt (fresh ++ carrier) (relocateOperand inputAddress fresh.length i) =
      wireAt (fresh ++ source) i := by
  by_cases hi : i < fresh.length
  · simp only [relocateOperand, if_pos hi, wireAt, List.getElem?_append_left hi]
  · have hs : fresh.length ≤ i := Nat.le_of_not_gt hi
    unfold relocateOperand
    rw [if_neg hi]
    simp only [wireAt, List.getElem?_append_right hs,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact h (i-fresh.length)

private theorem sameGate_after_relocation (inputAddress : ℕ → ℕ) (fresh carrier source : List Bool)
    (h : ∀ i, wireAt carrier (inputAddress i) = wireAt source i) (g : Gate) :
    gateValue (relocateGate inputAddress fresh.length g) (fresh ++ carrier) =
      gateValue g (fresh ++ source) := by
  obtain ⟨op,i,j⟩ := g
  have hi := wireAt_relocateOperand inputAddress fresh carrier source h i
  have hj := wireAt_relocateOperand inputAddress fresh carrier source h j
  unfold wireAt at hi hj
  simp only [gateValue, relocateGate, hi, hj]
  by_cases le : op ≤ 5
  · rw [Nat.min_eq_left le]
  · have lt : 5 < op := Nat.lt_of_not_ge le
    rw [Nat.min_eq_right (Nat.le_of_lt lt)]
    simp only [show op ≠ 0 by omega, show op ≠ 1 by omega, show op ≠ 2 by omega,
      show op ≠ 3 by omega, show op ≠ 4 by omega, if_false]
    rfl

/-- Execute a gate block on virtual inputs, preserving the real register
file as a suffix. Each original gate yields exactly one relocated gate. -/
theorem relocateBlock_eval (inputAddress : ℕ → ℕ) (gs : List Gate)
    (fresh carrier source : List Bool) (h : ∀ i, wireAt carrier (inputAddress i) = wireAt source i) :
    ∃ made : List Bool, made.length = gs.length ∧
      evalRegisters (relocateBlock inputAddress fresh.length gs) (fresh ++ carrier) =
        made ++ fresh ++ carrier ∧
      evalRegisters gs (fresh ++ source) = made ++ fresh ++ source := by
  induction gs generalizing fresh with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons g gs ih =>
    let b := gateValue g (fresh ++ source)
    have he := sameGate_after_relocation inputAddress fresh carrier source h g
    obtain ⟨made,hl,hr,hs⟩ := ih (b :: fresh)
    refine ⟨made ++ [b], by simp [hl], ?_, ?_⟩
    · change evalRegisters ([relocateGate inputAddress fresh.length g] ++
        relocateBlock inputAddress (fresh.length+1) gs) (fresh ++ carrier) = _
      rw [evalRegisters_append, evalRegisters_single, he]
      simpa only [List.length_cons, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append, b] using hr
    · change evalRegisters ([g] ++ gs) (fresh ++ source) = _
      rw [evalRegisters_append, evalRegisters_single]
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, b] using hs

/-- Map every out-of-range virtual input to one permanently false register. -/
def totalInputAddress (width zeroAddress : ℕ) (address : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < width then address i else zeroAddress

theorem totalInputAddress_correct (carrier source : List Bool) (zeroAddress : ℕ) (address : ℕ → ℕ)
    (hz : wireAt carrier zeroAddress = false)
    (h : ∀ i < source.length, wireAt carrier (address i) = wireAt source i) :
    ∀ i, wireAt carrier (totalInputAddress source.length zeroAddress address i) = wireAt source i := by
  intro i
  by_cases hi : i < source.length
  · simpa only [totalInputAddress, if_pos hi] using h i hi
  · rw [totalInputAddress, if_neg hi, hz]
    simp only [wireAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi), Option.getD_none]

theorem relocateBlock_eval_prefix (inputAddress : ℕ → ℕ) (gs : List Gate)
    (carrier source : List Bool) (h : ∀ i, wireAt carrier (inputAddress i) = wireAt source i) :
    ∃ made : List Bool, made.length = gs.length ∧
      evalRegisters (relocateBlock inputAddress 0 gs) carrier = made ++ carrier ∧
      evalRegisters gs source = made ++ source := by
  simpa only [List.length_nil, List.nil_append, List.append_nil] using
    relocateBlock_eval inputAddress gs [] carrier source h

private inductive Wire where
  | fixed (value : Bool)
  | retained (address : ℕ)

private def Wire.read (regs : List Bool) : Wire → Bool
  | .fixed b => b
  | .retained i => wireAt regs i

private def Wire.shift : Wire → Wire
  | .fixed b => .fixed b
  | .retained i => .retained (i + 1)

private def push (a : Wire) (env : ℕ → Wire) : ℕ → Wire
  | 0 => a
  | i + 1 => env i

private theorem wire_zero (regs : List Bool) : wireAt regs 0 = regs.head?.getD false := by
  cases regs <;> rfl

private theorem read_zero (b : Bool) (regs : List Bool) : wireAt (b :: regs) 0 = b := rfl

private theorem read_succ (b : Bool) (regs : List Bool) (i : ℕ) :
    wireAt (b :: regs) (i + 1) = wireAt regs i := rfl

private theorem read_shift (regs : List Bool) (b : Bool) (a : Wire) :
    a.shift.read (b :: regs) = a.read regs := by
  cases a <;> rfl

/-- The result is either an alias for the new virtual register or one emitted gate. -/
private def reduceGate (env : ℕ → Wire) (g : Gate) : Wire ⊕ Gate :=
  if g.1 = 0 then .inl (.fixed false)
  else if g.1 = 1 then .inl (.fixed true)
  else if g.1 = 2 then
    match env g.2.1 with
    | .fixed b => .inl (.fixed (!b))
    | .retained i => .inr (2,i,0)
  else if g.1 = 3 then
    match env g.2.1, env g.2.2 with
    | .fixed false, _ => .inl (.fixed false)
    | .fixed true, b => .inl b
    | _, .fixed false => .inl (.fixed false)
    | a, .fixed true => .inl a
    | .retained i, .retained j => .inr (3,i,j)
  else if g.1 = 4 then
    match env g.2.1, env g.2.2 with
    | .fixed true, _ => .inl (.fixed true)
    | .fixed false, b => .inl b
    | _, .fixed true => .inl (.fixed true)
    | a, .fixed false => .inl a
    | .retained i, .retained j => .inr (4,i,j)
  else .inl (env g.2.1)

private def reducedValue (regs : List Bool) : Wire ⊕ Gate → Bool
  | .inl a => a.read regs
  | .inr g => gateValue g regs

private def readOpcode (op : ℕ) (a b : Bool) : Bool :=
  if op = 0 then false
  else if op = 1 then true
  else if op = 2 then !a
  else if op = 3 then a && b
  else if op = 4 then a || b
  else a

private theorem gateValue_eq (g : Gate) (regs : List Bool) :
    gateValue g regs = readOpcode g.1 (wireAt regs g.2.1) (wireAt regs g.2.2) := rfl

private theorem reduceGate_correct (env : ℕ → Wire) (g : Gate) (regs : List Bool) :
    reducedValue regs (reduceGate env g) =
      readOpcode g.1 ((env g.2.1).read regs) ((env g.2.2).read regs) := by
  obtain ⟨op,i,j⟩ := g
  by_cases high : 5 ≤ op
  · simp [reduceGate, readOpcode, reducedValue, show op ≠ 0 by omega,
      show op ≠ 1 by omega, show op ≠ 2 by omega, show op ≠ 3 by omega, show op ≠ 4 by omega]
  · interval_cases op
    · rfl
    · rfl
    · cases a : env i <;> simp [reduceGate, readOpcode, reducedValue, a, gateValue_eq, Wire.read]
    · cases a : env i with
      | fixed bit =>
        cases bit <;> simp [reduceGate, readOpcode, reducedValue, a, Wire.read]
      | retained k =>
        cases b : env j with
        | fixed bit => cases bit <;> simp [reduceGate, readOpcode, reducedValue, a, b, Wire.read]
        | retained l => simp [reduceGate, readOpcode, reducedValue, a, b, gateValue_eq, Wire.read]
    · cases a : env i with
      | fixed bit =>
        cases bit <;> simp [reduceGate, readOpcode, reducedValue, a, Wire.read]
      | retained k =>
        cases b : env j with
        | fixed bit => cases bit <;> simp [reduceGate, readOpcode, reducedValue, a, b, Wire.read]
        | retained l => simp [reduceGate, readOpcode, reducedValue, a, b, gateValue_eq, Wire.read]

private theorem reduceGate_retained_correct (env : ℕ → Wire) (g h : Gate)
    (dst src : List Bool) (kept : reduceGate env g = .inr h)
    (agree : ∀ i j, env i = .retained j → wireAt dst j = wireAt src i) :
    gateValue h dst = gateValue g src := by
  obtain ⟨op,i,j⟩ := g
  by_cases high : 5 ≤ op
  · simp [reduceGate, show op ≠ 0 by omega, show op ≠ 1 by omega,
      show op ≠ 2 by omega, show op ≠ 3 by omega, show op ≠ 4 by omega] at kept
  · interval_cases op
    · simp [reduceGate] at kept
    · simp [reduceGate] at kept
    · cases a : env i with
      | fixed b => simp [reduceGate, a] at kept
      | retained p =>
        simp [reduceGate, a] at kept
        subst h
        simp [gateValue_eq, readOpcode, agree i p a]
    · cases a : env i with
      | fixed b => cases b <;> simp [reduceGate, a] at kept
      | retained p =>
        cases b : env j with
        | fixed c => cases c <;> simp [reduceGate, a, b] at kept
        | retained q =>
          simp [reduceGate, a, b] at kept
          subst h
          simp [gateValue_eq, readOpcode, agree i p a, agree j q b]
    · cases a : env i with
      | fixed b => cases b <;> simp [reduceGate, a] at kept
      | retained p =>
        cases b : env j with
        | fixed c => cases c <;> simp [reduceGate, a, b] at kept
        | retained q =>
          simp [reduceGate, a, b] at kept
          subst h
          simp [gateValue_eq, readOpcode, agree i p a, agree j q b]

private def grow (env : ℕ → Wire) : ℕ → Wire := push (.retained 0) (Wire.shift ∘ env)

private def reduceCofactor (env : ℕ → Wire) : List Gate → List Gate × (ℕ → Wire)
  | [] => ([],env)
  | g :: gs =>
    match reduceGate env g with
    | .inl a => reduceCofactor (push a env) gs
    | .inr h => let (rest, env') := reduceCofactor (grow env) gs; (h :: rest, env')

private theorem reduceCofactor_budget (env : ℕ → Wire) (gs : List Gate) :
    (reduceCofactor env gs).1.length ≤ gs.length := by
  induction gs generalizing env with
  | nil => simp [reduceCofactor]
  | cons g gs ih =>
    cases step : reduceGate env g with
    | inl a =>
      simp [reduceCofactor, step]
      exact (ih (push a env)).trans (Nat.le_succ _)
    | inr h =>
      simpa [reduceCofactor, step] using ih (grow env)

private theorem evalRegisters_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    evalRegisters (g :: gs) w = evalRegisters gs (gateValue g w :: w) := rfl

private theorem reduceCofactor_sound (env : ℕ → Wire) (gs : List Gate) (dst src : List Bool)
    (agree : ∀ i, (env i).read dst = wireAt src i) (i : ℕ) :
    ((reduceCofactor env gs).2 i).read (evalRegisters (reduceCofactor env gs).1 dst) =
      wireAt (evalRegisters gs src) i := by
  induction gs generalizing env dst src with
  | nil => simpa [reduceCofactor, evalRegisters] using agree i
  | cons g gs ih =>
    have meaning := reduceGate_correct env g dst
    rw [agree, agree, ← gateValue_eq] at meaning
    cases step : reduceGate env g with
    | inl a =>
      have new : ∀ j, ((push a env) j).read dst = wireAt (gateValue g src :: src) j := by
        intro j
        cases j with
        | zero => simpa [push, step, reducedValue, read_zero] using meaning
        | succ j => simpa [push, read_succ] using agree j
      simpa [reduceCofactor, step, evalRegisters_cons] using
        ih (push a env) dst (gateValue g src :: src) new
    | inr h =>
      have val : gateValue h dst = gateValue g src := by
        simpa [step, reducedValue] using meaning
      have new : ∀ j, ((grow env) j).read (gateValue h dst :: dst) =
          wireAt (gateValue g src :: src) j := by
        intro j
        cases j with
        | zero => simpa [grow, push, Wire.read, read_zero] using val
        | succ j => simpa [grow, push, read_shift, read_succ] using agree j
      simpa [reduceCofactor, step, evalRegisters_cons] using
        ih (grow env) (gateValue h dst :: dst) (gateValue g src :: src) new

private theorem reduceCofactor_kept (env : ℕ → Wire) (gs : List Gate) (dst src : List Bool)
    (nonempty : gs ≠ []) (sameSize : (reduceCofactor env gs).1.length = gs.length)
    (agree : ∀ i j, env i = .retained j → wireAt dst j = wireAt src i) :
    eval (reduceCofactor env gs).1 dst = eval gs src := by
  induction gs generalizing env dst src with
  | nil => exact (nonempty rfl).elim
  | cons g gs ih =>
    cases step : reduceGate env g with
    | inl a =>
      have ceiling := reduceCofactor_budget (push a env) gs
      simp [reduceCofactor, step] at sameSize
      omega
    | inr h =>
      have val := reduceGate_retained_correct env g h dst src step agree
      cases gs with
      | nil => simpa [reduceCofactor, step, eval, evalRegisters_single] using val
      | cons next rest =>
        have nextSize : (reduceCofactor (grow env) (next :: rest)).1.length = (next :: rest).length := by
          simpa [reduceCofactor, step] using sameSize
        have point : ∀ i j, grow env i = .retained j →
            wireAt (gateValue h dst :: dst) j = wireAt (gateValue g src :: src) i := by
          intro i j eq
          cases i with
          | zero =>
            have q : j = 0 := by simpa [grow, push] using eq.symm
            simpa [q, read_zero] using val
          | succ i =>
            cases old : env i with
            | fixed b => simp [grow, push, Wire.shift, old] at eq
            | retained p =>
              have q : j = p + 1 := by simpa [grow, push, Wire.shift, old] using eq.symm
              simpa [q, read_succ] using agree i p old
        have later := ih (grow env) (gateValue h dst :: dst) (gateValue g src :: src)
          (by simp) nextSize point
        simpa [reduceCofactor, step, eval, evalRegisters_cons] using later

private def expose (gs : List Gate) : Wire → List Gate
  | .fixed b => [(b.toNat,0,0)]
  | .retained i => if i < gs.length then gs.take (gs.length - i) else [(5,i-gs.length,0)]

private theorem expose_budget (gs : List Gate) (a : Wire) :
    (expose gs a).length ≤ max 1 gs.length := by
  cases a with
  | fixed b => simp [expose]
  | retained i =>
    by_cases inside : i < gs.length
    · simp [expose, inside]
    · simp [expose, inside]

private theorem expose_correct (gs : List Gate) (regs : List Bool) (a : Wire) :
    eval (expose gs a) regs = a.read (evalRegisters gs regs) := by
  cases a with
  | fixed b =>
    cases b <;> simp [expose, eval, evalRegisters_single, gateValue, Wire.read, Bool.toNat]
  | retained i =>
    by_cases inside : i < gs.length
    · let k := gs.length-i
      have rest : (gs.drop k).length = i := by simp [k]; omega
      have equal := (wireAt_shift (gs.drop k) (evalRegisters (gs.take k) regs) 0).symm
      rw [rest, Nat.add_zero, ← evalRegisters_append, List.take_append_drop] at equal
      simpa [expose, inside, k, Wire.read, eval, wire_zero] using equal
    · have loc : gs.length + (i-gs.length) = i := by omega
      have equal := wireAt_shift gs regs (i-gs.length)
      rw [loc] at equal
      simpa [expose, inside, eval, evalRegisters_single, gateValue, Wire.read, wireAt] using equal.symm

private def initialWires {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (pin : Fin k → Bool) (i : ℕ) : Wire :=
  if h : i < n then (split ⟨i,h⟩).elim (fun j : Fin k => .fixed (pin j)) (fun j : Fin m => .retained j.val)
  else .fixed false

private theorem wireAt_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    wireAt (List.ofFn x) i = if h : i < n then x ⟨i,h⟩ else false := by
  simp only [wireAt, List.getElem?_ofFn]
  split <;> rfl

private theorem initialWires_correct {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (pin : Fin k → Bool) (x : Fin m → Bool) (i : ℕ) :
    (initialWires split pin i).read (List.ofFn x) =
      wireAt (List.ofFn (fun j => (split j).elim pin x)) i := by
  rw [wireAt_ofFn]
  by_cases valid : i < n
  · cases image : split ⟨i,valid⟩ with
    | inl j => simp [initialWires, valid, image, Wire.read]
    | inr j => simp [initialWires, valid, image, Wire.read, wireAt_ofFn, j.isLt]
  · simp [initialWires, valid, Wire.read]

private theorem initialWires_live {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (pin : Fin k → Bool) (a : Fin n → Bool) (i j : ℕ)
    (live : initialWires split pin i = .retained j) :
    wireAt (List.ofFn (fun v : Fin m => a (split.symm (.inr v)))) j = wireAt (List.ofFn a) i := by
  by_cases valid : i < n
  · cases image : split ⟨i,valid⟩ with
    | inl t => simp [initialWires, valid, image] at live
    | inr t =>
      have addr : t.val = j := by simpa [initialWires, valid, image] using live
      subst j
      have equal : split.symm (.inr t) = ⟨i,valid⟩ := by rw [← image]; simp
      simp [wireAt_ofFn, valid, t.isLt, equal]
  · simp [initialWires, valid] at live

/-- Fixing arbitrary input wires preserves the native gate bound when at least
one gate is available. -/
theorem gateBound_cofactor {n k m s : ℕ} (positive : 1 ≤ s)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (small : gateBound f s) : gateBound (cofactor split pin f) s := by
  obtain ⟨gs, budget, computes⟩ := small
  let r := reduceCofactor (initialWires split pin) gs
  refine ⟨expose r.1 (r.2 0), ?_, fun x => ?_⟩
  · have cost := expose_budget r.1 (r.2 0)
    have red : r.1.length ≤ gs.length := reduceCofactor_budget _ _
    omega
  · rw [expose_correct]
    have val := reduceCofactor_sound (initialWires split pin) gs (List.ofFn x)
      (List.ofFn (fun j => (split j).elim pin x)) (initialWires_correct split pin x) 0
    rw [wire_zero] at val
    exact val.trans (computes _)

/-- If one cofactor already requires the full native gate budget, the entire
function ignores the fixed inputs. Native constant and copy opcodes and
out-of-range reads are included, and the native result is the newest wire. -/
theorem gateBound_saturated_cofactor {n k m s : ℕ} (positive : 2 ≤ s)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (small : gateBound f s) (saturated : ¬ gateBound (cofactor split pin f) (s-1)) :
    ∀ a : Fin n → Bool, f a = cofactor split pin f (fun j => a (split.symm (.inr j))) := by
  obtain ⟨gs, budget, computes⟩ := small
  let r := reduceCofactor (initialWires split pin) gs
  have red : r.1.length ≤ gs.length := reduceCofactor_budget _ _
  have reduced : gateBound (cofactor split pin f) (max 1 r.1.length) := by
    refine ⟨expose r.1 (r.2 0), expose_budget _ _, fun x => ?_⟩
    rw [expose_correct]
    have val := reduceCofactor_sound (initialWires split pin) gs (List.ofFn x)
      (List.ofFn (fun j => (split j).elim pin x)) (initialWires_correct split pin x) 0
    rw [wire_zero] at val
    exact val.trans (computes _)
  have exhaust : r.1.length = s := by
    by_contra less
    obtain ⟨c,hc,he⟩ := reduced
    exact saturated ⟨c, by omega, he⟩
  have same : r.1.length = gs.length := by omega
  have nonempty : gs ≠ [] := by
    intro empty
    have len : gs.length = s := same.symm.trans exhaust
    simp [empty] at len
    omega
  intro a
  let x : Fin m → Bool := fun j => a (split.symm (.inr j))
  have arbitrary : eval r.1 (List.ofFn x) = eval gs (List.ofFn a) :=
    reduceCofactor_kept _ _ _ _ nonempty same (initialWires_live split pin a)
  have pinned : eval r.1 (List.ofFn x) = eval gs (List.ofFn (fun j => (split j).elim pin x)) := by
    apply reduceCofactor_kept _ _ _ _ nonempty same
    intro i j live
    have val := initialWires_correct split pin x i
    rw [live] at val
    exact val
  exact (computes a).symm.trans (arbitrary.symm.trans (pinned.trans (computes _)))

theorem cofactor_extendCofactor {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (pin : Fin k → Bool) (g : Table m) : cofactor split pin (extendCofactor split g) = g := by
  funext x
  change g (fun j => (split (split.symm (.inr j))).elim pin x) = g x
  simp

private def liftedAddress {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m) (i : ℕ) : ℕ :=
  if h : i < m then (split.symm (.inr ⟨i,h⟩)).val else n

private theorem liftedAddress_correct {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (a : Fin n → Bool) (i : ℕ) :
    wireAt (List.ofFn a) (liftedAddress split i) =
      wireAt (List.ofFn (fun j : Fin m => a (split.symm (.inr j)))) i := by
  by_cases valid : i < m
  · let v := split.symm (.inr (⟨i,valid⟩ : Fin m))
    have atAddress : liftedAddress split i = v.val := by simp [liftedAddress, valid, v]
    rw [atAddress, wireAt_ofFn, wireAt_ofFn, dif_pos v.isLt, dif_pos valid]
  · simp [liftedAddress, valid, wireAt_ofFn]

private theorem eval_lifted {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (gs : List Gate) (nonempty : gs ≠ []) (a : Fin n → Bool) :
    eval (relocateBlock (liftedAddress split) 0 gs) (List.ofFn a) =
      eval gs (List.ofFn (fun j : Fin m => a (split.symm (.inr j)))) := by
  obtain ⟨fresh, size, left, right⟩ := relocateBlock_eval_prefix (liftedAddress split) gs
    (List.ofFn a) (List.ofFn (fun j : Fin m => a (split.symm (.inr j))))
    (liftedAddress_correct split a)
  unfold eval
  rw [left, right]
  cases fresh with
  | nil => exact (nonempty (List.length_eq_zero_iff.mp size.symm)).elim
  | cons b bs => rfl

theorem gateBound_extendCofactor {n k m s : ℕ} (positive : 1 ≤ s)
    (split : Fin n ≃ Fin k ⊕ Fin m) {g : Table m} (small : gateBound g s) :
    gateBound (extendCofactor split g) s := by
  obtain ⟨gs, size, computes⟩ := small
  by_cases empty : gs = []
  · subst gs
    refine ⟨[(5,liftedAddress split 0,0)], positive, fun a => ?_⟩
    have first := liftedAddress_correct split a 0
    rw [wire_zero] at first
    have step : eval [(5,liftedAddress split 0,0)] (List.ofFn a) =
        wireAt (List.ofFn a) (liftedAddress split 0) := rfl
    exact step.trans (first.trans (computes _))
  · exact ⟨relocateBlock (liftedAddress split) 0 gs, by simpa using size,
      fun a => (eval_lifted split gs empty a).trans (computes _)⟩

/-- A table with a prescribed saturated cofactor meets the native gate budget
exactly when it repeats that cofactor on every choice of the fixed coordinates. -/
theorem gateBound_iff_repeat_saturated_cofactor {n k m s : ℕ} (positive : 2 ≤ s)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) (f : Table n)
    (fit : gateBound (cofactor split pin f) s)
    (saturated : ¬ gateBound (cofactor split pin f) (s-1)) :
    gateBound f s ↔ f = extendCofactor split (cofactor split pin f) := by
  constructor
  · intro small
    funext a
    exact gateBound_saturated_cofactor positive split pin small saturated a
  · intro repeated
    exact repeated.symm ▸ gateBound_extendCofactor (by omega : 1 ≤ s) split fit

end NativeCofactorProof

namespace FinalBankReportProof

open NativeCofactorProof (cofactor_extendCofactor gateBound_iff_repeat_saturated_cofactor)

noncomputable def finalBankTable {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (old final : Table m) : Table n := by
  classical
  exact fun a =>
    (if ∀ j : Fin k, a (split.symm (.inl j)) = true then final else old)
      (fun i => a (split.symm (.inr i)))

private theorem finalBank_ones {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (old final : Table m) :
    cofactor split (fun _ => true) (finalBankTable split old final) = final := by
  funext a
  simp [cofactor, finalBankTable]

private theorem finalBank_zeros {n k m : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (hasSelector : 0 < k) (old final : Table m) :
    cofactor split (fun _ => false) (finalBankTable split old final) = old := by
  let first : Fin k := ⟨0, hasSelector⟩
  have off : ¬ (∀ _ : Fin k, False) := fun on => on first
  funext a
  simp [cofactor, finalBankTable, off]

/-- An exact-budget last bank turns the native gate test into equality. -/
theorem finalBank_gateBound_iff_equal {n k m s : ℕ} (split : Fin n ≃ Fin k ⊕ Fin m)
    (hasSelector : 0 < k) (enough : 2 ≤ s) (old final : Table m)
    (small : gateBound final s) (tight : ¬gateBound final (s-1)) :
    gateBound (finalBankTable split old final) s ↔ old = final := by
  have last := finalBank_ones split old final
  have complexity := gateBound_iff_repeat_saturated_cofactor enough split (fun _ => true)
    (finalBankTable split old final) (last.symm ▸ small) (last.symm ▸ tight)
  rw [last] at complexity
  constructor
  · intro yes
    have repeated := complexity.mp yes
    have first := finalBank_zeros split hasSelector old final
    rw [repeated, cofactor_extendCofactor] at first
    exact first.symm
  · rintro rfl
    apply complexity.mpr
    funext a
    unfold finalBankTable extendCofactor
    split <;> rfl

/-- An exact deterministic report before the last block is injective on
any injectively indexed family of exact-budget payloads. -/
theorem finalBank_report_card_ge {n k m s : ℕ} {Family Report : Type}
    [Fintype Family] [Fintype Report]
    (split : Fin n ≃ Fin k ⊕ Fin m) (hasSelector : 0 < k) (enough : 2 ≤ s)
    (g : Family → Table m) (distinct : Function.Injective g)
    (exactSize : ∀ v, gateBound (g v) s ∧ ¬gateBound (g v) (s-1))
    (report : Family → Report) (accepts : Report → Table m → Prop)
    (correct : ∀ v w, accepts (report v) (g w) ↔
      gateBound (finalBankTable split (g v) (g w)) s) :
    Fintype.card Family ≤ Fintype.card Report := by
  have law (v w : Family) : accepts (report v) (g w) ↔ g v = g w :=
    (correct v w).trans (finalBank_gateBound_iff_equal split hasSelector enough
      (g v) (g w) (exactSize w).1 (exactSize w).2)
  apply Fintype.card_le_of_injective report
  intro v w same
  have acceptsSelf := (law w w).mpr rfl
  rw [← same] at acceptsSelf
  exact distinct ((law v w).mp acceptsSelf)

end FinalBankReportProof

theorem solution {n k m s : ℕ} {Family Report : Type}
    [Fintype Family] [Fintype Report]
    (split : Fin n ≃ Fin k ⊕ Fin m) (hasSelector : 0 < k) (enough : 2 ≤ s)
    (g : Family → Table m) (distinct : Function.Injective g)
    (exactSize : ∀ v, gateBound (g v) s ∧ ¬gateBound (g v) (s-1))
    (report : Family → Report) (accepts : Report → Table m → Prop)
    (correct : ∀ v w, accepts (report v) (g w) ↔
      gateBound (by
        classical
        exact fun a =>
          (if ∀ j : Fin k, a (split.symm (.inl j)) = true then g w else g v)
            (fun i => a (split.symm (.inr i)))) s) :
    Fintype.card Family ≤ Fintype.card Report := by
  exact FinalBankReportProof.finalBank_report_card_ge split hasSelector enough g distinct exactSize report accepts correct
