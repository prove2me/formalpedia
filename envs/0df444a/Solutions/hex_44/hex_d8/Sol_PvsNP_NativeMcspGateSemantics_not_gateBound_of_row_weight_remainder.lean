-- Prove2me | solution 1 for PvsNP.NativeMcspGateSemantics.not_gateBound_of_row_weight_remainder
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T09:08:45.757577+00:00
-- url     : https://prove2.me/submissions/c6824bdb-b4d0-4ea3-993b-2484d49f3c49

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

namespace NativeNearSaturationProof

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

/-- Trace a set of demanded registers backwards over one gate. -/
def predecessorDemand (demanded operands : Finset ℕ) : Finset ℕ :=
  (demanded.erase 0).image Nat.pred ∪ (if 0 ∈ demanded then operands else ∅)

private def successor : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

/-- A gate can add at most its deletion charge to the number of demanded
fixed registers. A demand for a fixed result pays for one fixed operand. -/
theorem fixed_predecessor_card_le (oldFixed newFixed : ℕ → Prop)
    [DecidablePred oldFixed] [DecidablePred newFixed]
    (demanded operands : Finset ℕ) (charge : ℕ)
    (shifts : ∀ i, newFixed (i+1) ↔ oldFixed i)
    (bound : (operands.filter oldFixed).card ≤ (if newFixed 0 then 1 else 0)+charge) :
    ((predecessorDemand demanded operands).filter oldFixed).card ≤
      (demanded.filter newFixed).card+charge := by
  let tail := ((demanded.erase 0).image Nat.pred).filter oldFixed
  let fixedAfter := demanded.filter newFixed
  have fitted : tail.map successor ⊆ fixedAfter.erase 0 := by
    intro i hi
    obtain ⟨j, jPresent, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨mapped, isFixed⟩ := Finset.mem_filter.mp jPresent
    obtain ⟨k, inTail, atPred⟩ := Finset.mem_image.mp mapped
    obtain ⟨nonzero, present⟩ := Finset.mem_erase.mp inTail
    have loc : k = j+1 := by
      cases k with
      | zero => exact (nonzero rfl).elim
      | succ t =>
        change t = j at atPred
        subst t
        rfl
    subst k
    exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _,
      Finset.mem_filter.mpr ⟨present, (shifts j).mpr isFixed⟩⟩
  have tailCap : tail.card ≤ (fixedAfter.erase 0).card := by
    simpa only [Finset.card_map] using Finset.card_le_card fitted
  have tailLe : tail.card ≤ fixedAfter.card :=
    tailCap.trans (Finset.card_le_card (Finset.erase_subset 0 fixedAfter))
  by_cases needs : 0 ∈ demanded
  · have unionCap : ((predecessorDemand demanded operands).filter oldFixed).card ≤
        tail.card+(operands.filter oldFixed).card := by
      rw [predecessorDemand, if_pos needs, Finset.filter_union]
      exact Finset.card_union_le _ _
    by_cases fixedHead : newFixed 0
    · have hadHead : 0 ∈ fixedAfter := Finset.mem_filter.mpr ⟨needs,fixedHead⟩
      have positive : 0 < fixedAfter.card := Finset.card_pos.mpr ⟨0,hadHead⟩
      rw [Finset.card_erase_of_mem hadHead] at tailCap
      rw [if_pos fixedHead] at bound
      change _ ≤ fixedAfter.card+charge
      omega
    · rw [if_neg fixedHead, zero_add] at bound
      exact unionCap.trans (Nat.add_le_add tailLe bound)
  · have onlyTail : ((predecessorDemand demanded operands).filter oldFixed).card = tail.card := by
      simp only [predecessorDemand, if_neg needs, Finset.union_empty, tail]
    rw [onlyTail]
    exact tailLe.trans (Nat.le_add_right _ _)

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

private def Wire.IsFixed : Wire → Prop
  | .fixed _ => True
  | .retained _ => False

private instance (w : Wire) : Decidable w.IsFixed := by
  cases w <;> simp only [Wire.IsFixed] <;> infer_instance

private def activeOperands (g : Gate) : Finset ℕ :=
  if g.1 = 0 ∨ g.1 = 1 then ∅
  else if g.1 = 3 ∨ g.1 = 4 then {g.2.1, g.2.2}
  else {g.2.1}

private def advanceEnv (env : ℕ → Wire) (g : Gate) : ℕ → Wire :=
  match reduceGate env g with
  | .inl a => push a env
  | .inr _ => grow env

private def deletionCharge (env : ℕ → Wire) (g : Gate) : ℕ :=
  match reduceGate env g with
  | .inl _ => 1
  | .inr _ => 0

private theorem advance_fixed_shift (env : ℕ → Wire) (g : Gate) (i : ℕ) :
    (advanceEnv env g (i+1)).IsFixed ↔ (env i).IsFixed := by
  cases step : reduceGate env g <;>
    cases old : env i <;> simp [advanceEnv, step, push, grow, old, Wire.shift, Wire.IsFixed]

private theorem fixed_operand_allowance (env : ℕ → Wire) (g : Gate) :
    ((activeOperands g).filter fun i => (env i).IsFixed).card ≤
      (if (advanceEnv env g 0).IsFixed then 1 else 0) + deletionCharge env g := by
  obtain ⟨op,i,j⟩ := g
  have pairCap : ({i,j} : Finset ℕ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  by_cases high : 5 ≤ op
  · simp only [activeOperands, show op ≠ 0 by omega, show op ≠ 1 by omega,
      show op ≠ 3 by omega, show op ≠ 4 by omega, or_self, if_false, Finset.filter_singleton]
    cases a : env i <;> simp [advanceEnv, deletionCharge, reduceGate, push, a, Wire.IsFixed,
      show op ≠ 0 by omega, show op ≠ 1 by omega, show op ≠ 2 by omega,
      show op ≠ 3 by omega, show op ≠ 4 by omega]
  · interval_cases op
    · simp [activeOperands]
    · simp [activeOperands]
    · rw [show activeOperands (2,i,j) = {i} by rfl, Finset.filter_singleton]
      cases a : env i <;> simp [advanceEnv, deletionCharge, reduceGate, push, grow, a, Wire.IsFixed]
    · rw [show activeOperands (3,i,j) = {i,j} by rfl,
        Finset.filter_insert, Finset.filter_singleton]
      cases a : env i with
      | fixed bit =>
        cases bit <;> cases b : env j <;> simp [advanceEnv, deletionCharge,
          reduceGate, push, a, b, Wire.IsFixed] <;> exact pairCap
      | retained _ =>
        cases b : env j with
        | fixed bit =>
          cases bit <;> simp [advanceEnv, deletionCharge, reduceGate,
            push, a, b, Wire.IsFixed]
        | retained _ =>
          simp [advanceEnv, deletionCharge, reduceGate, grow, push,
            a, b, Wire.IsFixed]
    · rw [show activeOperands (4,i,j) = {i,j} by rfl,
        Finset.filter_insert, Finset.filter_singleton]
      cases a : env i with
      | fixed bit =>
        cases bit <;> cases b : env j <;> simp [advanceEnv, deletionCharge,
          reduceGate, push, a, b, Wire.IsFixed] <;> exact pairCap
      | retained _ =>
        cases b : env j with
        | fixed bit =>
          cases bit <;> simp [advanceEnv, deletionCharge, reduceGate,
            push, a, b, Wire.IsFixed]
        | retained _ =>
          simp [advanceEnv, deletionCharge, reduceGate, grow, push,
            a, b, Wire.IsFixed]

private def backwardDemand (env : ℕ → Wire) (gs : List Gate) (demanded : Finset ℕ) :
    Finset ℕ :=
  match gs with
  | [] => demanded
  | g :: rest => predecessorDemand (backwardDemand (advanceEnv env g) rest demanded)
      (activeOperands g)

private theorem backwardDemand_fixed_count (env : ℕ → Wire) (gs : List Gate)
    (demanded : Finset ℕ) :
    ((backwardDemand env gs demanded).filter fun i => (env i).IsFixed).card ≤
      gs.length - (reduceCofactor env gs).1.length +
        (demanded.filter fun i => ((reduceCofactor env gs).2 i).IsFixed).card := by
  induction gs generalizing env with
  | nil =>
    simp only [backwardDemand, reduceCofactor, List.length_nil, Nat.sub_zero, Nat.zero_add]
    apply Finset.card_le_card
    intro i mem
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp mem)
  | cons g rest later =>
    have stepBound := fixed_predecessor_card_le
      (fun i => (env i).IsFixed) (fun i => (advanceEnv env g i).IsFixed)
      (backwardDemand (advanceEnv env g) rest demanded) (activeOperands g)
      (deletionCharge env g) (advance_fixed_shift env g) (fixed_operand_allowance env g)
    have restBound := later (advanceEnv env g)
    change ((predecessorDemand _ _).filter _).card ≤ _
    cases step : reduceGate env g with
    | inl a =>
      have room := reduceCofactor_budget (push a env) rest
      simp only [advanceEnv, deletionCharge, reduceCofactor, step, List.length_cons]
        at stepBound restBound ⊢
      omega
    | inr h =>
      simp only [advanceEnv, deletionCharge, reduceCofactor, step, List.length_cons, Nat.add_zero]
        at stepBound restBound ⊢
      omega

private theorem evalRegisters_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    evalRegisters (g :: gs) w = evalRegisters gs (gateValue g w :: w) := rfl

private theorem gateValue_active_agrees (g : Gate) (src tgt : List Bool)
    (agree : ∀ i ∈ activeOperands g, wireAt src i = wireAt tgt i) :
    gateValue g src = gateValue g tgt := by
  obtain ⟨op,i,j⟩ := g
  simp only [gateValue_eq, readOpcode]
  by_cases high : 5 ≤ op
  · simp only [show op ≠ 0 by omega, show op ≠ 1 by omega, show op ≠ 2 by omega,
      show op ≠ 3 by omega, show op ≠ 4 by omega, if_false]
    exact agree i (by simp [activeOperands, show op ≠ 0 by omega, show op ≠ 1 by omega,
      show op ≠ 3 by omega, show op ≠ 4 by omega])
  · interval_cases op
    · rfl
    · rfl
    · simpa using congrArg Bool.not (agree i (by simp [activeOperands]))
    · simp [agree i (by simp [activeOperands]), agree j (by simp [activeOperands])]
    · simp [agree i (by simp [activeOperands]), agree j (by simp [activeOperands])]

private theorem backwardDemand_agrees (env : ℕ → Wire) (gs : List Gate)
    (demanded : Finset ℕ) (src tgt : List Bool)
    (agree : ∀ i ∈ backwardDemand env gs demanded, wireAt src i = wireAt tgt i) :
    ∀ i ∈ demanded, wireAt (evalRegisters gs src) i = wireAt (evalRegisters gs tgt) i := by
  induction gs generalizing env src tgt with
  | nil => exact agree
  | cons g rest later =>
    rw [evalRegisters_cons, evalRegisters_cons]
    apply later (advanceEnv env g)
    intro i needs
    cases i with
    | zero =>
      simp only [read_zero]
      apply gateValue_active_agrees
      intro j present
      apply agree
      simpa only [backwardDemand, predecessorDemand, if_pos needs] using
        Finset.mem_union_right ((backwardDemand (advanceEnv env g) rest demanded).erase 0
          |>.image Nat.pred) present
    | succ i =>
      simp only [read_succ]
      apply agree
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr
        ⟨i+1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _, needs⟩, rfl⟩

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

/-- A cofactor requiring at least `q` gates leaves at most `s-q` pinned
inputs that can influence a function computed with at most `s` gates. -/
theorem gateBound_near_saturated_cofactor {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (small : gateBound f s) (tight : ¬ gateBound (cofactor split pin f) (q-1)) :
    ∃ needed : Finset (Fin k), needed.card ≤ s-q ∧
      ∀ a b : Fin n → Bool,
        (∀ j : Fin m, a (split.symm (.inr j)) = b (split.symm (.inr j))) →
        (∀ i ∈ needed, a (split.symm (.inl i)) = b (split.symm (.inl i))) →
        f a = f b := by
  obtain ⟨gs, budget, computes⟩ := small
  let env := initialWires split pin
  let r := reduceCofactor env gs
  have cofactorComputed (x : Fin m → Bool) :
      eval (expose r.1 (r.2 0)) (List.ofFn x) = cofactor split pin f x := by
    rw [expose_correct]
    have val := reduceCofactor_sound env gs (List.ofFn x)
      (List.ofFn (fun j => (split j).elim pin x)) (initialWires_correct split pin x) 0
    rw [wire_zero] at val
    exact val.trans (computes _)
  have exposedLength : q ≤ (expose r.1 (r.2 0)).length := by
    by_contra! short
    exact tight ⟨_, by omega, cofactorComputed⟩
  have enough : q ≤ r.1.length := by
    have cap := expose_budget r.1 (r.2 0)
    omega
  have live : ¬ (r.2 0).IsFixed := by
    cases out : r.2 0 with
    | fixed bit =>
      rw [out] at exposedLength
      simp [expose] at exposedLength
      omega
    | retained i => simp [Wire.IsFixed]
  let demanded := backwardDemand env gs {0}
  let fixedDemanded := demanded.filter fun j => (env j).IsFixed
  have fixedCap : fixedDemanded.card ≤ s-q := by
    have count := backwardDemand_fixed_count env gs {0}
    change fixedDemanded.card ≤ gs.length - r.1.length +
      (({0} : Finset ℕ).filter fun i => (r.2 i).IsFixed).card at count
    simp [Finset.filter_singleton, live] at count
    omega
  let addr (i : Fin k) : ℕ := (split.symm (.inl i)).val
  let needed := (Finset.univ : Finset (Fin k)).filter fun i => addr i ∈ demanded
  have addrInjective : Function.Injective addr := by
    intro i j same
    exact Sum.inl.inj (split.symm.injective (Fin.ext same))
  have fixedPin (i : Fin k) : (env (addr i)).IsFixed := by
    have inside : addr i < n := (split.symm (.inl i)).isLt
    have same : (⟨addr i, inside⟩ : Fin n) = split.symm (.inl i) := rfl
    simp [env, initialWires, inside, same, Wire.IsFixed]
  have fit : needed.image addr ⊆ fixedDemanded := by
    intro j member
    obtain ⟨i, mem, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).2, fixedPin i⟩
  refine ⟨needed, ?_, ?_⟩
  · have card := Finset.card_le_card fit
    rw [Finset.card_image_of_injective _ addrInjective] at card
    exact card.trans fixedCap
  · intro a b payloadAgree neededAgree
    have prior : ∀ j ∈ demanded, wireAt (List.ofFn a) j = wireAt (List.ofFn b) j := by
      intro j used
      simp only [wireAt_ofFn]
      by_cases valid : j < n
      · simp only [dif_pos valid]
        cases image : split ⟨j,valid⟩ with
        | inl i =>
          have same : split.symm (.inl i) = ⟨j,valid⟩ := by rw [← image]; simp
          have mem : i ∈ needed := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, by simpa only [addr, same] using used⟩
          simpa only [same] using neededAgree i mem
        | inr i =>
          have same : split.symm (.inr i) = ⟨j,valid⟩ := by rw [← image]; simp
          simpa only [same] using payloadAgree i
      · simp [valid]
    have val := backwardDemand_agrees env gs {0} (List.ofFn a) (List.ofFn b) prior 0 (by simp)
    rw [wire_zero, wire_zero] at val
    exact (computes a).symm.trans (val.trans (computes b))

end NativeNearSaturationProof

namespace NativeRobustRowWeightProof

open NativeNearSaturationProof

variable {Bit : Type} [Fintype Bit] [DecidableEq Bit]

/-- Two words agree on a prescribed set of coordinates. -/
def Agrees (sites : Finset Bit) (x y : Bit → Bool) : Prop :=
  ∀ i ∈ sites, x i = y i

/-- A Boolean function uses only the prescribed coordinates. -/
def DependsOn (sites : Finset Bit) (f : (Bit → Bool) → Bool) : Prop :=
  ∀ x y, Agrees sites x y → f x = f y

private abbrev Free (sites : Finset Bit) := ↥((Finset.univ : Finset Bit) \ sites)

/-- Every fiber of a Boolean function supported on a prescribed bit set has
size divisible by the number of assignments to the remaining bits. -/
theorem pow_dvd_fiber_card (sites : Finset Bit) (f : (Bit → Bool) → Bool)
    (uses : DependsOn sites f) (value : Bool) :
    (2 : ℕ) ^ (Fintype.card Bit - sites.card) ∣
      (Finset.univ.filter fun word => f word = value).card := by
  classical
  let join (left : ↥sites → Bool) (right : Free sites → Bool) (i : Bit) : Bool :=
    if fixed : i ∈ sites then left ⟨i,fixed⟩
    else right ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fixed⟩⟩
  let reduce (left : ↥sites → Bool) := f (join left (fun _ => false))
  let full := Finset.univ.filter fun word => f word = value
  let reducedFiber := Finset.univ.filter fun left => reduce left = value
  have split_left (left : ↥sites → Bool) (right : Free sites → Bool) (i : ↥sites) :
      join left right i.val = left i := by simp [join, i.property]
  have split_right (left : ↥sites → Bool) (right : Free sites → Bool) (i : Free sites) :
      join left right i.val = right i := by
    simp [join, (Finset.mem_sdiff.mp i.property).2]
  let drop (word : ↥full) : ↥reducedFiber × (Free sites → Bool) := by
    refine (⟨fun i => word.val i.val, ?_⟩, fun i => word.val i.val)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have agrees : Agrees sites (join (fun i => word.val i.val) (fun _ => false)) word.val := by
      intro i fixed
      simp [join, fixed]
    exact (uses _ _ agrees).trans (Finset.mem_filter.mp word.property).2
  let lift (word : ↥reducedFiber × (Free sites → Bool)) : ↥full := by
    refine ⟨join word.1.val word.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have agrees : Agrees sites (join word.1.val word.2) (join word.1.val (fun _ => false)) := by
      intro i fixed
      simp [join, fixed]
    exact (uses _ _ agrees).trans (Finset.mem_filter.mp word.1.property).2
  have restore (word : ↥full) : lift (drop word) = word := by
    apply Subtype.ext
    funext i
    by_cases fixed : i ∈ sites <;> simp [drop, lift, join, fixed]
  have project (word : ↥reducedFiber × (Free sites → Bool)) : drop (lift word) = word := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact split_left word.1.val word.2 i
    · funext i
      exact split_right word.1.val word.2 i
  let bij : ↥full ≃ ↥reducedFiber × (Free sites → Bool) := ⟨drop, lift, restore, project⟩
  have count := Fintype.card_congr bij
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at count
  exact ⟨reducedFiber.card, count.trans (Nat.mul_comm _ _)⟩

/-- All selector fibers of every payload row have a common divisibility
constraint when one cofactor consumes all but `s-q` gates. -/
theorem gateBound_selector_row_weight_dvd {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (small : gateBound f s) (tight : ¬ gateBound (cofactor split pin f) (q-1))
    (u : Fin m → Bool) (value : Bool) :
    (2 : ℕ) ^ (k-(s-q)) ∣
      ((Finset.univ : Finset (Fin k → Bool)).filter fun a => cofactor split a f u = value).card := by
  obtain ⟨sites, cap, uses⟩ := gateBound_near_saturated_cofactor positive split pin small tight
  have rowUses : DependsOn sites (fun a => cofactor split a f u) := by
    intro a b agree
    exact uses (fun i => (split i).elim a u) (fun i => (split i).elim b u)
      (by intro j; simp) (by intro i fixed; simpa using agree i fixed)
  have exactMultiple := pow_dvd_fiber_card sites (fun a => cofactor split a f u) rowUses value
  rw [Fintype.card_fin] at exactMultiple
  exact (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left cap k)).trans exactMultiple

/-- A partially prescribed selector row whose possible weights avoid the
required multiples rules out the gate budget. All other rows are free. -/
theorem not_gateBound_of_robust_row_weight {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (tight : ¬ gateBound (cofactor split pin f) (q-1))
    (u : Fin m → Bool) (pattern : (Fin k → Bool) → Bool)
    (ambiguous : Finset (Fin k → Bool))
    (prescribed : ∀ a, a ∉ ambiguous → cofactor split a f u = pattern a)
    (separated : ∀ w, (2 : ℕ) ^ (k-(s-q)) ∣ w →
      w + ambiguous.card < (Finset.univ.filter fun a => pattern a = true).card ∨
      (Finset.univ.filter fun a => pattern a = true).card + ambiguous.card < w) :
    ¬ gateBound f s := by
  intro small
  let actual := Finset.univ.filter fun a => cofactor split a f u = true
  let ideal := Finset.univ.filter fun a => pattern a = true
  have intoIdeal : actual ⊆ ideal ∪ ambiguous := by
    intro a mem
    by_cases mayChange : a ∈ ambiguous
    · exact Finset.mem_union_right _ mayChange
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (prescribed a mayChange).symm.trans (Finset.mem_filter.mp mem).2⟩
  have intoActual : ideal ⊆ actual ∪ ambiguous := by
    intro a mem
    by_cases mayChange : a ∈ ambiguous
    · exact Finset.mem_union_right _ mayChange
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (prescribed a mayChange).trans (Finset.mem_filter.mp mem).2⟩
  have actualLe := (Finset.card_le_card intoIdeal).trans (Finset.card_union_le _ _)
  have idealLe := (Finset.card_le_card intoActual).trans (Finset.card_union_le _ _)
  have alternative := separated actual.card
    (gateBound_selector_row_weight_dvd positive split pin small tight u true)
  change actual.card + ambiguous.card < ideal.card ∨ ideal.card + ambiguous.card < actual.card at alternative
  omega

private theorem away_from_multiples {d w slack : ℕ}
    (above : slack < w % d) (below : slack < d - w % d) :
    ∀ count, d ∣ count → count+slack < w ∨ w+slack < count := by
  intro count multiple
  obtain ⟨index,rfl⟩ := multiple
  have split := Nat.mod_add_div w d
  by_cases before : index ≤ w/d
  · left
    have bound := Nat.mul_le_mul_left d before
    omega
  · right
    have next : w/d+1 ≤ index := by omega
    have bound := Nat.mul_le_mul_left d next
    rw [Nat.mul_succ] at bound
    omega

/-- It suffices for the known row's weight modulo the selector divisor to
be farther than the number of unspecified entries from both endpoints. -/
theorem not_gateBound_of_row_weight_remainder {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (tight : ¬ gateBound (cofactor split pin f) (q-1))
    (u : Fin m → Bool) (pattern : (Fin k → Bool) → Bool)
    (ambiguous : Finset (Fin k → Bool))
    (prescribed : ∀ a, a ∉ ambiguous → cofactor split a f u = pattern a)
    (above : ambiguous.card <
      (Finset.univ.filter fun a => pattern a = true).card % (2 : ℕ) ^ (k-(s-q)))
    (below : ambiguous.card <
      (2 : ℕ) ^ (k-(s-q)) - (Finset.univ.filter fun a => pattern a = true).card %
        (2 : ℕ) ^ (k-(s-q))) : ¬ gateBound f s :=
  not_gateBound_of_robust_row_weight positive split pin tight u pattern ambiguous
    prescribed (away_from_multiples above below)

end NativeRobustRowWeightProof

theorem solution {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (tight : ¬ gateBound (cofactor split pin f) (q-1))
    (u : Fin m → Bool) (pattern : (Fin k → Bool) → Bool)
    (ambiguous : Finset (Fin k → Bool))
    (prescribed : ∀ a, a ∉ ambiguous → cofactor split a f u = pattern a)
    (above : ambiguous.card <
      (Finset.univ.filter fun a => pattern a = true).card % (2 : ℕ) ^ (k-(s-q)))
    (below : ambiguous.card <
      (2 : ℕ) ^ (k-(s-q)) - (Finset.univ.filter fun a => pattern a = true).card %
        (2 : ℕ) ^ (k-(s-q))) : ¬ gateBound f s := by
  exact NativeRobustRowWeightProof.not_gateBound_of_row_weight_remainder positive split pin tight u pattern ambiguous prescribed above below
