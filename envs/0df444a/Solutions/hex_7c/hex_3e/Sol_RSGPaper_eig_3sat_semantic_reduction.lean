-- Prove2me | solution 1 for RSGPaper.eig_3sat_semantic_reduction
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T00:13:55.989238+00:00
-- url     : https://prove2.me/submissions/f155db7a-3ea6-46cc-b8e9-461ce22596b9

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift

-- Solutions.Work_EIGIncidence
section

set_option autoImplicit false

namespace RSGPaper.EIGIncidence

open RSGRecognition

def incidence {q v : ℕ} (F : Formula) (code : ℕ → Fin v) (padding : Fin v)
    (row : Fin q) (x : Fin v) (sign : Bool) : Bool :=
  match F[row.val]? with
  | none => decide (x = padding)
  | some clause => decide (∃ i : Fin 3, code (clause i).1 = x ∧ (clause i).2 = sign)

def Accepted {q v : ℕ} (data : Fin q → Fin v → Bool → Bool) : Prop :=
  ∃ assignment : Fin v → Bool, ∀ row, ∃ x sign, data row x sign = true ∧ assignment x = sign

/-- Padding rows contain both signs of one variable. Actual rows record the literal incidence. -/
theorem incidence_accepted_iff {q v : ℕ} (F : Formula) (code : ℕ → Fin v)
    (decode : Fin v → ℕ) (padding : Fin v) (enough : F.length ≤ q)
    (inverse : ∀ clause ∈ F, ∀ i : Fin 3, decode (code (clause i).1) = (clause i).1) :
    Accepted (incidence (q := q) F code padding) ↔ Satisfiable F := by
  constructor
  · rintro ⟨assignment, allRows⟩
    refine ⟨assignment ∘ code, ?_⟩
    intro clause member
    obtain ⟨j, hj, atRow⟩ := List.mem_iff_getElem.mp member
    let row : Fin q := ⟨j, hj.trans_le enough⟩
    obtain ⟨x, sign, lit, satisfied⟩ := allRows row
    have rowValue : F[row.val]? = some clause := by
      change F[j]? = some clause
      rw [List.getElem?_eq_getElem hj, atRow]
    rw [incidence, rowValue] at lit
    obtain ⟨i, codeEq, signEq⟩ := of_decide_eq_true lit
    exact ⟨i, (congrArg assignment codeEq).trans (satisfied.trans signEq.symm)⟩
  · rintro ⟨assignment, allClauses⟩
    refine ⟨assignment ∘ decode, ?_⟩
    intro row
    by_cases actual : row.val < F.length
    · let clause : Clause := F[row.val]
      have member : clause ∈ F := List.getElem_mem actual
      obtain ⟨i, hit⟩ := allClauses clause member
      refine ⟨code (clause i).1, (clause i).2, ?_, ?_⟩
      · rw [incidence, List.getElem?_eq_getElem actual]
        exact decide_eq_true ⟨i, rfl, rfl⟩
      · change assignment (decode (code (clause i).1)) = _
        rwa [inverse clause member i]
    · refine ⟨padding, assignment (decode padding), ?_, rfl⟩
      rw [incidence, List.getElem?_eq_none (Nat.le_of_not_gt actual)]
      simp

def before {n : ℕ} (seen : Fin n → Bool) (i : Fin n) : Bool :=
  if positive : 0 < i.val then seen ⟨i.val - 1, by omega⟩ else false

def summarize {n : ℕ} (hit : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => summarize hit m || (if h : m < n then hit ⟨m, h⟩ else false)

theorem summarize_true {n : ℕ} (hit : Fin n → Bool) (count : ℕ) :
    summarize hit count = true ↔ ∃ i : Fin n, i.val < count ∧ hit i = true := by
  induction count with
  | zero => simp [summarize]
  | succ m ih =>
    rw [summarize, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, bound, on⟩ | atLast)
      · exact ⟨i, by omega, on⟩
      · by_cases bound : m < n
        · exact ⟨⟨m, bound⟩, Nat.lt_succ_self m, by simpa [bound] using atLast⟩
        · simp [bound] at atLast
    · rintro ⟨i, bound, on⟩
      by_cases earlier : i.val < m
      · exact Or.inl ⟨i, earlier, on⟩
      · have eq : i.val = m := by omega
        subst m
        exact Or.inr (by simpa [i.isLt] using on)

theorem prefix_step {n : ℕ} (hit : Fin n → Bool) (i : Fin n) :
    summarize hit (i.val + 1) = (before (fun j => summarize hit (j.val + 1)) i || hit i) := by
  rcases i with ⟨m, bound⟩
  cases m <;> simp [summarize, before, bound]

theorem prefix_unique {n : ℕ} (hit seen : Fin n → Bool)
    (step : ∀ i, seen i = (before seen i || hit i)) (i : Fin n) :
    seen i = summarize hit (i.val + 1) := by
  obtain ⟨m, bound⟩ := i
  induction m with
  | zero =>
    rw [step ⟨0, bound⟩]
    simp [before, summarize, bound]
  | succ m ih =>
    rw [step ⟨m + 1, bound⟩]
    have earlier : m < n := by omega
    have previous := ih earlier
    simp [before, summarize, bound, previous]

/-- Local prefix constraints implement an OR across the literal incidence row. -/
theorem prefix_certificate {n : ℕ} (hit : Fin (n + 1) → Bool) :
    (∃ seen : Fin (n + 1) → Bool,
      (∀ i, seen i = (before seen i || hit i)) ∧ seen (Fin.last n) = true) ↔ ∃ i, hit i = true := by
  constructor
  · rintro ⟨seen, step, halt⟩
    rw [prefix_unique hit seen step, summarize_true] at halt
    obtain ⟨i, _, on⟩ := halt
    exact ⟨i, on⟩
  · rintro ⟨i, on⟩
    refine ⟨fun j => summarize hit (j.val + 1), prefix_step hit, (summarize_true _ _).mpr ?_⟩
    exact ⟨i, i.isLt, on⟩

end RSGPaper.EIGIncidence

end

-- Solutions.Work_EIGFormulaData
section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaData

open RSGRecognition

def width (n : ℕ) : ℕ := n.log2 + 1

theorem width_enough (n : ℕ) : n < 2 ^ width n := Nat.lt_log2_self

theorem width_bound (n : ℕ) : 2 ^ width n ≤ 2 * (n + 1) := by
  by_cases zero : n = 0
  · subst n
    decide
  · have smaller := Nat.log2_self_le zero
    rw [width, pow_succ]
    omega

def occurrences (F : Formula) : List ℕ := F.flatMap fun clause => (List.ofFn clause).map Prod.fst

theorem variable_member (F : Formula) (clause : Clause) (member : clause ∈ F) (i : Fin 3) :
    (clause i).1 ∈ occurrences F := by
  apply List.mem_flatMap.mpr
  refine ⟨clause, member, List.mem_map.mpr ⟨clause i, ?_, rfl⟩⟩
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

@[simp] theorem occurrences_length (F : Formula) : (occurrences F).length = 3 * F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp [occurrences, Nat.mul_succ]
    omega

def variableBits (F : Formula) : ℕ := width (occurrences F).length
def rowBits (F : Formula) : ℕ := width F.length

def encode (F : Formula) (x : ℕ) : Fin (2 ^ variableBits F) :=
  ⟨(occurrences F).idxOf x, List.idxOf_le_length.trans_lt (width_enough (occurrences F).length)⟩

def decode (F : Formula) (i : Fin (2 ^ variableBits F)) : ℕ := (occurrences F)[i.val]?.getD 0

theorem decode_encode (F : Formula) (clause : Clause) (member : clause ∈ F) (i : Fin 3) :
    decode F (encode F (clause i).1) = (clause i).1 := by
  have bound := List.idxOf_lt_length_iff.mpr (variable_member F clause member i)
  change ((occurrences F)[(occurrences F).idxOf (clause i).1]?).getD 0 = _
  rw [List.getElem?_eq_getElem bound, List.getElem_idxOf bound]
  rfl

def padding (F : Formula) : Fin (2 ^ variableBits F) := ⟨0, Nat.two_pow_pos _⟩

def data (F : Formula) : Fin (2 ^ rowBits F) → Fin (2 ^ variableBits F) → Bool → Bool :=
  EIGIncidence.incidence F (encode F) (padding F)

theorem data_correct (F : Formula) : EIGIncidence.Accepted (data F) ↔ Satisfiable F :=
  EIGIncidence.incidence_accepted_iff F (encode F) (decode F) (padding F) (width_enough F.length).le
    (decode_encode F)

theorem positions_exponent_bound (F : Formula) :
    2 ^ ((variableBits F + 1) + rowBits F) ≤ 8 * (3 * F.length + 1) * (F.length + 1) := by
  have v := width_bound (occurrences F).length
  have r := width_bound F.length
  rw [occurrences_length] at v
  have v' : 2 ^ variableBits F ≤ 2 * (3 * F.length + 1) := by simpa [variableBits] using v
  rw [pow_add, pow_succ]
  have doubled : 2 ^ variableBits F * 2 ≤ (2 * (3 * F.length + 1)) * 2 :=
    Nat.mul_le_mul_right 2 v'
  calc
    _ ≤ ((2 * (3 * F.length + 1)) * 2) * (2 * (F.length + 1)) := Nat.mul_le_mul doubled r
    _ = _ := by ring

end RSGPaper.EIGFormulaData

end

-- Solutions.Work_EIGAmbientLabel
section

set_option autoImplicit false

namespace RSGPaper.EIGAmbientLabel

abbrev Bit := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bit

private theorem bit_add_self (x : Bit) : x + x = 0 := by
  revert x
  decide

private theorem bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 :=
  funext fun i => bit_add_self (x i)

def twiceBit : Bit →+ ZMod 4 where
  toFun b := if b = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

def parity : ZMod 4 →+ Bit where
  toFun y := (y.val : Bit)
  map_zero' := rfl
  map_add' := by decide

@[simp] theorem parity_twiceBit (b : Bit) : parity (twiceBit b) = 0 := by
  revert b
  decide

theorem add_self_y (y : ZMod 4) : y + y = twiceBit (parity y) := by
  revert y
  decide

theorem twiceBit_add_self (b : Bit) : twiceBit b + twiceBit b = 0 := by
  rw [← map_add, bit_add_self, map_zero]

theorem twiceBit_injective : Function.Injective twiceBit := by decide

/-- Only additivity in the two arguments is used by the label group. -/
structure Bilinear (W Z : Type) [AddCommGroup W] [AddCommGroup Z] where
  value : W → W → Z
  add_left : ∀ x y z, value (x + y) z = value x z + value y z
  add_right : ∀ x y z, value x (y + z) = value x y + value x z

@[simp] theorem Bilinear.zero_left {W Z : Type} [AddCommGroup W] [AddCommGroup Z]
    (B : Bilinear W Z) (x : W) : B.value 0 x = 0 := by
  have h := B.add_left 0 0 x
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem Bilinear.zero_right {W Z : Type} [AddCommGroup W] [AddCommGroup Z]
    (B : Bilinear W Z) (x : W) : B.value x 0 = 0 := by
  have h := B.add_right x 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

structure Rule (w z : ℕ) where
  flags : Bilinear (Bits w) (Bits z)
  output : Bilinear (Bits w) Bit

@[ext] structure Label {w z : ℕ} (rule : Rule w z) (taps : ℕ) where
  bits : Bits w
  tap : Bits taps
  y : ZMod 4
  flags : Bits z

variable {w z d : ℕ} {R : Rule w z}

private def product (a b : Label R d) : Label R d :=
  ⟨a.bits + b.bits, a.tap + b.tap, a.y + b.y + twiceBit (R.output.value a.bits b.bits),
    a.flags + b.flags + R.flags.value a.bits b.bits⟩

private def identity : Label R d := ⟨0, 0, 0, 0⟩

private def inverse (a : Label R d) : Label R d :=
  ⟨a.bits, a.tap, -a.y - twiceBit (R.output.value a.bits a.bits),
    a.flags + R.flags.value a.bits a.bits⟩

instance : Group (Label R d) where
  mul := product
  one := identity
  inv := inverse
  mul_assoc a b c := by
    apply Label.ext
    · exact add_assoc a.bits b.bits c.bits
    · exact add_assoc a.tap b.tap c.tap
    · change (a.y + b.y + twiceBit (R.output.value a.bits b.bits)) + c.y +
          twiceBit (R.output.value (a.bits + b.bits) c.bits) =
        a.y + (b.y + c.y + twiceBit (R.output.value b.bits c.bits)) +
          twiceBit (R.output.value a.bits (b.bits + c.bits))
      rw [R.output.add_left, R.output.add_right, map_add, map_add]
      abel
    · change (a.flags + b.flags + R.flags.value a.bits b.bits) + c.flags +
          R.flags.value (a.bits + b.bits) c.bits =
        a.flags + (b.flags + c.flags + R.flags.value b.bits c.bits) +
          R.flags.value a.bits (b.bits + c.bits)
      rw [R.flags.add_left, R.flags.add_right]
      abel
  one_mul a := by
    apply Label.ext
    · exact zero_add a.bits
    · exact zero_add a.tap
    · change 0 + a.y + twiceBit (R.output.value 0 a.bits) = a.y
      simp
    · change 0 + a.flags + R.flags.value 0 a.bits = a.flags
      simp
  mul_one a := by
    apply Label.ext
    · exact add_zero a.bits
    · exact add_zero a.tap
    · change a.y + 0 + twiceBit (R.output.value a.bits 0) = a.y
      simp
    · change a.flags + 0 + R.flags.value a.bits 0 = a.flags
      simp
  inv_mul_cancel a := by
    apply Label.ext
    · exact bits_add_self _
    · exact bits_add_self _
    · change -a.y - twiceBit (R.output.value a.bits a.bits) + a.y +
        twiceBit (R.output.value a.bits a.bits) = 0
      abel
    · change a.flags + R.flags.value a.bits a.bits + a.flags + R.flags.value a.bits a.bits = 0
      calc
        _ = (a.flags + a.flags) + (R.flags.value a.bits a.bits + R.flags.value a.bits a.bits) := by abel
        _ = 0 := by simp only [bits_add_self, add_zero]

@[simp] theorem mul_bits (a b : Label R d) : (a * b).bits = a.bits + b.bits := rfl
@[simp] theorem mul_tap (a b : Label R d) : (a * b).tap = a.tap + b.tap := rfl
@[simp] theorem mul_y (a b : Label R d) :
    (a * b).y = a.y + b.y + twiceBit (R.output.value a.bits b.bits) := rfl
@[simp] theorem mul_flags (a b : Label R d) :
    (a * b).flags = a.flags + b.flags + R.flags.value a.bits b.bits := rfl

@[simp] theorem mul_parity (a b : Label R d) :
    parity (a * b).y = parity a.y + parity b.y := by simp

def central (tap : Bits d) (y : ZMod 4) (flags : Bits z) : Label R d := ⟨0, tap, y, flags⟩

theorem central_commutes (a b : Label R d) (h : a.bits = 0) : Commute a b := by
  change a * b = b * a
  apply Label.ext <;> simp [h, add_comm]

theorem square_eq (a : Label R d) : a ^ 2 =
    central 0 (twiceBit (parity a.y + R.output.value a.bits a.bits)) (R.flags.value a.bits a.bits) := by
  rw [pow_two]
  apply Label.ext
  · exact bits_add_self _
  · exact bits_add_self _
  · simp only [mul_y, central, add_self_y, map_add]
  · simp [central, bits_add_self]

/-- Multiplying the two labels at a position uses the common form values and adds their tap fields. -/
theorem two_half_product (a b : Label R d) (wEqual : b.bits = a.bits)
    (yEqual : b.y = a.y) (zEqual : b.flags = a.flags) :
    a * b = central (a.tap + b.tap)
      (twiceBit (parity a.y + R.output.value a.bits a.bits)) (R.flags.value a.bits a.bits) := by
  apply Label.ext
  · simp only [mul_bits, wEqual, central, bits_add_self]
  · rfl
  · simp only [mul_y, wEqual, yEqual, central, add_self_y, map_add]
  · simp only [mul_flags, wEqual, zEqual, central, bits_add_self, zero_add]

/-- The half-swap correction shifts the parity equation and leaves the other tests unchanged. -/
theorem corrected_half_product (a b : Label R d) (wEqual : b.bits = a.bits)
    (yEqual : b.y = a.y) (zEqual : b.flags = a.flags) (syndrome : Bit) :
    (central 0 (twiceBit syndrome) 0 : Label R d) * (a * b) =
      central (a.tap + b.tap)
        (twiceBit (syndrome + (parity a.y + R.output.value a.bits a.bits)))
        (R.flags.value a.bits a.bits) := by
  rw [two_half_product a b wEqual yEqual zEqual]
  apply Label.ext
  · simp [central]
  · simp [central]
  · simp [central, map_add]
  · simp [central]

theorem corrected_half_product_eq_one (a b : Label R d) (wEqual : b.bits = a.bits)
    (yEqual : b.y = a.y) (zEqual : b.flags = a.flags) (syndrome : Bit) :
    (central 0 (twiceBit syndrome) 0 : Label R d) * (a * b) = 1 ↔
      a.tap + b.tap = 0 ∧
        syndrome + (parity a.y + R.output.value a.bits a.bits) = 0 ∧ R.flags.value a.bits a.bits = 0 := by
  rw [corrected_half_product a b wEqual yEqual zEqual]
  constructor
  · intro h
    have taps : a.tap + b.tap = 0 := congrArg Label.tap h
    have y : twiceBit (syndrome + (parity a.y + R.output.value a.bits a.bits)) = 0 := congrArg Label.y h
    have flag : R.flags.value a.bits a.bits = 0 := congrArg Label.flags h
    refine ⟨taps, twiceBit_injective ?_, flag⟩
    rwa [map_zero]
  · rintro ⟨taps, parityCondition, flag⟩
    apply Label.ext
    · rfl
    · exact taps
    · change twiceBit (syndrome + (parity a.y + R.output.value a.bits a.bits)) = 0
      rw [parityCondition, map_zero]
    · exact flag

theorem fourth_eq_one (a : Label R d) : a ^ 4 = 1 := by
  let t := parity a.y + R.output.value a.bits a.bits
  let flag := R.flags.value a.bits a.bits
  let c : Label R d := central 0 (twiceBit t) flag
  calc
    a ^ 4 = (a ^ 2) ^ 2 := pow_mul a 2 2
    _ = c ^ 2 := congrArg (fun b : Label R d => b ^ 2) (square_eq a)
    _ = 1 := by
      rw [pow_two]
      apply Label.ext
      · exact bits_add_self _
      · exact bits_add_self _
      · change twiceBit t + twiceBit t + twiceBit (R.output.value 0 0) = 0
        simp [twiceBit_add_self]
      · change flag + flag + R.flags.value 0 0 = 0
        simp [bits_add_self]

end RSGPaper.EIGAmbientLabel

end

-- Solutions.Work_EIGOrderedClosure
section

set_option autoImplicit false

namespace RSGPaper.EIGOrderedClosure

/-- A permutation belongs to the ordered-pair closure when the image of every ordered pair
can be realized by one permutation of the original group. -/
def closure {X : Type} (A : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm X) where
  carrier := {f | ∀ x y, ∃ a ∈ A, a x = f x ∧ a y = f y}
  one_mem' := fun x y => ⟨1, A.one_mem, rfl, rfl⟩
  mul_mem' {f g} hf hg := by
    intro x y
    obtain ⟨a, ha, ax, ay⟩ := hg x y
    obtain ⟨b, hb, bx, by'⟩ := hf (g x) (g y)
    exact ⟨b * a, A.mul_mem hb ha,
      (congrArg b ax).trans bx, (congrArg b ay).trans by'⟩
  inv_mem' {f} hf := by
    intro x y
    obtain ⟨a, ha, ax, ay⟩ := hf (f.symm x) (f.symm y)
    refine ⟨a⁻¹, A.inv_mem ha, ?_, ?_⟩
    · change a.symm x = f.symm x
      exact a.symm_apply_eq.mpr (ax.trans (f.apply_symm_apply x)).symm
    · change a.symm y = f.symm y
      exact a.symm_apply_eq.mpr (ay.trans (f.apply_symm_apply y)).symm

theorem le_closure {X : Type} (A : Subgroup (Equiv.Perm X)) : A ≤ closure A :=
  fun f member x y => ⟨f, member, rfl, rfl⟩

def leftAt {I L : Type} [Group L] (a : I → L) : Equiv.Perm (I × L) where
  toFun x := (x.1, a x.1 * x.2)
  invFun x := (x.1, (a x.1)⁻¹ * x.2)
  left_inv x := Prod.ext rfl (by simp [← mul_assoc])
  right_inv x := Prod.ext rfl (by simp [← mul_assoc])

@[simp] theorem leftAt_apply {I L : Type} [Group L] (a : I → L) (x : I × L) :
    leftAt a x = (x.1, a x.1 * x.2) := rfl

/-- Pairwise restrictions characterize a subgroup of label tuples. -/
def PairClosed {I L : Type} [Group L] (P : Subgroup (I → L)) : Prop :=
  ∀ w : I → L, (∀ i j, ∃ p ∈ P, p i = w i ∧ p j = w j) → w ∈ P

theorem pairClosed_of_pair_tests {I L : Type} [Group L] (P : Subgroup (I → L))
    (test : I → I → L → L → Prop)
    (membership : ∀ w : I → L, w ∈ P ↔ ∀ i j, test i j (w i) (w j)) : PairClosed P := by
  intro w localWitness
  apply (membership w).mpr
  intro i j
  obtain ⟨p, allowed, left, right⟩ := localWitness i j
  have h := (membership p).mp allowed i j
  rwa [left, right] at h

def TranslatesPositions {I L : Type} [Group I] (A : Subgroup (Equiv.Perm (I × L))) : Prop :=
  ∀ f ∈ A, ∃ d : I, ∀ x : I × L, (f x).1 = d * x.1

def IsPositionKernel {I L : Type} [Group L]
    (A : Subgroup (Equiv.Perm (I × L))) (P : Subgroup (I → L)) : Prop :=
  (∀ g ∈ A, (∀ x : I × L, (g x).1 = x.1) → ∃ p ∈ P, g = leftAt p) ∧
    (∀ p ∈ P, leftAt p ∈ A)

/-- If the position action consists of regular translations and the position kernel is
given by pairwise constraints, the action is closed on ordered pairs. -/
theorem closed_of_pairClosed_kernel {I L : Type} [Group I] [Group L]
    (A : Subgroup (Equiv.Perm (I × L))) (P : Subgroup (I → L))
    (translations : TranslatesPositions A) (kernel : IsPositionKernel A P) (pair : PairClosed P) :
    closure A = A := by
  apply le_antisymm _ (le_closure A)
  intro f inClosure
  let origin : I × L := (1, 1)
  have matchPair (x y : I × L) :
      ∃ a ∈ A, a x = f x ∧ a y = f y := inClosure x y
  have fShift (x : I × L) : (f x).1 = (f origin).1 * x.1 := by
    obtain ⟨b, hb, start, end_⟩ := matchPair origin x
    obtain ⟨d, moves⟩ := translations b hb
    have dAtOrigin : (f origin).1 = d := by
      rw [← start, moves]
      simp [origin]
    rw [← end_, moves, dAtOrigin]
  obtain ⟨a, inA, atOrigin, _⟩ := matchPair origin origin
  obtain ⟨d, movesA⟩ := translations a inA
  let g := a⁻¹ * f
  have inClosed : g ∈ closure A :=
    (closure A).mul_mem ((closure A).inv_mem (le_closure A inA)) inClosure
  have dSame : (f origin).1 = d := by
    rw [← atOrigin, movesA]
    simp [origin]
  have posFixed (x : I × L) : (g x).1 = x.1 := by
    apply mul_left_cancel (a := d)
    have fg : a (g x) = f x := by
      change a (a.symm (f x)) = f x
      exact a.apply_symm_apply _
    have positions := congrArg Prod.fst fg
    rw [movesA, fShift, dSame] at positions
    exact positions
  have realize (x y : I × L) :
      ∃ p ∈ P, leftAt p x = g x ∧ leftAt p y = g y := by
    obtain ⟨b, member, atX, atY⟩ :=
      (show ∀ x y, ∃ b ∈ A, b x = g x ∧ b y = g y from inClosed) x y
    obtain ⟨d', move⟩ := translations b member
    have h : d' * x.1 = 1 * x.1 := by
      rw [one_mul, ← move, atX, posFixed]
    have idShift : d' = 1 := mul_right_cancel h
    have fixesAll (z : I × L) : (b z).1 = z.1 := by rw [move, idShift, one_mul]
    obtain ⟨p, inP, rfl⟩ := kernel.1 b member fixesAll
    exact ⟨p, inP, atX, atY⟩
  let w (i : I) : L := (g (i, 1)).2
  have membership : w ∈ P := pair w (fun i j => by
    obtain ⟨p, inP, x, y⟩ := realize (i, 1) (j, 1)
    refine ⟨p, inP, ?_, ?_⟩
    · simpa [w] using congrArg Prod.snd x
    · simpa [w] using congrArg Prod.snd y)
  have gEq : g = leftAt w := by
    apply Equiv.ext
    rintro ⟨i, l⟩
    obtain ⟨p, _, x, y⟩ := realize (i, 1) (i, l)
    have localEq : p i = w i := by simpa [w] using congrArg Prod.snd x
    rw [← y, leftAt_apply, leftAt_apply, localEq]
  have gMember : g ∈ A := by
    rw [gEq]
    exact kernel.2 w membership
  have both := A.mul_mem inA gMember
  change a * (a⁻¹ * f) ∈ A at both
  simpa [← mul_assoc] using both

/-- Translations across positions and surjective local kernel projections give a transitive action. -/
theorem transitive_of_positions_and_projections {I L : Type} [Group L]
    (A : Subgroup (Equiv.Perm (I × L))) (P : Subgroup (I → L))
    (positions : ∀ x y : I × L, ∃ a ∈ A, (a x).1 = y.1)
    (localAction : ∀ p ∈ P, leftAt p ∈ A)
    (surjects : ∀ (i : I) (c : L), ∃ p ∈ P, p i = c) :
    ∀ x y : I × L, ∃ a ∈ A, a x = y := by
  intro x y
  obtain ⟨a, inA, base⟩ := positions x y
  obtain ⟨p, inP, label⟩ := surjects (a x).1 (y.2 * ((a x).2)⁻¹)
  refine ⟨leftAt p * a, A.mul_mem (localAction p inP) inA, ?_⟩
  change leftAt p (a x) = y
  exact Prod.ext base (by change p (a x).1 * (a x).2 = y.2; rw [label]; simp)

def twistedSwap {X : Type} (f : Equiv.Perm X) : Equiv.Perm (X × X) where
  toFun p := (f p.2, f.symm p.1)
  invFun p := (f p.2, f.symm p.1)
  left_inv p := Prod.ext (f.apply_symm_apply p.1) (f.symm_apply_apply p.2)
  right_inv p := Prod.ext (f.apply_symm_apply p.1) (f.symm_apply_apply p.2)

theorem twistedSwap_square {X : Type} (f : Equiv.Perm X) : twistedSwap f * twistedSwap f = 1 :=
  Equiv.ext fun p => (twistedSwap f).left_inv p

theorem twistedSwap_exchanges {X : Type} (f : Equiv.Perm X) {a b : X × X}
    (first : f b.2 = a.1) (second : f a.2 = b.1) :
    twistedSwap f a = b ∧ twistedSwap f b = a :=
  ⟨Prod.ext second (f.symm_apply_eq.mpr first.symm), Prod.ext first (f.symm_apply_eq.mpr second.symm)⟩

end RSGPaper.EIGOrderedClosure

end

-- Solutions.Work_EIGSyndrome
section

set_option autoImplicit false

namespace RSGPaper.EIGSyndrome

open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Pair := Bit × Bit
abbrev Position (k : ℕ) := Fin k → Pair
abbrev Corner (k : ℕ) := Fin k → Bool
abbrev Array (k : ℕ) := Position k → Bit

theorem bit_add_self (x : Bit) : x + x = 0 := by revert x; decide

def mark (second : Bool) : Pair := if second then (0, 1) else (1, 0)

theorem mark_injective : Function.Injective mark := by
  intro a b h
  cases a <;> cases b <;> simp_all [mark]

theorem mark_ne_zero (b : Bool) : mark b ≠ 0 := by
  revert b
  decide

def cornerPosition {k : ℕ} (c : Corner k) : Position k := fun j => mark (c j)

theorem cornerPosition_injective {k : ℕ} : Function.Injective (cornerPosition (k := k)) := by
  intro a b equal
  funext j
  exact mark_injective (congrFun equal j)

def direction {k : ℕ} (i : Fin k) (second : Bool) : Position k :=
  fun j => if j = i then mark second else 0

def chosenBit (second : Bool) (entry : Pair) : Bit := if second then entry.2 else entry.1

theorem chosenBit_mark (b c : Bool) : chosenBit b (mark c) = if b = c then 1 else 0 := by
  revert b c
  decide

def weight {k : ℕ} (c : Corner k) (p : Position k) : Bit := ∏ j, chosenBit (c j) (p j)

theorem weight_zero_pair {k : ℕ} (c : Corner k) (p : Position k) (j : Fin k) (zero : p j = 0) :
    weight c p = 0 := by
  unfold weight
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [zero]
  cases c j <;> rfl

theorem weight_corner {k : ℕ} (c d : Corner k) :
    weight c (cornerPosition d) = if c = d then 1 else 0 := by
  classical
  by_cases equal : c = d
  · subst d
    simp [weight, cornerPosition, chosenBit_mark]
  · rw [if_neg equal]
    have differs : ∃ j : Fin k, c j ≠ d j := by
      by_contra! same
      exact equal (funext same)
    obtain ⟨j, different⟩ := differs
    unfold weight
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [cornerPosition, chosenBit_mark, different]

def project (k : ℕ) : Array k →ₗ[Bit] (Corner k → Bit) where
  toFun f c := ∑ p, f p * weight c p
  map_add' f g := by
    funext c
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' b f := by
    funext c
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem project_apply {k : ℕ} (f : Array k) (c : Corner k) :
    project k f c = ∑ p, f p * weight c p := rfl

/-- For arrays vanishing away from the corners and zero-pair positions, the projection
reads the actual coefficient at a corner. -/
theorem project_reads_corner {k : ℕ} (f : Array k)
    (vanishes : ∀ p, (∀ j, p j ≠ 0) → (¬ ∃ c, p = cornerPosition c) → f p = 0)
    (c : Corner k) : project k f c = f (cornerPosition c) := by
  classical
  rw [project_apply, Finset.sum_eq_single (cornerPosition c)]
  · simp [weight_corner]
  · intro p _ different
    by_cases zero : ∃ j, p j = 0
    · obtain ⟨j, h⟩ := zero
      rw [weight_zero_pair c p j h, mul_zero]
    · by_cases corner : ∃ d, p = cornerPosition d
      · obtain ⟨d, rfl⟩ := corner
        have unequal : c ≠ d := fun same => different (congrArg cornerPosition same.symm)
        rw [weight_corner, if_neg unequal, mul_zero]
      · rw [vanishes p (fun j h => zero ⟨j, h⟩) corner, zero_mul]
  · simp

def shift {k : ℕ} (a : Position k) : Array k →ₗ[Bit] Array k where
  toFun f p := f (p + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def difference {k : ℕ} (a : Position k) : Array k →ₗ[Bit] Array k :=
  LinearMap.id + shift a

@[simp] theorem shift_apply {k : ℕ} (a : Position k) (f : Array k) (p : Position k) :
    shift a f p = f (p + a) := rfl

@[simp] theorem difference_apply {k : ℕ} (a : Position k) (f : Array k) (p : Position k) :
    difference a f p = f p + f (p + a) := rfl

theorem difference_commutes {k : ℕ} (a b : Position k) (f : Array k) :
    difference a (difference b f) = difference b (difference a f) := by
  funext p
  simp only [difference_apply]
  rw [show p + a + b = p + b + a by abel]
  abel

theorem weight_shift_unselected {k : ℕ} (c : Corner k) (j : Fin k) (p : Position k) :
    weight c (p + direction j (!(c j))) = weight c p := by
  unfold weight
  apply Finset.prod_congr rfl
  intro i _
  by_cases equal : i = j
  · subst i
    cases h : c j <;> simp [direction, chosenBit, mark, h]
  · simp [direction, equal]

private theorem project_shift {k : ℕ} (c : Corner k) (a : Position k)
    (preserves : ∀ p, weight c (p + a) = weight c p) (f : Array k) :
    project k (shift a f) c = project k f c := by
  rw [project_apply, project_apply]
  calc
    _ = ∑ p, f (p + a) * weight c (p + a) := by simp only [shift_apply, preserves]
    _ = ∑ p, f p * weight c p := Equiv.sum_comp (Equiv.addRight a) (fun p => f p * weight c p)

theorem project_difference_unselected {k : ℕ} (c : Corner k) (j : Fin k) (f : Array k) :
    project k (difference (direction j (!(c j))) f) c = 0 := by
  change project k (f + shift (direction j (!(c j))) f) c = 0
  rw [map_add, Pi.add_apply, project_shift c _ (weight_shift_unselected c j)]
  exact bit_add_self _

/-- The four-term rectangle operator is the paper's multiplication by the syndrome. -/
def syndrome (k : ℕ) : Array k →ₗ[Bit] Array k :=
  ∑ j : Fin k, (difference (direction j false)).comp (difference (direction j true))

theorem syndrome_apply {k : ℕ} (f : Array k) :
    syndrome k f = ∑ j : Fin k, difference (direction j false) (difference (direction j true) f) := by
  simp [syndrome, LinearMap.sum_apply]

theorem project_syndrome {k : ℕ} (f : Array k) : project k (syndrome k f) = 0 := by
  funext c
  rw [syndrome_apply, map_sum]
  simp only [Finset.sum_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  cases h : c j
  · rw [difference_commutes]
    simpa only [h, Bool.not_false] using
      project_difference_unselected c j (difference (direction j false) f)
  · simpa only [h, Bool.not_true] using
      project_difference_unselected c j (difference (direction j true) f)

end RSGPaper.EIGSyndrome

end

-- Solutions.Work_EIGKernel
section

set_option autoImplicit false

namespace RSGPaper.EIGKernel

open EIGAmbientLabel EIGOrderedClosure
open EIGSyndrome (Position syndrome)
open scoped BigOperators

abbrev Site (k : ℕ) := Position k × Bit

/-- A weighted list of translates realizing the syndrome. The origin slot may have weight zero. -/
structure TapLayout (k d : ℕ) where
  offset : Fin d → Position k
  origin : Fin d
  origin_zero : offset origin = 0
  weight : Fin d → Bit
  expands : ∀ (a : EIGSyndrome.Array k) (p : Position k),
    syndrome k a p = ∑ i, weight i * a (p + offset i)

/-- A homogeneous linear check involving two positions in the same half. -/
structure Wire (k w : ℕ) where
  offset : Position k
  test : (Bits w × Bits w) →ₗ[Bit] Bit

variable {k w z d : ℕ} {R : Rule w z}

def tapSum (T : TapLayout k d) (a : Bits d) : Bit := ∑ i, T.weight i * a i

@[simp] theorem tapSum_zero (T : TapLayout k d) : tapSum T 0 = 0 := by simp [tapSum]

@[simp] theorem tapSum_add (T : TapLayout k d) (a b : Bits d) :
    tapSum T (a + b) = tapSum T a + tapSum T b := by
  simp only [tapSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

structure Allowed (T : TapLayout k d) (wires : List (Wire k w))
    (g : Site k → Label R d) : Prop where
  bits_agree : ∀ p h j, (g (p, h)).bits = (g (p, j)).bits
  y_agree : ∀ p h j, (g (p, h)).y = (g (p, j)).y
  flags_agree : ∀ p h j, (g (p, h)).flags = (g (p, j)).flags
  wire_zero : ∀ wire ∈ wires, ∀ p h,
    wire.test ((g (p, h)).bits, (g (p + wire.offset, h)).bits) = 0
  tap_reads : ∀ p h i, (g (p, h)).tap i = (g (p + T.offset i, h)).tap T.origin
  parity_eq : ∀ p h, parity (g (p, h)).y = tapSum T (g (p, h)).tap

theorem allowed_one (T : TapLayout k d) (wires : List (Wire k w)) :
    Allowed T wires (1 : Site k → Label R d) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · intro wire _ p h
    change wire.test 0 = 0
    exact map_zero _
  · intro p h
    change parity 0 = tapSum T 0
    simp

theorem Allowed.mul {T : TapLayout k d} {wires : List (Wire k w)}
    {g b : Site k → Label R d} (hg : Allowed T wires g) (hb : Allowed T wires b) :
    Allowed T wires (g * b) := by
  constructor
  · intro p h j
    simp only [Pi.mul_apply, mul_bits, hg.bits_agree p h j, hb.bits_agree p h j]
  · intro p h j
    simp only [Pi.mul_apply, mul_y, hg.y_agree p h j, hb.y_agree p h j,
      hg.bits_agree p h j, hb.bits_agree p h j]
  · intro p h j
    simp only [Pi.mul_apply, mul_flags, hg.flags_agree p h j, hb.flags_agree p h j,
      hg.bits_agree p h j, hb.bits_agree p h j]
  · intro wire member p h
    change wire.test (((g (p, h)).bits, (g (p + wire.offset, h)).bits) +
      ((b (p, h)).bits, (b (p + wire.offset, h)).bits)) = 0
    rw [map_add, hg.wire_zero wire member p h, hb.wire_zero wire member p h, add_zero]
  · intro p h i
    simp only [Pi.mul_apply, mul_tap, Pi.add_apply, hg.tap_reads p h i, hb.tap_reads p h i]
  · intro p h
    simp only [Pi.mul_apply, mul_parity, mul_tap, tapSum_add, hg.parity_eq, hb.parity_eq]

def kernel (T : TapLayout k d) (wires : List (Wire k w)) : Subgroup (Site k → Label R d) where
  carrier := {g | Allowed T wires g}
  one_mem' := allowed_one T wires
  mul_mem' := Allowed.mul
  inv_mem' {g} hg := by
    change Allowed T wires g at hg
    change Allowed T wires g⁻¹
    have fourth : g ^ 4 = 1 := funext fun i => fourth_eq_one (g i)
    have inverse : g⁻¹ = (g * g) * g := by
      apply mul_right_cancel (b := g)
      rw [inv_mul_cancel]
      simpa only [pow_succ, pow_zero, one_mul] using fourth.symm
    rw [inverse]
    exact (hg.mul hg).mul hg

theorem kernel_pairClosed (T : TapLayout k d) (wires : List (Wire k w)) :
    PairClosed (kernel (R := R) T wires) := by
  intro g pair
  change Allowed T wires g
  constructor
  · intro p h j
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p, j)
    have eq := (show Allowed T wires b from allowed).bits_agree p h j
    rwa [left, right] at eq
  · intro p h j
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p, j)
    have eq := (show Allowed T wires b from allowed).y_agree p h j
    rwa [left, right] at eq
  · intro p h j
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p, j)
    have eq := (show Allowed T wires b from allowed).flags_agree p h j
    rwa [left, right] at eq
  · intro wire member p h
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p + wire.offset, h)
    have eq := (show Allowed T wires b from allowed).wire_zero wire member p h
    rwa [left, right] at eq
  · intro p h i
    obtain ⟨b, allowed, left, right⟩ := pair (p, h) (p + T.offset i, h)
    have eq := (show Allowed T wires b from allowed).tap_reads p h i
    rwa [left, right] at eq
  · intro p h
    obtain ⟨b, allowed, left, _⟩ := pair (p, h) (p, h)
    have eq := (show Allowed T wires b from allowed).parity_eq p h
    rwa [left] at eq

theorem Allowed.translate {T : TapLayout k d} {wires : List (Wire k w)}
    {g : Site k → Label R d} (allowed : Allowed T wires g) (a : Site k) :
    Allowed T wires (fun i => g (i + a)) := by
  constructor
  · intro p h j
    exact allowed.bits_agree (p + a.1) (h + a.2) (j + a.2)
  · intro p h j
    exact allowed.y_agree (p + a.1) (h + a.2) (j + a.2)
  · intro p h j
    exact allowed.flags_agree (p + a.1) (h + a.2) (j + a.2)
  · intro wire member p h
    have shift : p + wire.offset + a.1 = p + a.1 + wire.offset := by abel
    change wire.test ((g (p + a.1, h + a.2)).bits,
      (g (p + wire.offset + a.1, h + a.2)).bits) = 0
    rw [shift]
    exact allowed.wire_zero wire member (p + a.1) (h + a.2)
  · intro p h i
    have shift : p + T.offset i + a.1 = p + a.1 + T.offset i := by abel
    change (g (p + a.1, h + a.2)).tap i = (g (p + T.offset i + a.1, h + a.2)).tap T.origin
    rw [shift]
    exact allowed.tap_reads (p + a.1) (h + a.2) i
  · intro p h
    exact allowed.parity_eq (p + a.1) (h + a.2)

theorem Allowed.parity_syndrome {T : TapLayout k d} {wires : List (Wire k w)}
    {g : Site k → Label R d} (allowed : Allowed T wires g) (p : Position k) (h : Bit) :
    parity (g (p, h)).y = syndrome k (fun q => (g (q, h)).tap T.origin) p := by
  rw [allowed.parity_eq, T.expands]
  unfold tapSum
  apply Finset.sum_congr rfl
  intro i _
  rw [allowed.tap_reads p h i]

end RSGPaper.EIGKernel

end

-- Solutions.Work_EIGQuadraticGates
section

set_option autoImplicit false

namespace RSGPaper.EIGQuadraticGates

open EIGAmbientLabel

/-- Each gate is checked by a homogeneous quadratic equation in the local label. -/
inductive Gate (w : ℕ) where
  | and (result left right : Fin w)
  | xor (result left right : Fin w)
  | zero (bit : Fin w)

def gateValue {w : ℕ} (marker : Fin w) (gate : Gate w) (a b : Bits w) : Bit :=
  match gate with
  | .and r s t => a marker * b r + a s * b t
  | .xor r s t => a marker * (b r + b s + b t)
  | .zero r => a marker * b r

def gateBilinear {w : ℕ} (marker : Fin w) (gate : Gate w) : Bilinear (Bits w) Bit where
  value := gateValue marker gate
  add_left a b c := by
    cases gate <;> simp only [gateValue, Pi.add_apply] <;> ring
  add_right a b c := by
    cases gate <;> simp only [gateValue, Pi.add_apply] <;> ring

def gateRule {w z : ℕ} (marker out : Fin w) (gates : Fin z → Gate w) : Rule w z where
  flags :=
    { value := fun a b i => gateValue marker (gates i) a b
      add_left := fun a b c => funext fun i => (gateBilinear marker (gates i)).add_left a b c
      add_right := fun a b c => funext fun i => (gateBilinear marker (gates i)).add_right a b c }
  output :=
    { value := fun a b => a marker * b out
      add_left := fun _ _ _ => add_mul _ _ _
      add_right := fun _ _ _ => mul_add _ _ _ }

def Holds {w : ℕ} (a : Bits w) : Gate w → Prop
  | .and r s t => a r = a s * a t
  | .xor r s t => a r = a s + a t
  | .zero r => a r = 0

theorem add_eq_zero_iff (a b : Bit) : a + b = 0 ↔ a = b := by revert a b; decide

theorem gate_diagonal_iff {w : ℕ} (marker : Fin w) (a : Bits w) (marked : a marker = 1)
    (gate : Gate w) : gateValue marker gate a a = 0 ↔ Holds a gate := by
  cases gate with
  | and r s t => simp [gateValue, Holds, marked, add_eq_zero_iff]
  | xor r s t => simp [gateValue, Holds, marked, add_assoc, add_eq_zero_iff]
  | zero r => simp [gateValue, Holds, marked]

theorem flags_iff {w z : ℕ} (marker out : Fin w) (gates : Fin z → Gate w) (a : Bits w)
    (marked : a marker = 1) :
    (gateRule marker out gates).flags.value a a = 0 ↔ ∀ i, Holds a (gates i) := by
  constructor
  · intro zero i
    exact (gate_diagonal_iff marker a marked (gates i)).mp (congrFun zero i)
  · intro all
    funext i
    exact (gate_diagonal_iff marker a marked (gates i)).mpr (all i)

theorem output_eq {w z : ℕ} (marker out : Fin w) (gates : Fin z → Gate w) (a : Bits w)
    (marked : a marker = 1) : (gateRule marker out gates).output.value a a = a out := by
  change a marker * a out = a out
  rw [marked, one_mul]

end RSGPaper.EIGQuadraticGates

end

-- Solutions.Work_EIGGateChains
section

set_option autoImplicit false

namespace RSGPaper.EIGGateChains

open EIGAmbientLabel
open scoped BigOperators

def prefixIndex {n : ℕ} (i : Fin (n + 1)) (j : Fin i.val) : Fin n :=
  ⟨j.val, j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩

def prefixProduct {n : ℕ} (a : Bits n) (i : Fin (n + 1)) : Bit :=
  ∏ j : Fin i.val, a (prefixIndex i j)

def prefixSum {n : ℕ} (a : Bits n) (i : Fin (n + 1)) : Bit :=
  ∑ j : Fin i.val, a (prefixIndex i j)

@[simp] theorem prefixProduct_zero {n : ℕ} (a : Bits n) : prefixProduct a 0 = 1 := by
  simp [prefixProduct]

@[simp] theorem prefixSum_zero {n : ℕ} (a : Bits n) : prefixSum a 0 = 0 := by
  unfold prefixSum
  apply Finset.sum_eq_zero
  intro j _
  exact Fin.elim0 j

theorem prefixProduct_succ {n : ℕ} (a : Bits n) (i : Fin n) :
    prefixProduct a i.succ = prefixProduct a i.castSucc * a i := by
  unfold prefixProduct
  change (∏ j : Fin (i.val + 1), a (prefixIndex i.succ j)) = _
  rw [Fin.prod_univ_castSucc]
  rfl

theorem prefixSum_succ {n : ℕ} (a : Bits n) (i : Fin n) :
    prefixSum a i.succ = prefixSum a i.castSucc + a i := by
  unfold prefixSum
  change (∑ j : Fin (i.val + 1), a (prefixIndex i.succ j)) = _
  rw [Fin.sum_univ_castSucc]
  rfl

theorem product_eq_of_steps {n : ℕ} (a : Bits n) (p : Bits (n + 1)) (start : p 0 = 1)
    (step : ∀ i : Fin n, p i.succ = p i.castSucc * a i) : p = prefixProduct a := by
  funext i
  refine Fin.induction (by simpa using start) (fun j ih => ?_) i
  rw [step j, prefixProduct_succ, ih]

theorem sum_eq_of_steps {n : ℕ} (a : Bits n) (p : Bits (n + 1)) (start : p 0 = 0)
    (step : ∀ i : Fin n, p i.succ = p i.castSucc + a i) : p = prefixSum a := by
  funext i
  refine Fin.induction (by simpa using start) (fun j ih => ?_) i
  rw [step j, prefixSum_succ, ih]

theorem bit_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

theorem prefixProduct_one_iff {n : ℕ} (a : Bits n) (i : Fin (n + 1)) :
    prefixProduct a i = 1 ↔ ∀ j : Fin n, j.val < i.val → a j = 1 := by
  constructor
  · intro all j prior
    rcases bit_zero_or_one (a j) with zero | one
    · have bad := Finset.prod_eq_zero (f := fun t : Fin i.val => a (prefixIndex i t))
        (Finset.mem_univ (⟨j.val, prior⟩ : Fin i.val))
        (show a (prefixIndex i ⟨j.val, prior⟩) = 0 from zero)
      exact (zero_ne_one (bad.symm.trans all)).elim
    · exact one
  · intro all
    unfold prefixProduct
    apply Finset.prod_eq_one
    intro j _
    exact all (prefixIndex i j) j.isLt

def firstOne {n : ℕ} (input : Bits n) (i : Fin n) : Bit :=
  prefixProduct (fun j => 1 + input j) i.castSucc * input i

theorem firstOne_iff {n : ℕ} (input : Bits n) (i : Fin n) :
    firstOne input i = 1 ↔ input i = 1 ∧ ∀ j : Fin n, j < i → input j = 0 := by
  have mul : ∀ a b : Bit, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have comp : ∀ a : Bit, 1 + a = 1 ↔ a = 0 := by decide
  rw [firstOne, mul, prefixProduct_one_iff]
  simp only [comp]
  exact and_comm

theorem firstOne_eq_zero {n : ℕ} (input : Bits n) (i : Fin n)
    (off : ¬ (input i = 1 ∧ ∀ j : Fin n, j < i → input j = 0)) : firstOne input i = 0 := by
  rcases bit_zero_or_one (firstOne input i) with zero | one
  · exact zero
  · exact (off ((firstOne_iff input i).mp one)).elim

theorem firstOne_sum_empty {n : ℕ} (input read : Bits n) (zero : ∀ j, input j = 0) :
    prefixSum (fun j => firstOne input j * read j) (Fin.last n) = 0 := by
  unfold prefixSum
  apply Finset.sum_eq_zero
  intro j _
  have off : firstOne input (prefixIndex (Fin.last n) j) = 0 := by
    unfold firstOne
    rw [zero, mul_zero]
  exact show firstOne input (prefixIndex (Fin.last n) j) * read (prefixIndex (Fin.last n) j) = 0 by
    rw [off, zero_mul]

theorem firstOne_sum_selected {n : ℕ} (input read : Bits n) (i : Fin n)
    (on : input i = 1) (earlier : ∀ j : Fin n, j < i → input j = 0) :
    prefixSum (fun j => firstOne input j * read j) (Fin.last n) = read i := by
  unfold prefixSum
  change (∑ j : Fin n, firstOne input j * read j) = read i
  rw [Finset.sum_eq_single i]
  · rw [(firstOne_iff input i).mpr ⟨on, earlier⟩, one_mul]
  · intro j _ distinct
    have notFirst : ¬ (input j = 1 ∧ ∀ t : Fin n, t < j → input t = 0) := by
      rintro ⟨hit, previous⟩
      rcases lt_or_gt_of_ne distinct with lt | gt
      · rw [earlier j lt] at hit
        exact zero_ne_one hit
      · have h := previous i gt
        rw [on] at h
        exact one_ne_zero h
    rw [firstOne_eq_zero input j notFirst, zero_mul]
  · simp

end RSGPaper.EIGGateChains

end

-- Solutions.Work_EIGSyndromeExpansion
section

set_option autoImplicit false

namespace RSGPaper.EIGSyndrome

open Finset
open scoped BigOperators

private def localCorner (b : Bool) (p : Pair) : Bit :=
  if p = 0 ∨ p = mark b then 1 else 0

private def localOrigin (p : Pair) : Bit := if p = 0 then 1 else 0

private def localDifference (b : Bool) (f : Pair → Bit) (p : Pair) : Bit :=
  f p + f (p + mark b)

private theorem local_selected_zero : ∀ b p, localDifference b (localCorner b) p = 0 := by decide

private theorem local_rectangle : ∀ b p, localDifference (!b) (localCorner b) p =
    localDifference false (localDifference true localOrigin) p := by decide

def tensor {k : ℕ} (f : Fin k → Pair → Bit) : Array k :=
  fun p => ∏ i, f i (p i)

private theorem tensor_at {k : ℕ} (f : Fin k → Pair → Bit) (p : Position k) (j : Fin k) :
    tensor f p = f j (p j) * ∏ i ∈ Finset.univ.erase j, f i (p i) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

theorem difference_tensor {k : ℕ} (f : Fin k → Pair → Bit) (j : Fin k) (b : Bool) :
    difference (direction j b) (tensor f) =
      tensor (Function.update f j (localDifference b (f j))) := by
  funext p
  rw [difference_apply, tensor_at f p j, tensor_at f (p + direction j b) j, tensor_at _ p j]
  have shiftOther :
      (∏ i ∈ Finset.univ.erase j, f i ((p + direction j b) i)) =
        ∏ i ∈ Finset.univ.erase j, f i (p i) := by
    apply Finset.prod_congr rfl
    intro i mem
    simp [direction, (Finset.mem_erase.mp mem).1]
  have updateOther :
      (∏ i ∈ Finset.univ.erase j, (Function.update f j (localDifference b (f j))) i (p i)) =
        ∏ i ∈ Finset.univ.erase j, f i (p i) := by
    apply Finset.prod_congr rfl
    intro i mem
    simp [Function.update_of_ne (Finset.mem_erase.mp mem).1]
  rw [shiftOther, updateOther, Function.update_self]
  simp only [localDifference, direction, Pi.add_apply, if_true, add_mul]

private theorem tensor_eq_zero_at {k : ℕ} (f : Fin k → Pair → Bit) (j : Fin k)
    (zero : ∀ p, f j p = 0) : tensor f = 0 := by
  funext p
  rw [tensor_at f p j, zero, zero_mul]
  rfl

def cornerTerm {k : ℕ} (c : Corner k) : Array k := tensor fun i => localCorner (c i)

def omitted {k : ℕ} (c : Corner k) (j : Fin k) : Array k :=
  tensor (Function.update (fun i => localCorner (c i)) j localOrigin)

theorem cornerTerm_selected_zero {k : ℕ} (c : Corner k) (j : Fin k) :
    difference (direction j (c j)) (cornerTerm c) = 0 := by
  rw [cornerTerm, difference_tensor]
  apply tensor_eq_zero_at _ j
  intro p
  rw [Function.update_self]
  exact local_selected_zero _ _

private theorem omitted_selected_zero {k : ℕ} (c : Corner k) {i j : Fin k} (different : i ≠ j) :
    difference (direction i (c i)) (omitted c j) = 0 := by
  rw [omitted, difference_tensor]
  apply tensor_eq_zero_at _ i
  intro p
  rw [Function.update_self, Function.update_of_ne different]
  exact local_selected_zero _ _

private theorem difference_omitted_rectangle {k : ℕ} (c : Corner k) (j : Fin k) :
    difference (direction j false) (difference (direction j true) (omitted c j)) =
      difference (direction j (!(c j))) (cornerTerm c) := by
  simp only [omitted, cornerTerm, difference_tensor, Function.update_self, Function.update_idem]
  congr 1
  funext i p
  by_cases same : i = j
  · subst i
    simp only [Function.update_self, local_rectangle]
  · simp only [Function.update_of_ne same]

theorem syndrome_omitted {k : ℕ} (c : Corner k) (j : Fin k) :
    syndrome k (omitted c j) = difference (direction j (!(c j))) (cornerTerm c) := by
  rw [syndrome_apply, Finset.sum_eq_single j]
  · exact difference_omitted_rectangle c j
  · intro i _ different
    have selected := omitted_selected_zero c different
    cases atSlot : c i
    · rw [atSlot] at selected
      rw [difference_commutes, selected, map_zero]
    · rw [atSlot] at selected
      rw [selected, map_zero]
  · simp

def expansion {k : ℕ} (values : Corner k → Bit) : Array k :=
  ∑ c, values c • cornerTerm c

def basisTaps {k : ℕ} (values : Corner k → Bit) (j : Fin k) (b : Bool) : Array k :=
  ∑ c : Corner k, if b = c j then 0 else values c • omitted c j

/-- Translating the corner expansion by any basis direction changes it by a syndrome. -/
theorem syndrome_basisTaps {k : ℕ} (values : Corner k → Bit) (j : Fin k) (b : Bool) :
    syndrome k (basisTaps values j b) = difference (direction j b) (expansion values) := by
  simp only [basisTaps, expansion, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases chosen : b = c j
  · rw [if_pos chosen, map_zero, map_smul, chosen, cornerTerm_selected_zero, smul_zero]
  · have opposite : b = !(c j) := by
      generalize h : c j = a at chosen ⊢
      cases b <;> cases a <;> simp_all
    rw [if_neg chosen, map_smul, map_smul, opposite, syndrome_omitted]

theorem expansion_difference_in_range {k : ℕ} (values : Corner k → Bit) (j : Fin k) (b : Bool) :
    ∃ taps : Array k, syndrome k taps = difference (direction j b) (expansion values) :=
  ⟨basisTaps values j b, syndrome_basisTaps values j b⟩

theorem cornerTerm_formula {k : ℕ} (c : Corner k) (p : Position k) :
    cornerTerm c p = if (∀ i, p i = 0 ∨ p i = mark (c i)) then 1 else 0 := by
  classical
  by_cases all : ∀ i, p i = 0 ∨ p i = mark (c i)
  · simp [cornerTerm, tensor, localCorner, all]
  · rw [if_neg all]
    have fails : ∃ i, ¬ (p i = 0 ∨ p i = mark (c i)) := by
      by_contra! none
      exact all none
    obtain ⟨i, absent⟩ := fails
    change (∏ i, localCorner (c i) (p i)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [localCorner, absent]

theorem cornerTerm_at_corner {k : ℕ} (c d : Corner k) :
    cornerTerm c (cornerPosition d) = if c = d then 1 else 0 := by
  classical
  rw [cornerTerm_formula]
  have condition : (∀ i : Fin k, (cornerPosition d) i = 0 ∨
      (cornerPosition d) i = mark (c i)) ↔ c = d := by
    constructor
    · intro all
      funext i
      exact (mark_injective ((all i).resolve_left (mark_ne_zero _))).symm
    · rintro rfl i
      exact Or.inr rfl
  simp only [condition]

theorem expansion_at_corner {k : ℕ} (values : Corner k → Bit) (c : Corner k) :
    expansion values (cornerPosition c) = values c := by
  classical
  rw [expansion, Finset.sum_apply, Finset.sum_eq_single c]
  · simp [cornerTerm_at_corner]
  · intro d _ unequal
    simp [cornerTerm_at_corner, unequal]
  · simp

theorem expansion_vanishes {k : ℕ} (values : Corner k → Bit) (p : Position k)
    (nonzero : ∀ i, p i ≠ 0) (notCorner : ¬ ∃ c, p = cornerPosition c) :
    expansion values p = 0 := by
  classical
  rw [expansion, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  have unsupported : ¬ (∀ i, p i = 0 ∨ p i = mark (c i)) := by
    intro supports
    exact notCorner ⟨c, funext fun i => (supports i).resolve_left (nonzero i)⟩
  simp [cornerTerm_formula, unsupported]

/-- The syndrome constraint fixes the input data on every corner. -/
theorem syndrome_recovers_data {k : ℕ} (values : Corner k → Bit) (output taps : Array k)
    (vanishes : ∀ p, (∀ j, p j ≠ 0) → (¬ ∃ c, p = cornerPosition c) → output p = 0)
    (localEquation : syndrome k taps = output + expansion values) (c : Corner k) :
    output (cornerPosition c) = values c := by
  have zero := project_syndrome taps
  rw [localEquation, map_add] at zero
  have test := congrFun zero c
  change project k output c + project k (expansion values) c = 0 at test
  rw [project_reads_corner output vanishes c,
    project_reads_corner (expansion values) (expansion_vanishes values) c, expansion_at_corner] at test
  calc
    output (cornerPosition c) = (output (cornerPosition c) + values c) + values c := by
      rw [add_assoc, bit_add_self, add_zero]
    _ = values c := by rw [test, zero_add]

end RSGPaper.EIGSyndrome

end

-- Solutions.Work_EIGSyndromeTranslations
section

set_option autoImplicit false

namespace RSGPaper.EIGSyndrome

open Finset
open scoped BigOperators

theorem shift_difference {k : ℕ} (a b : Position k) (f : Array k) :
    shift a (difference b f) = difference b (shift a f) := by
  funext p
  simp only [shift_apply, difference_apply]
  rw [show p + a + b = p + b + a by abel]

theorem shift_syndrome {k : ℕ} (a : Position k) (f : Array k) :
    shift a (syndrome k f) = syndrome k (shift a f) := by
  rw [syndrome_apply, map_sum, syndrome_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift_difference, shift_difference]

theorem difference_add_position {k : ℕ} (a b : Position k) (f : Array k) :
    difference (a + b) f = difference b f + shift b (difference a f) := by
  funext p
  simp only [difference_apply, shift_apply, Pi.add_apply]
  have shifted : p + b + a = p + (a + b) := by abel
  rw [shifted]
  calc
    _ = f p + (f (p + b) + f (p + b)) + f (p + (a + b)) := by rw [bit_add_self, add_zero]
    _ = _ := by abel

private def component {k : ℕ} (p : Position k) (b : Bool) (j : Fin k) : Position k :=
  if chosenBit b (p j) = 1 then direction j b else 0

private theorem sum_component_apply {k : ℕ} (p : Position k) (b : Bool) (i : Fin k) :
    (∑ j : Fin k, component p b j) i =
      if chosenBit b (p i) = 1 then mark b else 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · by_cases yes : chosenBit b (p i) = 1 <;> simp [component, yes, direction]
  · intro j _ different
    by_cases yes : chosenBit b (p j) = 1 <;> simp [component, yes, direction, Ne.symm different]
  · simp

theorem basis_spans {k : ℕ} (p : Position k) :
    p = (∑ j : Fin k, component p false j) + ∑ j : Fin k, component p true j := by
  funext i
  rw [Pi.add_apply, sum_component_apply p false i, sum_component_apply p true i]
  have pair : ∀ q : Pair, q = (if chosenBit false q = 1 then mark false else 0) +
      (if chosenBit true q = 1 then mark true else 0) := by decide
  exact pair (p i)

theorem position_induction {k : ℕ} (P : Position k → Prop) (atZero : P 0)
    (step : ∀ p, P p → ∀ j b, P (p + direction j b)) (a : Position k) : P a := by
  classical
  let stable (b : Position k) := ∀ p, P p → P (p + b)
  have zero : stable 0 := by
    intro p known
    simpa using known
  have add {b c : Position k} (left : stable b) (right : stable c) : stable (b + c) := by
    intro p known
    rw [← add_assoc]
    exact right (p + b) (left p known)
  have part (side : Bool) (s : Finset (Fin k)) : stable (∑ j ∈ s, component a side j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact zero
    | insert j s absent ih =>
      rw [Finset.sum_insert absent]
      apply add _ ih
      unfold component
      split
      · intro p known
        exact step p known j side
      · exact zero
  have all : stable a := (basis_spans a).symm ▸ add (part false Finset.univ) (part true Finset.univ)
  simpa using all 0 atZero

private def HasTaps {k : ℕ} (z : Array k) (a : Position k) : Prop :=
  ∃ d : Array k, syndrome k d = difference a z

private theorem zero_hasTaps {k : ℕ} (z : Array k) : HasTaps z 0 := by
  refine ⟨0, ?_⟩
  rw [map_zero]
  funext p
  simp [difference_apply, bit_add_self]

private theorem add_hasTaps {k : ℕ} (z : Array k) {a b : Position k}
    (left : HasTaps z a) (right : HasTaps z b) : HasTaps z (a + b) := by
  obtain ⟨d, left⟩ := left
  obtain ⟨e, right⟩ := right
  refine ⟨e + shift b d, ?_⟩
  rw [map_add, ← shift_syndrome, left, right, difference_add_position]

private theorem sum_hasTaps {k : ℕ} (z : Array k) (s : Finset (Fin k)) (p : Fin k → Position k)
    (individual : ∀ i ∈ s, HasTaps z (p i)) : HasTaps z (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_hasTaps z
  | insert i s absent ih =>
    rw [Finset.sum_insert absent]
    exact add_hasTaps z (individual i (Finset.mem_insert_self _ _))
      (ih (fun j mem => individual j (Finset.mem_insert_of_mem mem)))

/-- Every translation of the expanded input has an explicit preimage under the syndrome. -/
theorem expansion_translation_in_range {k : ℕ} (values : Corner k → Bit) (a : Position k) :
    ∃ d : Array k, syndrome k d = difference a (expansion values) := by
  change HasTaps (expansion values) a
  have part (b : Bool) : HasTaps (expansion values) (∑ j : Fin k, component a b j) := by
    apply sum_hasTaps
    intro j _
    unfold component
    split
    · exact expansion_difference_in_range values j b
    · exact zero_hasTaps _
  have hl := part false
  have hr := part true
  refine (basis_spans a).symm ▸ ?_
  exact add_hasTaps (expansion values) hl hr

end RSGPaper.EIGSyndrome

end

-- Solutions.Work_EIGAddressWires
section

set_option autoImplicit false

namespace RSGPaper.EIGAddressWires

open EIGAmbientLabel EIGKernel
open EIGSyndrome (Position direction chosenBit)

def bitAt {k : ℕ} (p : Position k) (i : Fin k × Bool) : Bit := chosenBit i.2 (p i.1)

@[simp] theorem bitAt_zero {k : ℕ} (i : Fin k × Bool) : bitAt (0 : Position k) i = 0 := by
  rcases i with ⟨j, side⟩
  cases side <;> rfl

@[simp] theorem bitAt_add {k : ℕ} (p q : Position k) (i : Fin k × Bool) :
    bitAt (p + q) i = bitAt p i + bitAt q i := by
  rcases i with ⟨j, side⟩
  cases side <;> rfl

def readWire {k w : ℕ} (offset : Position k) (read raw : Fin w) : Wire k w where
  offset := offset
  test :=
    { toFun := fun pair => pair.1 read + pair.2 raw
      map_add' := by
        intro a b
        change (a.1 read + b.1 read) + (a.2 raw + b.2 raw) = _
        change _ = (a.1 read + a.2 raw) + (b.1 read + b.2 raw)
        abel
      map_smul' := by
        intro x a
        change x * a.1 read + x * a.2 raw = x * (a.1 read + a.2 raw)
        exact (mul_add _ _ _).symm }

def addressWire {k w : ℕ} (offset : Position k) (marker address : Fin w) (bit : Bit) : Wire k w where
  offset := offset
  test :=
    { toFun := fun pair => pair.1 address + pair.2 address + bit * pair.1 marker
      map_add' := by
        intro a b
        change (a.1 address + b.1 address) + (a.2 address + b.2 address) +
          bit * (a.1 marker + b.1 marker) = _
        change _ = (a.1 address + a.2 address + bit * a.1 marker) +
          (b.1 address + b.2 address + bit * b.1 marker)
        rw [mul_add]
        abel
      map_smul' := by
        intro x a
        change x * a.1 address + x * a.2 address + bit * (x * a.1 marker) =
          x * (a.1 address + a.2 address + bit * a.1 marker)
        ring }

theorem read_test_iff {k w : ℕ} (offset : Position k) (read raw : Fin w) (a b : Bits w) :
    (readWire offset read raw).test (a, b) = 0 ↔ a read = b raw := by
  change a read + b raw = 0 ↔ a read = b raw
  have bit : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide
  exact bit _ _

theorem address_test_iff {k w : ℕ} (offset : Position k) (marker address : Fin w) (bit : Bit)
    (a b : Bits w) : (addressWire offset marker address bit).test (a, b) = 0 ↔
      b address = a address + bit * a marker := by
  change a address + b address + bit * a marker = 0 ↔ b address = a address + bit * a marker
  have law : ∀ x y z : Bit, x + y + z = 0 ↔ y = x + z := by decide
  exact law _ _ _

/-- Once the marker and address are pinned at the origin, the linear checks fix them at every site. -/
theorem address_propagation {k w : ℕ} (a : Position k → Bits w) (marker : Fin w)
    (address : Fin k × Bool → Fin w) (pinMarker : a 0 marker = 1)
    (pinAddress : ∀ i, a 0 (address i) = 0)
    (markerSteps : ∀ p j side, a p marker = a (p + direction j side) marker)
    (addressSteps : ∀ p j side i, a (p + direction j side) (address i) =
      a p (address i) + bitAt (direction j side) i * a p marker) :
    ∀ p, a p marker = 1 ∧ ∀ i, a p (address i) = bitAt p i := by
  apply EIGSyndrome.position_induction (fun p => a p marker = 1 ∧ ∀ i, a p (address i) = bitAt p i)
  · exact ⟨pinMarker, fun i => (pinAddress i).trans (bitAt_zero i).symm⟩
  · intro p ih j side
    refine ⟨(markerSteps p j side).symm.trans ih.1, ?_⟩
    intro i
    rw [addressSteps, ih.2 i, ih.1, mul_one, bitAt_add]

end RSGPaper.EIGAddressWires

end

-- Solutions.Work_EIGBinaryAddress
section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def number : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, bits => (bits 0).toNat + 2 * number n (fun i => bits i.succ)

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem number_lt : ∀ (n : ℕ) (bits : Fin n → Bool), number n bits < 2 ^ n := by
  intro n
  induction n with
  | zero => intro bits; exact Nat.zero_lt_one
  | succ n ih =>
    intro bits
    have bound := ih (fun i => bits i.succ)
    have low := toNat_le_one (bits 0)
    rw [number, pow_succ]
    omega

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

theorem number_injective (n : ℕ) : Function.Injective (number n) := by
  induction n with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro a b eq
    rw [number, number] at eq
    have la := toNat_le_one (a 0)
    have lb := toNat_le_one (b 0)
    have low : (a 0).toNat = (b 0).toNat := by omega
    have high : number n (fun i => a i.succ) = number n (fun i => b i.succ) := by omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih high) j) i
    have inject : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
    exact inject _ _ low

def bitsOf : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cases (decide (x % 2 = 1)) (bitsOf n (x / 2))

theorem number_bitsOf (n x : ℕ) (bound : x < 2 ^ n) : number n (bitsOf n x) = x := by
  induction n generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using bound
    simp [number, zero]
  | succ n ih =>
    have smaller : x / 2 < 2 ^ n := by rw [pow_succ] at bound; omega
    rw [number]
    simp only [bitsOf, Fin.cases_zero, Fin.cases_succ]
    rw [ih _ smaller]
    by_cases odd : x % 2 = 1 <;> simp [odd] <;> omega

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

@[simp] theorem equiv_apply_val (n : ℕ) (bits : Fin n → Bool) : (equiv n bits).val = number n bits := rfl

theorem number_false (n : ℕ) : number n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [number, ih]

theorem number_true (n : ℕ) : number n (fun _ => true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number, pow_succ]
    change 1 + 2 * number n (fun _ => true) + 1 = 2 ^ n * 2
    omega

theorem number_eq_zero_iff {n : ℕ} (a : Fin n → Bool) : number n a = 0 ↔ ∀ i, a i = false := by
  rw [← number_false n]
  exact ⟨fun h i => congrFun (number_injective n h) i, fun h => congrArg (number n) (funext h)⟩

theorem number_last_iff {n : ℕ} (a : Fin n → Bool) :
    number n a + 1 = 2 ^ n ↔ ∀ i, a i = true := by
  rw [← number_true n]
  exact ⟨fun h i => congrFun (number_injective n (Nat.add_right_cancel h)) i,
    fun h => congrArg (fun b => number n b + 1) (funext h)⟩

def flipPrefix {n : ℕ} (a : Fin n → Bool) (j : Fin n) (i : Fin n) : Bool :=
  if i.val ≤ j.val then !(a i) else a i

theorem number_flipPrefix {n : ℕ} (a : Fin n → Bool) (j : Fin n) (one : a j = true)
    (earlierZero : ∀ i : Fin n, i < j → a i = false) :
    number n (flipPrefix a j) + 1 = number n a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j' => ?_) j one earlierZero
    · intro one _
      simp [number, flipPrefix, one, Nat.add_comm]
    · intro one earlierZero
      have below : (0 : Fin (n + 1)) < j'.succ := by
        change 0 < j'.val + 1
        omega
      have atZero : a 0 = false := earlierZero 0 below
      have tail : (fun i : Fin n => flipPrefix a j'.succ i.succ) =
          flipPrefix (fun i : Fin n => a i.succ) j' := by
        funext i
        simp [flipPrefix]
      have prev := ih (fun i => a i.succ) j' one
        (fun i hi => earlierZero i.succ (Fin.succ_lt_succ_iff.mpr hi))
      rw [number, number, tail]
      simp only [flipPrefix, Fin.val_zero, Nat.zero_le, if_true, atZero, Bool.not_false, Bool.toNat_true,
        Bool.toNat_false, zero_add]
      omega

theorem exists_first_true {n : ℕ} (a : Fin n → Bool) (positive : 0 < number n a) :
    ∃ j : Fin n, a j = true ∧ ∀ i : Fin n, i < j → a i = false := by
  classical
  have existsOn : ∃ j : Fin n, a j = true := by
    by_contra! none
    have allZero : ∀ j, a j = false := fun j => Bool.eq_false_iff.mpr (none j)
    exact (Nat.ne_of_gt positive) ((number_eq_zero_iff a).mpr allZero)
  have existsIndex : ∃ m : ℕ, ∃ h : m < n, a ⟨m, h⟩ = true := by
    obtain ⟨j, yes⟩ := existsOn
    exact ⟨j.val, j.isLt, yes⟩
  obtain ⟨bound, yes⟩ := Nat.find_spec existsIndex
  refine ⟨⟨Nat.find existsIndex, bound⟩, yes, ?_⟩
  intro i prior
  apply Bool.eq_false_iff.mpr
  intro on
  exact Nat.find_min existsIndex prior ⟨i.isLt, on⟩

end RSGPaper.EIGBinaryAddress

end

-- Solutions.Work_EIGCornerMasks
section

set_option autoImplicit false

namespace RSGPaper.EIGCornerMasks

open EIGSyndrome (Position Pair Corner cornerPosition mark)

def diagonalMask {k : ℕ} (flip : Fin k → Bool) : Position k :=
  fun i => if flip i then (1, 1) else 0

def toggle {k : ℕ} (a flip : Fin k → Bool) : Fin k → Bool :=
  fun i => if flip i then !(a i) else a i

theorem toggle_cancel {k : ℕ} (a flip : Fin k → Bool) : toggle (toggle a flip) flip = a := by
  funext i
  by_cases yes : flip i = true <;> simp [toggle, yes]

theorem mark_toggle (b f : Bool) :
    mark b + (if f then (1, 1) else 0 : Pair) = mark (if f then !b else b) := by
  revert b f
  decide

theorem mask_add_self {k : ℕ} (flip : Fin k → Bool) : diagonalMask flip + diagonalMask flip = 0 := by
  funext i
  have bit : ∀ f : Bool, (if f then (1, 1) else 0 : Pair) + (if f then (1, 1) else 0) = 0 := by decide
  exact bit (flip i)

theorem shift_corner {k : ℕ} (a flip : Fin k → Bool) :
    cornerPosition a + diagonalMask flip = cornerPosition (toggle a flip) := by
  funext i
  exact mark_toggle (a i) (flip i)

theorem shifted_is_corner_iff {k : ℕ} (p : Position k) (flip : Fin k → Bool) :
    (∃ c, p + diagonalMask flip = cornerPosition c) ↔ ∃ c, p = cornerPosition c := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨toggle c flip, ?_⟩
    rw [← shift_corner, ← h, add_assoc, mask_add_self, add_zero]
  · rintro ⟨c, rfl⟩
    exact ⟨toggle c flip, shift_corner c flip⟩

def cornerParts {m r : ℕ} (literal : Fin m → Bool) (row : Fin r → Bool) : Corner (m + r) :=
  Fin.addCases literal row

def literalBits {m r : ℕ} (c : Corner (m + r)) : Fin m → Bool := fun i => c (i.castAdd r)

def rowBits {m r : ℕ} (c : Corner (m + r)) : Fin r → Bool := fun i => c (i.natAdd m)

@[simp] theorem literalBits_cornerParts {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) :
    literalBits (cornerParts l c) = l := by funext i; simp [literalBits, cornerParts]

@[simp] theorem rowBits_cornerParts {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) :
    rowBits (cornerParts l c) = c := by funext i; simp [rowBits, cornerParts]

@[simp] theorem cornerParts_parts {m r : ℕ} (c : Corner (m + r)) :
    cornerParts (literalBits c) (rowBits c) = c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [cornerParts, literalBits, rowBits]

def prefixSelection {m : ℕ} (j : Fin m) (i : Fin m) : Bool := decide (i.val ≤ j.val)

def prefixMask {m : ℕ} (r : ℕ) (j : Fin m) : Position (m + r) :=
  diagonalMask (cornerParts (prefixSelection j) (fun _ => false))

theorem prefixMask_corner {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) (j : Fin m) :
    cornerPosition (cornerParts l c) + prefixMask r j =
      cornerPosition (cornerParts (EIGBinaryAddress.flipPrefix l j) c) := by
  rw [prefixMask, shift_corner]
  congr 1
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · simp [toggle, cornerParts, prefixSelection, EIGBinaryAddress.flipPrefix]
  · simp [toggle, cornerParts]

def singleSelection {n : ℕ} (j i : Fin n) : Bool := decide (i = j)

def rowMask {r : ℕ} (m : ℕ) (j : Fin r) : Position (m + r) :=
  diagonalMask (cornerParts (fun _ => false) (singleSelection j))

def signMask (m r : ℕ) : Position ((m + 1) + r) :=
  diagonalMask (cornerParts (singleSelection (0 : Fin (m + 1))) (fun _ => false))

theorem rowMask_corner {m r : ℕ} (l : Fin m → Bool) (c : Fin r → Bool) (j : Fin r) :
    cornerPosition (cornerParts l c) + rowMask m j =
      cornerPosition (cornerParts l (toggle c (singleSelection j))) := by
  rw [rowMask, shift_corner]
  congr 1
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i <;> simp [toggle, cornerParts]

theorem signMask_corner {m r : ℕ} (l : Fin (m + 1) → Bool) (c : Fin r → Bool) :
    cornerPosition (cornerParts l c) + signMask m r =
      cornerPosition (cornerParts (toggle l (singleSelection 0)) c) := by
  rw [signMask, shift_corner]
  congr 1
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i <;> simp [toggle, cornerParts]

theorem invariant_const {n : ℕ} {A : Type} (a : (Fin n → Bool) → A)
    (invariant : ∀ v j, a (toggle v (singleSelection j)) = a v) (v : Fin n → Bool) :
    a v = a (fun _ => false) := by
  classical
  let flag (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)
  have one (s : Finset (Fin n)) : a (flag s) = a (fun _ => false) := by
    induction s using Finset.induction_on with
    | empty =>
      have empty : flag ∅ = fun _ => false := by funext i; simp [flag]
      rw [empty]
    | insert j s notMem ih =>
      have set : flag (insert j s) = toggle (flag s) (singleSelection j) := by
        funext i
        by_cases same : i = j
        · subst i; simp [flag, toggle, singleSelection, notMem]
        · simp [flag, toggle, singleSelection, same]
      rw [set, invariant, ih]
  have repr : v = flag (Finset.univ.filter fun i => v i = true) := by
    funext i
    cases h : v i <;> simp [flag, h]
  rw [repr, one]

end RSGPaper.EIGCornerMasks

end

-- Solutions.Work_EIGGridSemantics
section

set_option autoImplicit false

namespace RSGPaper.EIGGridSemantics

open EIGBinaryAddress EIGCornerMasks EIGIncidence

abbrev Word (n : ℕ) := Fin n → Bool

def high {m : ℕ} (l : Word (m + 1)) : Word m := fun i => l i.succ

def pack {m : ℕ} (sign : Bool) (v : Word m) : Word (m + 1) := Fin.cases sign v

@[simp] theorem high_pack {m : ℕ} (s : Bool) (v : Word m) : high (pack s v) = v := rfl

@[simp] theorem pack_sign {m : ℕ} (s : Bool) (v : Word m) : pack s v 0 = s := rfl

@[simp] theorem pack_parts {m : ℕ} (l : Word (m + 1)) : pack (l 0) (high l) = l := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem toggle_sign {m : ℕ} (l : Word (m + 1)) :
    toggle l (singleSelection 0) = pack (!(l 0)) (high l) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [toggle, singleSelection]
  · simp [toggle, singleSelection, pack, high]

abbrev Grid (m r : ℕ) := Word (m + 1) → Word r → Bool

def dataGrid {m r : ℕ} (data : Fin (2 ^ r) → Fin (2 ^ m) → Bool → Bool) : Grid m r :=
  fun l row => data (equiv r row) (equiv m (high l)) (l 0)

def hit {m r : ℕ} (data a : Grid m r) (l : Word (m + 1)) (row : Word r) : Bool :=
  data l row && (a l row == l 0)

def previous {m r : ℕ} (seen : Grid m r) (l : Word (m + 1)) (row : Word r) : Bool :=
  before (fun i => seen ((equiv (m + 1)).symm i) row) (equiv (m + 1) l)

structure Valid {m r : ℕ} (data a seen : Grid m r) : Prop where
  sameRows : ∀ l row j, a l (toggle row (singleSelection j)) = a l row
  sameSigns : ∀ l row, a (toggle l (singleSelection 0)) row = a l row
  step : ∀ l row, seen l row = (previous seen l row || hit data a l row)
  terminal : ∀ l row, (∀ j, l j = true) → seen l row = true

theorem previous_zero {m r : ℕ} (seen : Grid m r) (l : Word (m + 1)) (row : Word r)
    (zero : number (m + 1) l = 0) : previous seen l row = false := by
  unfold previous before
  split
  · rename_i positive
    change 0 < number (m + 1) l at positive
    omega
  · rfl

theorem previous_mask {m r : ℕ} (seen : Grid m r) (l : Word (m + 1)) (row : Word r)
    (j : Fin (m + 1)) (one : l j = true) (earlier : ∀ i, i < j → l i = false) :
    previous seen l row = seen (flipPrefix l j) row := by
  have predecessor := number_flipPrefix l j one earlier
  unfold previous before
  split
  · apply congrArg (fun bits => seen bits row)
    apply (equiv (m + 1)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change number (m + 1) l - 1 = number (m + 1) (flipPrefix l j)
    omega
  · rename_i notPositive
    change ¬ 0 < number (m + 1) l at notPositive
    omega

theorem constant_assignment {m r : ℕ} {data a seen : Grid m r} (valid : Valid data a seen) :
    ∃ f : Fin (2 ^ m) → Bool, ∀ l row, a l row = f (equiv m (high l)) := by
  let blank : Word r := fun _ => false
  refine ⟨fun v => a (pack false ((equiv m).symm v)) blank, ?_⟩
  intro l row
  have sameRow : a l row = a l blank := invariant_const (a l) (valid.sameRows l) row
  rw [sameRow]
  change a l blank = a (pack false ((equiv m).symm ((equiv m) (high l)))) blank
  rw [Equiv.symm_apply_apply]
  cases value : l 0 with
  | false => rw [← value, pack_parts]
  | true =>
    have flip := valid.sameSigns l blank
    rwa [toggle_sign, value, Bool.not_true, eq_comm] at flip

theorem dataGrid_acceptance {m r : ℕ} (data : Fin (2 ^ r) → Fin (2 ^ m) → Bool → Bool) :
    (∃ a seen, Valid (dataGrid data) a seen) ↔ Accepted data := by
  constructor
  · rintro ⟨a, seen, valid⟩
    obtain ⟨f, agrees⟩ := constant_assignment valid
    refine ⟨f, ?_⟩
    intro rowIndex
    let row := (equiv r).symm rowIndex
    let seenAt (i : Fin (2 ^ (m + 1))) := seen ((equiv (m + 1)).symm i) row
    let hitAt (i : Fin (2 ^ (m + 1))) := hit (dataGrid data) a ((equiv (m + 1)).symm i) row
    have sweep (i : Fin (2 ^ (m + 1))) : seenAt i = (before seenAt i || hitAt i) := by
      have step := valid.step ((equiv (m + 1)).symm i) row
      simpa only [seenAt, hitAt, previous, Equiv.apply_symm_apply] using step
    let endpoint := equiv (m + 1) (fun _ => true)
    have stop : seenAt endpoint = true := by
      simp only [seenAt, endpoint, Equiv.symm_apply_apply]
      exact valid.terminal _ row fun _ => rfl
    rw [prefix_unique hitAt seenAt sweep, summarize_true] at stop
    obtain ⟨i, _, on⟩ := stop
    let l := (equiv (m + 1)).symm i
    refine ⟨equiv m (high l), l 0, ?_⟩
    simpa only [hitAt, hit, dataGrid, l, row, Equiv.apply_symm_apply, Bool.and_eq_true,
      beq_iff_eq, agrees] using on
  · rintro ⟨f, allRows⟩
    let a : Grid m r := fun l _ => f (equiv m (high l))
    let hitAt (row : Word r) (i : Fin (2 ^ (m + 1))) := hit (dataGrid data) a ((equiv (m + 1)).symm i) row
    let seen : Grid m r := fun l row => summarize (hitAt row) (number (m + 1) l + 1)
    refine ⟨a, seen, ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩⟩
    · intro l row
      simp [a, toggle_sign]
    · intro l row
      have step := prefix_step (hitAt row) (equiv (m + 1) l)
      have seenFn : (fun j => summarize (hitAt row) (j.val + 1)) =
          (fun j => seen ((equiv (m + 1)).symm j) row) := by
        funext j
        have h := congrArg Fin.val ((equiv (m + 1)).apply_symm_apply j)
        exact congrArg (fun t => summarize (hitAt row) (t + 1)) h.symm
      rw [seenFn] at step
      simpa only [seen, previous, hitAt, Equiv.symm_apply_apply, equiv_apply_val] using step
    · intro l row allTrue
      obtain ⟨x, sign, inData, matchesSign⟩ := allRows (equiv r row)
      let witness := pack sign ((equiv m).symm x)
      let i := equiv (m + 1) witness
      change summarize (hitAt row) (number (m + 1) l + 1) = true
      apply (summarize_true _ _).mpr
      refine ⟨i, ?_, ?_⟩
      · rw [(number_last_iff l).mpr allTrue]
        exact i.isLt
      · simp [hitAt, i, witness, hit, dataGrid, a, inData, matchesSign]

end RSGPaper.EIGGridSemantics

end

-- Solutions.Work_EIGSiteChecks
section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel EIGGateChains EIGCornerMasks EIGGridSemantics EIGAddressWires
open EIGSyndrome (Position Pair Corner cornerPosition mark)

def fromBool (b : Bool) : Bit := if b then 1 else 0

def toBool (b : Bit) : Bool := decide (b = 1)

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide
@[simp] theorem toBool_zero : toBool 0 = false := rfl
@[simp] theorem toBool_one : toBool 1 = true := rfl
@[simp] theorem fromBool_false : fromBool false = 0 := rfl
@[simp] theorem fromBool_true : fromBool true = 1 := rfl

theorem fromBool_injective : Function.Injective fromBool :=
  fun _ _ eq => (toBool_fromBool _).symm.trans ((congrArg toBool eq).trans (toBool_fromBool _))

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

def orBit (a b : Bit) : Bit := a + b + a * b

theorem toBool_or (a b : Bit) : toBool (orBit a b) = (toBool a || toBool b) := by revert a b; decide

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

theorem toBool_equal (a b : Bit) : toBool (1 + (a + b)) = (toBool a == toBool b) := by revert a b; decide

theorem fromBool_eq_one (b : Bool) : fromBool b = 1 ↔ b = true := by revert b; decide
theorem fromBool_eq_zero (b : Bool) : fromBool b = 0 ↔ b = false := by revert b; decide

def exclusive (p : Pair) : Bit := p.1 + p.2

def nonemptyPair (p : Pair) : Bit := orBit p.1 p.2

def cornerOn {k : ℕ} (p : Position k) : Bit := prefixProduct (fun i => exclusive (p i)) (Fin.last k)

def presentOn {k : ℕ} (p : Position k) : Bit := prefixProduct (fun i => nonemptyPair (p i)) (Fin.last k)

def readCorner {k : ℕ} (p : Position k) : Corner k := fun i => toBool (p i).2

theorem exclusive_iff (p : Pair) : exclusive p = 1 ↔ p = mark (toBool p.2) := by revert p; decide

theorem nonempty_iff (p : Pair) : nonemptyPair p = 1 ↔ p ≠ 0 := by revert p; decide

@[simp] theorem readCorner_cornerPosition {k : ℕ} (c : Corner k) : readCorner (cornerPosition c) = c := by
  funext i
  change toBool (mark (c i)).2 = c i
  cases c i <;> rfl

theorem cornerOn_iff {k : ℕ} (p : Position k) : cornerOn p = 1 ↔ ∃ c, p = cornerPosition c := by
  rw [cornerOn, prefixProduct_one_iff]
  constructor
  · intro all
    exact ⟨readCorner p, funext fun i => (exclusive_iff (p i)).mp (all i i.isLt)⟩
  · rintro ⟨c, rfl⟩ i _
    cases h : c i <;> simp [cornerPosition, h, exclusive, mark]

theorem presentOn_iff {k : ℕ} (p : Position k) : presentOn p = 1 ↔ ∀ i, p i ≠ 0 := by
  rw [presentOn, prefixProduct_one_iff]
  refine ⟨fun all i => (nonempty_iff (p i)).mp (all i i.isLt), fun all i _ => (nonempty_iff (p i)).mpr (all i)⟩

theorem cornerOn_off {k : ℕ} (p : Position k) (noncorner : ¬ ∃ c, p = cornerPosition c) : cornerOn p = 0 := by
  rcases bit_zero_or_one (cornerOn p) with zero | one
  · exact zero
  · exact (noncorner ((cornerOn_iff p).mp one)).elim

theorem presentOn_off {k : ℕ} (p : Position k) (zero : ∃ i, p i = 0) : presentOn p = 0 := by
  rcases bit_zero_or_one (presentOn p) with off | on
  · exact off
  · obtain ⟨i, hi⟩ := zero
    exact (((presentOn_iff p).mp on) i hi).elim

def digits {m r : ℕ} (p : Position ((m + 1) + r)) : Bits (m + 1) := fun i => (p (i.castAdd r)).2

theorem digits_corner {m r : ℕ} (l : Word (m + 1)) (row : Word r) (i : Fin (m + 1)) :
    digits (cornerPosition (cornerParts l row)) i = fromBool (l i) := by
  change (mark ((cornerParts l row) (i.castAdd r))).2 = fromBool (l i)
  simp [cornerParts]
  cases l i <;> rfl

def previousBit {m r : ℕ} (p : Position ((m + 1) + r)) (reads : Bits (m + 1)) : Bit :=
  prefixSum (fun j => firstOne (digits p) j * reads j) (Fin.last (m + 1))

theorem previous_reads {m r : ℕ} (s : Grid m r) (l : Word (m + 1)) (row : Word r)
    (reads : Bits (m + 1)) (copied : ∀ j, reads j = fromBool (s (EIGBinaryAddress.flipPrefix l j) row)) :
    previousBit (cornerPosition (cornerParts l row)) reads = fromBool (previous s l row) := by
  let p := cornerPosition (cornerParts l row)
  change previousBit p reads = _
  by_cases isZero : EIGBinaryAddress.number (m + 1) l = 0
  · have digitsZero (j : Fin (m + 1)) : digits p j = 0 := by
      change digits (cornerPosition (cornerParts l row)) j = 0
      rw [digits_corner, (EIGBinaryAddress.number_eq_zero_iff l).mp isZero j]
      rfl
    rw [previousBit, firstOne_sum_empty _ _ digitsZero, previous_zero s l row isZero]
    rfl
  · obtain ⟨j, on, earlier⟩ := EIGBinaryAddress.exists_first_true l (Nat.pos_of_ne_zero isZero)
    have digitOn : digits p j = 1 := by
      change digits (cornerPosition (cornerParts l row)) j = 1
      rw [digits_corner, on]
      rfl
    have beforeZero (i : Fin (m + 1)) (prior : i < j) : digits p i = 0 := by
      change digits (cornerPosition (cornerParts l row)) i = 0
      rw [digits_corner, earlier i prior]
      rfl
    rw [previousBit, firstOne_sum_selected _ _ j digitOn beforeZero, copied, previous_mask s l row j on earlier]

end RSGPaper.EIGSiteChecks

end

-- Solutions.Work_EIGGridCircuit
section

set_option autoImplicit false

namespace RSGPaper.EIGGridCircuit

open EIGAmbientLabel EIGQuadraticGates EIGGateChains EIGSiteChecks
open EIGSyndrome (Position)

abbrev Width (k l : ℕ) := 19 + (5 * k + (4 * l + (2 * (k + 1) + 3 * (l + 1))))

abbrev Indices (k l : ℕ) :=
  Fin 19 ⊕ (Fin 5 × Fin k) ⊕ (Fin 4 × Fin l) ⊕ (Fin 2 × Fin (k + 1)) ⊕ (Fin 3 × Fin (l + 1))

def indexEquiv (k l : ℕ) : Indices k l ≃ Fin (Width k l) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
        finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def fixed (k l : ℕ) (i : Fin 19) : Fin (Width k l) := indexEquiv k l (.inl i)

def atPosition {k : ℕ} (l : ℕ) (tag : Fin 5) (i : Fin k) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inl (tag, i)))

def atLiteral {l : ℕ} (k : ℕ) (tag : Fin 4) (i : Fin l) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inr (.inl (tag, i))))

def positionPrefix {k : ℕ} (l : ℕ) (tag : Fin 2) (i : Fin (k + 1)) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inr (.inr (.inl (tag, i)))))

def literalPrefix {l : ℕ} (k : ℕ) (tag : Fin 3) (i : Fin (l + 1)) : Fin (Width k l) :=
  indexEquiv k l (.inr (.inr (.inr (.inr (tag, i)))))

abbrev marker (k l : ℕ) := fixed k l 0
abbrev output (k l : ℕ) := fixed k l 1
abbrev assignment (k l : ℕ) := fixed k l 2
abbrev seen (k l : ℕ) := fixed k l 3

def address {k : ℕ} (l : ℕ) (i : Fin k × Bool) : Fin (Width k l) :=
  atPosition l (if i.2 then 1 else 0) i.1

abbrev read {l : ℕ} (k : ℕ) (i : Fin l) := atLiteral k 0 i

def positionGates {k : ℕ} (l : ℕ) (i : Fin k) : List (Gate (Width k l)) :=
  [ .xor (atPosition l 2 i) (atPosition l 0 i) (atPosition l 1 i)
  , .and (atPosition l 3 i) (atPosition l 0 i) (atPosition l 1 i)
  , .xor (atPosition l 4 i) (atPosition l 2 i) (atPosition l 3 i)
  , .and (positionPrefix l 0 i.succ) (positionPrefix l 0 i.castSucc) (atPosition l 2 i)
  , .and (positionPrefix l 1 i.succ) (positionPrefix l 1 i.castSucc) (atPosition l 4 i) ]

def literalGates (m r : ℕ) (i : Fin (m + 1)) : List (Gate (Width ((m + 1) + r) (m + 1))) :=
  let k := (m + 1) + r
  let l := m + 1
  let digit := atPosition l 1 (i.castAdd r)
  [ .xor (atLiteral k 1 i) (marker k l) digit
  , .and (atLiteral k 2 i) (literalPrefix k 0 i.castSucc) digit
  , .and (atLiteral k 3 i) (atLiteral k 2 i) (read k i)
  , .and (literalPrefix k 0 i.succ) (literalPrefix k 0 i.castSucc) (atLiteral k 1 i)
  , .and (literalPrefix k 1 i.succ) (literalPrefix k 1 i.castSucc) digit
  , .xor (literalPrefix k 2 i.succ) (literalPrefix k 2 i.castSucc) (atLiteral k 3 i) ]

def staticGates (m r : ℕ) : List (Gate (Width ((m + 1) + r) (m + 1))) :=
  let k := (m + 1) + r
  let l := m + 1
  let f := fixed k l
  let corner := positionPrefix l 0 (Fin.last k)
  let present := positionPrefix l 1 (Fin.last k)
  let last := literalPrefix k 1 (Fin.last l)
  let previous := literalPrefix k 2 (Fin.last l)
  let sign := atPosition l 1 ((0 : Fin l).castAdd r)
  [ .zero (f 4)
  , .xor (positionPrefix l 0 0) (f 0) (f 4)
  , .xor (positionPrefix l 1 0) (f 0) (f 4)
  , .xor (literalPrefix k 0 0) (f 0) (f 4)
  , .xor (literalPrefix k 1 0) (f 0) (f 4)
  , .zero (literalPrefix k 2 0)
  , .xor (f 5) (f 0) corner
  , .and (f 6) present (f 5)
  , .and (f 7) (f 6) (f 1)
  , .zero (f 7)
  , .xor (f 8) (f 2) sign
  , .xor (f 9) (f 0) (f 8)
  , .and (f 10) (f 1) (f 9)
  , .and (f 11) (f 10) previous
  , .xor (f 12) (f 10) previous
  , .xor (f 13) (f 12) (f 11)
  , .xor (f 14) (f 3) (f 13)
  , .and (f 15) corner (f 14)
  , .zero (f 15)
  , .xor (f 16) (f 0) (f 3)
  , .and (f 17) corner last
  , .and (f 18) (f 17) (f 16)
  , .zero (f 18) ]

def gates (m r : ℕ) : List (Gate (Width ((m + 1) + r) (m + 1))) :=
  staticGates m r ++ (List.finRange ((m + 1) + r)).flatMap (positionGates (m + 1)) ++
    (List.finRange (m + 1)).flatMap (literalGates m r)

def gridRule (m r : ℕ) : Rule (Width ((m + 1) + r) (m + 1)) (gates m r).length :=
  gateRule (marker ((m + 1) + r) (m + 1)) (output ((m + 1) + r) (m + 1)) (gates m r).get

def proposed {m r : ℕ} (p : Position ((m + 1) + r)) (out a : Bit) (reads : Bits (m + 1)) : Bit :=
  orBit (out * (1 + (a + digits p 0))) (previousBit p reads)

def LocalTests {m r : ℕ} (p : Position ((m + 1) + r)) (out a scan : Bit) (reads : Bits (m + 1)) : Prop :=
  (presentOn p * (1 + cornerOn p)) * out = 0 ∧
    cornerOn p * (scan + proposed p out a reads) = 0 ∧
    (cornerOn p * prefixProduct (digits p) (Fin.last (m + 1))) * (1 + scan) = 0

end RSGPaper.EIGGridCircuit

end

-- Solutions.Work_EIGGridEvaluation
section

set_option autoImplicit false

namespace RSGPaper.EIGGridCircuit

open EIGAmbientLabel EIGQuadraticGates EIGGateChains EIGSiteChecks
open EIGSyndrome (Position)

abbrev GridWidth (m r : ℕ) := Width ((m + 1) + r) (m + 1)

structure Input (m r : ℕ) where
  site : Position ((m + 1) + r)
  out : Bit
  assign : Bit
  scan : Bit
  copies : Bits (m + 1)

def fixedValue {m r : ℕ} (a : Input m r) : Fin 19 → Bit :=
  let corner := cornerOn a.site
  let present := presentOn a.site
  let previous := previousBit a.site a.copies
  let hit := a.out * (1 + (a.assign + digits a.site 0))
  let last := prefixProduct (digits a.site) (Fin.last (m + 1))
  ![1, a.out, a.assign, a.scan, 0, 1 + corner, present * (1 + corner),
    (present * (1 + corner)) * a.out, a.assign + digits a.site 0, 1 + (a.assign + digits a.site 0),
    hit, hit * previous, hit + previous, orBit hit previous, a.scan + orBit hit previous,
    corner * (a.scan + orBit hit previous), 1 + a.scan, corner * last, (corner * last) * (1 + a.scan)]

def positionValue {m r : ℕ} (a : Input m r) (tag : Fin 5) (i : Fin ((m + 1) + r)) : Bit :=
  let p := a.site i
  ![p.1, p.2, exclusive p, p.1 * p.2, nonemptyPair p] tag

def literalValue {m r : ℕ} (a : Input m r) (tag : Fin 4) (i : Fin (m + 1)) : Bit :=
  ![a.copies i, 1 + digits a.site i, firstOne (digits a.site) i, firstOne (digits a.site) i * a.copies i] tag

def positionPrefixValue {m r : ℕ} (a : Input m r) (tag : Fin 2) (i : Fin (((m + 1) + r) + 1)) : Bit :=
  ![prefixProduct (fun j => exclusive (a.site j)) i, prefixProduct (fun j => nonemptyPair (a.site j)) i] tag

def literalPrefixValue {m r : ℕ} (a : Input m r) (tag : Fin 3) (i : Fin ((m + 1) + 1)) : Bit :=
  ![prefixProduct (fun j => 1 + digits a.site j) i, prefixProduct (digits a.site) i,
    prefixSum (fun j => firstOne (digits a.site) j * a.copies j) i] tag

def evaluate {m r : ℕ} (a : Input m r) : Bits (GridWidth m r) := fun j =>
  match (indexEquiv ((m + 1) + r) (m + 1)).symm j with
  | .inl i => fixedValue a i
  | .inr (.inl (t, i)) => positionValue a t i
  | .inr (.inr (.inl (t, i))) => literalValue a t i
  | .inr (.inr (.inr (.inl (t, i)))) => positionPrefixValue a t i
  | .inr (.inr (.inr (.inr (t, i)))) => literalPrefixValue a t i

@[simp] theorem evaluate_fixed {m r : ℕ} (a : Input m r) (i : Fin 19) :
    evaluate a (fixed ((m + 1) + r) (m + 1) i) = fixedValue a i := by simp [evaluate, fixed]

@[simp] theorem evaluate_position {m r : ℕ} (a : Input m r) (t : Fin 5) (i : Fin ((m + 1) + r)) :
    evaluate a (atPosition (m + 1) t i) = positionValue a t i := by simp [evaluate, atPosition]

@[simp] theorem evaluate_literal {m r : ℕ} (a : Input m r) (t : Fin 4) (i : Fin (m + 1)) :
    evaluate a (atLiteral ((m + 1) + r) t i) = literalValue a t i := by simp [evaluate, atLiteral]

@[simp] theorem evaluate_positionPrefix {m r : ℕ} (a : Input m r) (t : Fin 2) (i : Fin (((m + 1) + r) + 1)) :
    evaluate a (positionPrefix (m + 1) t i) = positionPrefixValue a t i := by simp [evaluate, positionPrefix]

@[simp] theorem evaluate_literalPrefix {m r : ℕ} (a : Input m r) (t : Fin 3) (i : Fin ((m + 1) + 1)) :
    evaluate a (literalPrefix ((m + 1) + r) t i) = literalPrefixValue a t i := by simp [evaluate, literalPrefix]

@[simp] theorem evaluate_marker {m r : ℕ} (a : Input m r) :
    evaluate a (marker ((m + 1) + r) (m + 1)) = 1 := evaluate_fixed a 0

@[simp] theorem evaluate_out {m r : ℕ} (a : Input m r) :
    evaluate a (output ((m + 1) + r) (m + 1)) = a.out := evaluate_fixed a 1

@[simp] theorem evaluate_assign {m r : ℕ} (a : Input m r) :
    evaluate a (assignment ((m + 1) + r) (m + 1)) = a.assign := evaluate_fixed a 2

@[simp] theorem evaluate_seen {m r : ℕ} (a : Input m r) :
    evaluate a (seen ((m + 1) + r) (m + 1)) = a.scan := evaluate_fixed a 3

@[simp] theorem evaluate_read {m r : ℕ} (a : Input m r) (i : Fin (m + 1)) :
    evaluate a (read ((m + 1) + r) i) = a.copies i := evaluate_literal a 0 i

@[simp] theorem evaluate_address {m r : ℕ} (a : Input m r) (i : Fin ((m + 1) + r) × Bool) :
    evaluate a (address (m + 1) i) = EIGAddressWires.bitAt a.site i := by
  obtain ⟨j, b⟩ := i
  cases b <;> simp [address, positionValue, EIGAddressWires.bitAt, EIGSyndrome.chosenBit]

theorem gatesParts {m r : ℕ} (a : Bits (GridWidth m r)) :
    (∀ g ∈ gates m r, Holds a g) ↔
      (∀ g ∈ staticGates m r, Holds a g) ∧
      (∀ i g, g ∈ positionGates (m + 1) i → Holds a g) ∧
      (∀ i g, g ∈ literalGates m r i → Holds a g) := by
  simp only [gates, List.forall_mem_append, List.forall_mem_flatMap, List.mem_finRange,
    true_implies, and_assoc]

theorem flags_equiv {m r : ℕ} (a : Bits (GridWidth m r))
    (marked : a (marker ((m + 1) + r) (m + 1)) = 1) :
    (gridRule m r).flags.value a a = 0 ↔ ∀ g ∈ gates m r, Holds a g := by
  rw [gridRule, flags_iff _ _ _ _ marked]
  constructor
  · intro all g member
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
    exact all i
  · exact fun all i => all _ (List.get_mem _ _)

theorem evaluation_holds {m r : ℕ} (a : Input m r)
    (tests : LocalTests a.site a.out a.assign a.scan a.copies) :
    ∀ g ∈ gates m r, Holds (evaluate a) g := by
  apply (gatesParts (evaluate a)).mpr
  refine ⟨?_, ?_, ?_⟩
  · simpa [staticGates, Holds, fixedValue, positionValue, literalPrefixValue,
      positionPrefixValue, LocalTests, proposed, previousBit, digits, cornerOn, presentOn, orBit] using tests
  · intro i
    simp [positionGates, Holds, positionValue, positionPrefixValue, exclusive,
      nonemptyPair, orBit, prefixProduct_succ]
  · intro i
    simp [literalGates, Holds, fixedValue, positionValue, literalValue,
      literalPrefixValue, firstOne, digits, prefixProduct_succ, prefixSum_succ]

end RSGPaper.EIGGridCircuit

end

-- Solutions.Work_EIGGridSoundness
section

set_option autoImplicit false

namespace RSGPaper.EIGGridCircuit

open EIGAmbientLabel EIGQuadraticGates EIGGateChains EIGSiteChecks
open EIGSyndrome (Position)

theorem tests_of_gates {m r : ℕ} (a : Bits (GridWidth m r)) (p : Position ((m + 1) + r))
    (marked : a (marker ((m + 1) + r) (m + 1)) = 1)
    (located : ∀ i, a (address (m + 1) i) = EIGAddressWires.bitAt p i)
    (all : ∀ g ∈ gates m r, Holds a g) :
    LocalTests p (a (output ((m + 1) + r) (m + 1))) (a (assignment ((m + 1) + r) (m + 1)))
      (a (seen ((m + 1) + r) (m + 1))) (fun i => a (read ((m + 1) + r) i)) := by
  let k := (m + 1) + r
  let l := m + 1
  let f := fixed k l
  let copies : Bits l := fun i => a (read k i)
  obtain ⟨main, positions, literals⟩ := (gatesParts a).mp all
  simp only [staticGates, List.forall_mem_cons, Holds] at main
  simp only [positionGates, List.forall_mem_cons, Holds] at positions
  simp only [literalGates, List.forall_mem_cons, Holds] at literals
  obtain ⟨zero, cornerStart, presentStart, earlierStart, lastStart, prevStart,
    notCorner, bad, outGate, outAssert, mismatchSign, matchSign, hitGate, overlapGate, xorGate,
    nextGate, scanGate, scanGuard, scanAssert, notSeen, terminalGate, terminalGuard, terminalAssert⟩ := main
  have left (i : Fin k) : a (atPosition l 0 i) = (p i).1 := located (i, false)
  have right (i : Fin k) : a (atPosition l 1 i) = (p i).2 := located (i, true)
  have excl (i : Fin k) : a (atPosition l 2 i) = exclusive (p i) := by
    rw [(positions i).1, left i, right i]
    rfl
  have both (i : Fin k) : a (atPosition l 3 i) = (p i).1 * (p i).2 := by
    rw [(positions i).2.1, left i, right i]
  have present (i : Fin k) : a (atPosition l 4 i) = nonemptyPair (p i) := by
    rw [(positions i).2.2.1, excl i, both i]
    rfl
  have digit (i : Fin l) : a (atPosition l 1 (i.castAdd r)) = digits p i := right (i.castAdd r)
  have cornerPrefix : (fun i => a (positionPrefix l 0 i)) = prefixProduct (fun j => exclusive (p j)) := by
    apply product_eq_of_steps
    · rw [cornerStart, marked, zero, add_zero]
    · intro i
      rw [(positions i).2.2.2.1, excl i]
  have presentPrefix : (fun i => a (positionPrefix l 1 i)) = prefixProduct (fun j => nonemptyPair (p j)) := by
    apply product_eq_of_steps
    · rw [presentStart, marked, zero, add_zero]
    · intro i
      rw [(positions i).2.2.2.2.1, present i]
  have earlierPrefix : (fun i => a (literalPrefix k 0 i)) = prefixProduct (fun j => 1 + digits p j) := by
    apply product_eq_of_steps
    · rw [earlierStart, marked, zero, add_zero]
    · intro i
      rw [(literals i).2.2.2.1, (literals i).1, marked, digit i]
  have lastPrefix : (fun i => a (literalPrefix k 1 i)) = prefixProduct (digits p) := by
    apply product_eq_of_steps
    · rw [lastStart, marked, zero, add_zero]
    · intro i
      rw [(literals i).2.2.2.2.1, digit i]
  have pivot (i : Fin l) : a (atLiteral k 2 i) = firstOne (digits p) i := by
    rw [(literals i).2.1, digit i, firstOne]
    rw [show a (literalPrefix k 0 i.castSucc) = _ from congrFun earlierPrefix i.castSucc]
  have prevPrefix : (fun i => a (literalPrefix k 2 i)) = prefixSum (fun j => firstOne (digits p) j * copies j) := by
    apply sum_eq_of_steps _ _ prevStart
    intro i
    rw [(literals i).2.2.2.2.2.1, (literals i).2.2.1, pivot i]
  have corner : a (positionPrefix l 0 (Fin.last k)) = cornerOn p := congrFun cornerPrefix _
  have nonempty : a (positionPrefix l 1 (Fin.last k)) = presentOn p := congrFun presentPrefix _
  have previous : a (literalPrefix k 2 (Fin.last l)) = previousBit p copies := congrFun prevPrefix _
  have last : a (literalPrefix k 1 (Fin.last l)) = prefixProduct (digits p) (Fin.last l) := congrFun lastPrefix _
  have hit : a (f 10) = a (output k l) * (1 + (a (assignment k l) + digits p 0)) := by
    rw [hitGate, matchSign, mismatchSign, marked, digit 0]
  have next : a (f 13) = proposed p (a (output k l)) (a (assignment k l)) copies := by
    rw [nextGate, xorGate, overlapGate, hit, previous]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [outGate, bad, notCorner, nonempty, corner, marked] at outAssert
    exact outAssert
  · rw [scanGuard, scanGate, corner, next] at scanAssert
    exact scanAssert
  · have h := terminalAssert.1
    rw [terminalGuard, terminalGate, notSeen, corner, last, marked] at h
    exact h

end RSGPaper.EIGGridCircuit

end

-- Solutions.Work_EIGKernelProjection
section

set_option autoImplicit false

namespace RSGPaper.EIGKernel

open EIGAmbientLabel EIGOrderedClosure
open EIGSyndrome (Position syndrome)

variable {k w z d : ℕ} {R : Rule w z}

def evalAt (i : Site k) : (Site k → Label R d) →* Label R d where
  toFun g := g i
  map_one' := rfl
  map_mul' _ _ := rfl

def localGroup (T : TapLayout k d) (wires : List (Wire k w)) : Subgroup (Label R d) :=
  (kernel T wires).map (evalAt 0)

theorem mem_localGroup_iff (T : TapLayout k d) (wires : List (Wire k w))
    (i : Site k) (a : Label R d) :
    a ∈ localGroup T wires ↔ ∃ g : Site k → Label R d, Allowed T wires g ∧ g i = a := by
  change (∃ g : Site k → Label R d, Allowed T wires g ∧ g 0 = a) ↔ _
  constructor
  · rintro ⟨g, allowed, value⟩
    refine ⟨fun j => g (j + -i), allowed.translate (-i), ?_⟩
    change g (i + -i) = a
    rw [add_neg_cancel, value]
  · rintro ⟨g, allowed, value⟩
    refine ⟨fun j => g (j + i), allowed.translate i, ?_⟩
    change g (0 + i) = a
    rw [zero_add, value]

abbrev Local (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w)) :=
  ↥(localGroup (R := R) T wires)

def forgetLocal (T : TapLayout k d) (wires : List (Wire k w)) :
    (Site k → Local R T wires) →* (Site k → Label R d) where
  toFun g i := (g i).val
  map_one' := rfl
  map_mul' _ _ := rfl

def regularKernel (T : TapLayout k d) (wires : List (Wire k w)) :
    Subgroup (Site k → Local R T wires) := (kernel T wires).comap (forgetLocal T wires)

theorem regularKernel_pairClosed (T : TapLayout k d) (wires : List (Wire k w)) :
    PairClosed (regularKernel (R := R) T wires) := by
  intro g matches_
  apply kernel_pairClosed T wires (forgetLocal T wires g)
  intro i j
  obtain ⟨b, inKernel, left, right⟩ := matches_ i j
  exact ⟨forgetLocal T wires b, inKernel, congrArg Subtype.val left, congrArg Subtype.val right⟩

def liftAllowed {T : TapLayout k d} {wires : List (Wire k w)} {g : Site k → Label R d}
    (allowed : Allowed T wires g) (i : Site k) : Local R T wires :=
  ⟨g i, (mem_localGroup_iff T wires i (g i)).mpr ⟨g, allowed, rfl⟩⟩

theorem liftAllowed_mem {T : TapLayout k d} {wires : List (Wire k w)} {g : Site k → Label R d}
    (allowed : Allowed T wires g) : liftAllowed allowed ∈ regularKernel T wires := allowed

theorem regularKernel_projects (T : TapLayout k d) (wires : List (Wire k w))
    (i : Site k) (a : Local R T wires) :
    ∃ g ∈ regularKernel T wires, g i = a := by
  obtain ⟨g, allowed, value⟩ := (mem_localGroup_iff T wires i a.val).mp a.property
  exact ⟨liftAllowed allowed, liftAllowed_mem allowed, Subtype.ext value⟩

/-- A central correction whose tap array realizes its parity gives a legal tuple in both halves. -/
theorem centralTuple_allowed (T : TapLayout k d) (wires : List (Wire k w))
    (a : EIGSyndrome.Array k) (y : Position k → ZMod 4)
    (aligned : ∀ p, parity (y p) = syndrome k a p) :
    Allowed (R := R) T wires (fun i => central (fun t => a (i.1 + T.offset t)) (y i.1) 0) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro wire _ _ _
    change wire.test 0 = 0
    exact map_zero _
  · intro p h t
    change a (p + T.offset t) = a (p + T.offset t + T.offset T.origin)
    rw [T.origin_zero, add_zero]
  · intro p h
    change parity (y p) = tapSum T (fun t => a (p + T.offset t))
    rw [aligned, T.expands]
    rfl

end RSGPaper.EIGKernel

end

-- Solutions.Work_EIGShiftConditions
section

set_option autoImplicit false

namespace RSGPaper.EIGShiftConditions

open EIGAmbientLabel EIGKernel
open EIGSyndrome (Position syndrome)

variable {k w z d : ℕ} {R : Rule w z}

def phase (h : Bit) : ZMod 4 := if h = 0 then 1 else -1

@[simp] theorem phase_zero : phase 0 = 1 := rfl

theorem phase_add (h j : Bit) : phase (h + j) = phase h * phase j := by
  revert h j
  decide

theorem half_eq_or_flip (h j : Bit) : j = h ∨ j = h + 1 := by
  revert h j
  decide

theorem half_zero_or_one (h : Bit) : h = 0 ∨ h = 1 := by revert h; decide

def delta (v : Position k → ZMod 4) (a : Site k) (p : Position k) (h : Bit) : ZMod 4 :=
  phase h * (phase a.2 * v (p + a.1) - v p)

@[simp] theorem delta_zero (v : Position k → ZMod 4) (p : Position k) (h : Bit) :
    delta v 0 p h = 0 := by
  change phase h * (phase 0 * v (p + 0) - v p) = 0
  simp

theorem delta_compose (v : Position k → ZMod 4) (a b : Site k) (p : Position k) (h : Bit) :
    delta v a (p + b.1) (h + b.2) + delta v b p h = delta v (b + a) p h := by
  change phase (h + b.2) * (phase a.2 * v (p + b.1 + a.1) - v (p + b.1)) +
    phase h * (phase b.2 * v (p + b.1) - v p) =
    phase h * (phase (b.2 + a.2) * v (p + (b.1 + a.1)) - v p)
  rw [phase_add h b.2, phase_add b.2 a.2, add_assoc p b.1 a.1]
  ring

/-- The half-to-half difference of the mod-four coordinate records the position shift. -/
structure Permits (T : TapLayout k d) (wires : List (Wire k w)) (v : Position k → ZMod 4)
    (a : Site k) (g : Site k → Label R d) : Prop where
  bits_agree : ∀ p h j, (g (p, h)).bits = (g (p, j)).bits
  y_difference : ∀ p h, (g (p, h + 1)).y - (g (p, h)).y = delta v a p h
  flags_agree : ∀ p h j, (g (p, h)).flags = (g (p, j)).flags
  wire_zero : ∀ wire ∈ wires, ∀ p h,
    wire.test ((g (p, h)).bits, (g (p + wire.offset, h)).bits) = 0
  tap_reads : ∀ p h i, (g (p, h)).tap i = (g (p + T.offset i, h)).tap T.origin
  parity_eq : ∀ p h, parity (g (p, h)).y = tapSum T (g (p, h)).tap

theorem permits_zero_iff {T : TapLayout k d} {wires : List (Wire k w)}
    {v : Position k → ZMod 4} {g : Site k → Label R d} :
    Permits T wires v 0 g ↔ Allowed T wires g := by
  constructor
  · intro permits
    refine ⟨permits.bits_agree, ?_, permits.flags_agree, permits.wire_zero,
      permits.tap_reads, permits.parity_eq⟩
    intro p h j
    rcases half_eq_or_flip h j with rfl | rfl
    · rfl
    · exact ((sub_eq_zero.mp ((permits.y_difference p h).trans (delta_zero v p h))).symm)
  · intro allowed
    refine ⟨allowed.bits_agree, ?_, allowed.flags_agree, allowed.wire_zero,
      allowed.tap_reads, allowed.parity_eq⟩
    intro p h
    rw [allowed.y_agree p (h + 1) h, sub_self, delta_zero]

theorem Permits.compose {T : TapLayout k d} {wires : List (Wire k w)} {v : Position k → ZMod 4}
    {a b : Site k} {g f : Site k → Label R d}
    (left : Permits T wires v a g) (right : Permits T wires v b f) :
    Permits T wires v (b + a) (fun i => g (i + b) * f i) := by
  constructor
  · intro p h j
    change (g (p + b.1, h + b.2) * f (p, h)).bits = (g (p + b.1, j + b.2) * f (p, j)).bits
    simp only [mul_bits, left.bits_agree (p + b.1) (h + b.2) (j + b.2), right.bits_agree p h j]
  · intro p h
    have rearr : h + 1 + b.2 = h + b.2 + 1 := by abel
    change (g (p + b.1, h + 1 + b.2) * f (p, h + 1)).y -
      (g (p + b.1, h + b.2) * f (p, h)).y = delta v (b + a) p h
    rw [rearr]
    simp only [mul_y, left.bits_agree (p + b.1) (h + b.2 + 1) (h + b.2),
      right.bits_agree p (h + 1) h]
    calc
      _ = ((g (p + b.1, h + b.2 + 1)).y - (g (p + b.1, h + b.2)).y) +
            ((f (p, h + 1)).y - (f (p, h)).y) := by abel
      _ = _ := by
        rw [left.y_difference, right.y_difference, delta_compose]
  · intro p h j
    change (g (p + b.1, h + b.2) * f (p, h)).flags = (g (p + b.1, j + b.2) * f (p, j)).flags
    simp only [mul_flags, left.flags_agree (p + b.1) (h + b.2) (j + b.2), right.flags_agree p h j,
      left.bits_agree (p + b.1) (h + b.2) (j + b.2), right.bits_agree p h j]
  · intro wire member p h
    have rearr : p + wire.offset + b.1 = p + b.1 + wire.offset := by abel
    change wire.test (((g (p + b.1, h + b.2)).bits, (g (p + wire.offset + b.1, h + b.2)).bits) +
      ((f (p, h)).bits, (f (p + wire.offset, h)).bits)) = 0
    rw [rearr, map_add, left.wire_zero wire member, right.wire_zero wire member, add_zero]
  · intro p h i
    have rearr : p + T.offset i + b.1 = p + b.1 + T.offset i := by abel
    change (g (p + b.1, h + b.2) * f (p, h)).tap i =
      (g (p + T.offset i + b.1, h + b.2) * f (p + T.offset i, h)).tap T.origin
    rw [rearr]
    simp only [mul_tap, Pi.add_apply, left.tap_reads (p + b.1) (h + b.2) i, right.tap_reads p h i]
  · intro p h
    change parity (g (p + b.1, h + b.2) * f (p, h)).y = tapSum T (g (p + b.1, h + b.2) * f (p, h)).tap
    simp only [mul_parity, mul_tap, tapSum_add, left.parity_eq, right.parity_eq]

end RSGPaper.EIGShiftConditions

end

-- Solutions.Work_EIGShiftAction
section

set_option autoImplicit false

namespace RSGPaper.EIGShiftAction

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftConditions
open EIGSyndrome (Position)

variable {k w z d : ℕ} {R : Rule w z}

def shiftedAt {I L : Type} [AddCommGroup I] [Group L] (a : I) (g : I → L) : Equiv.Perm (I × L) where
  toFun x := (x.1 + a, g x.1 * x.2)
  invFun x := (x.1 - a, (g (x.1 - a))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem shiftedAt_apply {I L : Type} [AddCommGroup I] [Group L] (a : I) (g : I → L) (x : I × L) :
    shiftedAt a g x = (x.1 + a, g x.1 * x.2) := rfl

theorem shiftedAt_zero {I L : Type} [AddCommGroup I] [Group L] (g : I → L) :
    shiftedAt 0 g = leftAt g := by ext x <;> simp

theorem shiftedAt_mul {I L : Type} [AddCommGroup I] [Group L] (a b : I) (g f : I → L) :
    shiftedAt a g * shiftedAt b f = shiftedAt (b + a) (fun i => g (i + b) * f i) := by
  apply Equiv.ext
  intro x
  change shiftedAt a g (shiftedAt b f x) = _
  simp [add_assoc, mul_assoc]

variable {T : TapLayout k d} {wires : List (Wire k w)}

abbrev Points (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w)) :=
  Site k × Local R T wires

def Eligible (v : Position k → ZMod 4) (f : Equiv.Perm (Points R T wires)) : Prop :=
  ∃ (a : Site k) (g : Site k → Local R T wires),
    Permits T wires v a (forgetLocal T wires g) ∧ f = shiftedAt a g

def HasShifts (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w))
    (v : Position k → ZMod 4) : Prop :=
  ∀ a : Site k, ∃ g : Site k → Local R T wires, Permits T wires v a (forgetLocal T wires g)

theorem eligible_kernel (v : Position k → ZMod 4) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) : Eligible v (leftAt g) :=
  ⟨0, g, permits_zero_iff.mpr ok, (shiftedAt_zero g).symm⟩

theorem eligible_mul {v : Position k → ZMod 4} {g f : Equiv.Perm (Points R T wires)}
    (left : Eligible v g) (right : Eligible v f) : Eligible v (g * f) := by
  obtain ⟨a, p, hp, rfl⟩ := left
  obtain ⟨b, q, hq, rfl⟩ := right
  exact ⟨b + a, fun i => p (i + b) * q i, hp.compose hq, shiftedAt_mul a b p q⟩

theorem eligible_posFixed {v : Position k → ZMod 4} {f : Equiv.Perm (Points R T wires)}
    (member : Eligible v f) (fixed : ∀ x, (f x).1 = x.1) :
    ∃ g ∈ regularKernel T wires, f = leftAt g := by
  obtain ⟨a, p, hp, rfl⟩ := member
  have atZero := fixed (0, 1)
  change 0 + a = 0 at atZero
  have zero : a = 0 := by simpa using atZero
  subst a
  exact ⟨p, permits_zero_iff.mp hp, shiftedAt_zero p⟩

def action (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    Subgroup (Equiv.Perm (Points R T wires)) where
  carrier := {g | Eligible v g}
  one_mem' := by
    have identity : leftAt (1 : Site k → Local R T wires) = 1 := by
      apply Equiv.ext
      intro x
      simp
    rw [← identity]
    exact eligible_kernel v 1 (regularKernel T wires).one_mem
  mul_mem' := eligible_mul
  inv_mem' {f} member := by
    change Eligible v f at member
    change Eligible v f⁻¹
    have represented := member
    obtain ⟨a, p, _, form⟩ := represented
    obtain ⟨q, hq⟩ := shifts (-a)
    let undo := shiftedAt (-a) q
    have legal : Eligible v undo := ⟨-a, q, hq, rfl⟩
    have fixed (x : Points R T wires) : ((f * undo) x).1 = x.1 := by
      rw [form]
      change (shiftedAt a p (shiftedAt (-a) q x)).1 = x.1
      simp [add_assoc]
    obtain ⟨g, hg, product⟩ := eligible_posFixed (eligible_mul member legal) fixed
    have auxiliary := eligible_kernel v g⁻¹ ((regularKernel T wires).inv_mem hg)
    have invLabel : (leftAt g : Equiv.Perm (Points R T wires)) * leftAt g⁻¹ = 1 := by
      apply Equiv.ext
      intro x
      change leftAt g (leftAt g⁻¹ x) = x
      simp [← mul_assoc]
    have inverse : f⁻¹ = undo * leftAt g⁻¹ := by
      apply mul_left_cancel (a := f)
      rw [mul_inv_cancel, ← mul_assoc, product, invLabel]
    rw [inverse]
    exact eligible_mul legal auxiliary

theorem action_positions (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    TranslatesPositions (I := Multiplicative (Site k)) (action v shifts) := by
  intro f member
  obtain ⟨a, p, _, rfl⟩ := (show Eligible v f from member)
  refine ⟨Multiplicative.ofAdd a, ?_⟩
  intro x
  change Multiplicative.toAdd x.1 + a = a + Multiplicative.toAdd x.1
  exact add_comm _ _

theorem action_kernel (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    IsPositionKernel (action v shifts) (regularKernel T wires) :=
  ⟨fun _ member fixed => eligible_posFixed member fixed, fun g ok => eligible_kernel v g ok⟩

theorem action_closed (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    closure (action v shifts) = action v shifts :=
  closed_of_pairClosed_kernel (I := Multiplicative (Site k)) (action v shifts)
    (regularKernel T wires) (action_positions v shifts) (action_kernel v shifts)
    (regularKernel_pairClosed T wires)

theorem action_transitive (v : Position k → ZMod 4) (shifts : HasShifts R T wires v) :
    ∀ x y : Points R T wires, ∃ a ∈ action v shifts, a x = y := by
  apply transitive_of_positions_and_projections (action v shifts) (regularKernel T wires) _
    (action_kernel v shifts).2 (regularKernel_projects T wires)
  intro x y
  obtain ⟨g, allowed⟩ := shifts (y.1 - x.1)
  refine ⟨shiftedAt (y.1 - x.1) g, ⟨_, g, allowed, rfl⟩, ?_⟩
  change x.1 + (y.1 - x.1) = y.1
  abel

end RSGPaper.EIGShiftAction

end

-- Solutions.Work_EIGSourceLifts
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceLifts

open EIGAmbientLabel EIGKernel EIGShiftConditions EIGShiftAction
open EIGSyndrome (Position Corner syndrome expansion)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def bitLift (b : Bit) : ZMod 4 := if b = 0 then 0 else 1

@[simp] theorem parity_bitLift (b : Bit) : parity (bitLift b) = b := by revert b; decide

theorem sub_bit_eq_add (a b : Bit) : a - b = a + b := by revert a b; decide

@[simp] theorem phase_one : phase 1 = -1 := rfl

@[simp] theorem flip_one : (1 : Bit) + 1 = 0 := by decide

def halfLabel (T : TapLayout k d) (a : EIGSyndrome.Array k) (y : Position k → ZMod 4)
    (i : Site k) : Label R d :=
  if i.2 = 0 then 1 else central (fun t => a (i.1 + T.offset t)) (y i.1) 0

@[simp] theorem halfLabel_zero (T : TapLayout k d) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (p : Position k) : halfLabel (R := R) T a y (p, 0) = 1 := by
  simp [halfLabel]

@[simp] theorem halfLabel_one (T : TapLayout k d) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (p : Position k) :
    halfLabel (R := R) T a y (p, 1) = central (fun t => a (p + T.offset t)) (y p) 0 := by
  simp [halfLabel]

theorem halfLabel_y (T : TapLayout k d) (a : EIGSyndrome.Array k) (y : Position k → ZMod 4)
    (p : Position k) (h : Bit) :
    (halfLabel (R := R) T a y (p, h)).y = if h = 0 then 0 else y p := by
  unfold halfLabel
  split <;> rfl

def halfLift (T : TapLayout k d) (wires : List (Wire k w)) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (aligned : ∀ p, parity (y p) = syndrome k a p)
    (i : Site k) : Local R T wires :=
  ⟨halfLabel T a y i, by
    unfold halfLabel
    split_ifs with h
    · exact (localGroup T wires).one_mem
    · apply (mem_localGroup_iff T wires i _).mpr
      exact ⟨_, centralTuple_allowed T wires a y aligned, rfl⟩⟩

theorem halfLift_permits (v : Position k → ZMod 4) (s : Site k) (a : EIGSyndrome.Array k)
    (y : Position k → ZMod 4) (aligned : ∀ p, parity (y p) = syndrome k a p)
    (difference : ∀ p h, (halfLabel (R := R) T a y (p, h + 1)).y -
      (halfLabel (R := R) T a y (p, h)).y = EIGShiftConditions.delta v s p h) :
    Permits T wires v s (forgetLocal T wires (halfLift (R := R) T wires a y aligned)) := by
  change Permits T wires v s (halfLabel T a y)
  let both : Site k → Label R d := fun i => central (fun t => a (i.1 + T.offset t)) (y i.1) 0
  have allowed : Allowed T wires both := centralTuple_allowed T wires a y aligned
  have bitsZero (i : Site k) : (halfLabel (R := R) T a y i).bits = 0 := by
    unfold halfLabel
    split <;> rfl
  have flagsZero (i : Site k) : (halfLabel (R := R) T a y i).flags = 0 := by
    unfold halfLabel
    split <;> rfl
  refine ⟨?_, difference, ?_, ?_, ?_, ?_⟩
  · intro p h j
    rw [bitsZero, bitsZero]
  · intro p h j
    rw [flagsZero, flagsZero]
  · intro wire member p h
    rw [bitsZero, bitsZero]
    exact map_zero _
  · intro p h t
    rcases half_zero_or_one h with rfl | rfl
    · simp only [halfLabel_zero]
      rfl
    · simp only [halfLabel_one]
      exact allowed.tap_reads p 1 t
  · intro p h
    rcases half_zero_or_one h with rfl | rfl
    · rw [halfLabel_zero]
      change parity 0 = tapSum T 0
      simp
    · rw [halfLabel_one]
      exact allowed.parity_eq p 1

def encoded (values : Corner k → Bit) : Position k → ZMod 4 := fun p => bitLift (expansion values p)

def shiftHeight (values : Corner k → Bit) (a : Position k) (p : Position k) : ZMod 4 :=
  encoded values (p + a) - encoded values p

theorem shiftHeight_aligned (values : Corner k → Bit) (a : Position k) (e : EIGSyndrome.Array k)
    (preimage : syndrome k e = EIGSyndrome.difference a (expansion values)) :
    ∀ p, parity (shiftHeight values a p) = syndrome k e p := by
  intro p
  rw [shiftHeight, map_sub, preimage]
  simp [encoded, sub_bit_eq_add, add_comm]

theorem base_lift_legal (values : Corner k → Bit) (a : Position k) :
    ∃ g : Site k → Local R T wires, Permits T wires (encoded values) (a, 0) (forgetLocal T wires g) := by
  obtain ⟨e, he⟩ := EIGSyndrome.expansion_translation_in_range values a
  let y := shiftHeight values a
  have aligned := shiftHeight_aligned values a e he
  refine ⟨halfLift T wires e y aligned, halfLift_permits _ _ _ _ aligned ?_⟩
  intro p h
  rcases half_zero_or_one h with rfl | rfl
  · simp only [zero_add, halfLabel_one, halfLabel_zero]
    change y p - 0 = EIGShiftConditions.delta (encoded values) (a, 0) p 0
    simp [EIGShiftConditions.delta, y, shiftHeight]
  · simp only [flip_one, halfLabel_zero, halfLabel_one]
    change 0 - y p = EIGShiftConditions.delta (encoded values) (a, 0) p 1
    simp [EIGShiftConditions.delta, y, shiftHeight]

def swapHeight (values : Corner k → Bit) (p : Position k) : ZMod 4 := twiceBit (expansion values p)

theorem swapHeight_aligned (values : Corner k → Bit) (p : Position k) :
    parity (swapHeight values p) = syndrome k 0 p := by simp [swapHeight]

def swapLabels (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) :
    Site k → Local R T wires := halfLift T wires 0 (swapHeight values) (swapHeight_aligned values)

theorem swapLabels_permits (values : Corner k → Bit) :
    Permits T wires (encoded values) (0, 1) (forgetLocal T wires (swapLabels (R := R) T wires values)) := by
  apply halfLift_permits
  intro p h
  change (halfLabel (R := R) T 0 (swapHeight values) (p, h + 1)).y -
    (halfLabel (R := R) T 0 (swapHeight values) (p, h)).y =
    phase h * (phase 1 * encoded values (p + 0) - encoded values p)
  rw [add_zero, halfLabel_y, halfLabel_y]
  unfold swapHeight encoded
  generalize expansion values p = b
  revert b h
  decide

theorem all_shifts (values : Corner k → Bit) : HasShifts R T wires (encoded values) := by
  rintro ⟨p, h⟩
  rcases half_zero_or_one h with rfl | rfl
  · exact base_lift_legal values p
  · obtain ⟨g, base⟩ := base_lift_legal (R := R) (T := T) (wires := wires) values p
    have sum : (p, (0 : Bit)) + (0, 1) = (p, 1) := by simp
    refine ⟨fun i => swapLabels T wires values (i + (p, 0)) * g i, ?_⟩
    have legal := (swapLabels_permits (R := R) (T := T) (wires := wires) values).compose base
    rwa [sum] at legal

def sourceAction (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) :
    Subgroup (Equiv.Perm (Points R T wires)) := action (encoded values) (all_shifts values)

theorem sourceAction_closed (values : Corner k → Bit) :
    EIGOrderedClosure.closure (sourceAction (R := R) T wires values) = sourceAction T wires values :=
  action_closed _ _

theorem sourceAction_transitive (values : Corner k → Bit) :
    ∀ x y : Points R T wires, ∃ f ∈ sourceAction T wires values, f x = y := action_transitive _ _

end RSGPaper.EIGSourceLifts

end

-- Solutions.Work_EIGSourceSquare
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceSquare

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftAction EIGSourceLifts
open EIGSyndrome (Corner Position expansion)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def rho (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) :
    Equiv.Perm (Points R T wires) := shiftedAt (0, 1) (swapLabels T wires values)

theorem rho_mem (values : Corner k → Bit) : rho (R := R) T wires values ∈ sourceAction T wires values :=
  ⟨(0, 1), swapLabels T wires values, swapLabels_permits values, rfl⟩

def correction (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit) (p : Position k) :
    Local R T wires := swapLabels T wires values (p, 1)

theorem correction_val (values : Corner k → Bit) (p : Position k) :
    (correction (R := R) T wires values p).val = central 0 (swapHeight values p) 0 := by
  change halfLabel (R := R) T 0 (swapHeight values) (p, 1) = central 0 (swapHeight values p) 0
  rw [halfLabel_one]
  rfl

theorem correction_commutes (values : Corner k → Bit) (p : Position k) (a : Local R T wires) :
    Commute (correction T wires values p) a :=
  Subtype.ext (central_commutes _ a.val (by rw [correction_val]; rfl))

@[simp] theorem rho_zero (values : Corner k → Bit) (p : Position k) (a : Local R T wires) :
    rho T wires values ((p, 0), a) = ((p, 1), a) := by
  have label : swapLabels (R := R) T wires values (p, 0) = 1 := by
    apply Subtype.ext
    exact halfLabel_zero T 0 (swapHeight values) p
  simp [rho, label]

@[simp] theorem rho_one (values : Corner k → Bit) (p : Position k) (a : Local R T wires) :
    rho T wires values ((p, 1), a) = ((p, 0), correction T wires values p * a) := by
  simp [rho, correction]

def reverser (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit)
    (g : Site k → Local R T wires) : Equiv.Perm (Points R T wires) := rho T wires values * leftAt g

@[simp] theorem reverser_zero (values : Corner k → Bit) (g : Site k → Local R T wires)
    (p : Position k) (a : Local R T wires) :
    reverser T wires values g ((p, 0), a) = ((p, 1), g (p, 0) * a) := by
  change rho T wires values ((p, 0), g (p, 0) * a) = _
  simp

@[simp] theorem reverser_one (values : Corner k → Bit) (g : Site k → Local R T wires)
    (p : Position k) (a : Local R T wires) :
    reverser T wires values g ((p, 1), a) = ((p, 0), correction T wires values p * (g (p, 1) * a)) := by
  change rho T wires values ((p, 1), g (p, 1) * a) = _
  simp

theorem reverser_mem (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) : reverser T wires values g ∈ sourceAction T wires values :=
  (sourceAction T wires values).mul_mem (rho_mem values) ((action_kernel _ _).2 g ok)

def squareLabel (T : TapLayout k d) (wires : List (Wire k w)) (values : Corner k → Bit)
    (g : Site k → Local R T wires) (p : Position k) (h : Bit) : Local R T wires :=
  correction T wires values p * (g (p, h + 1) * g (p, h))

theorem reverser_squared (values : Corner k → Bit) (g : Site k → Local R T wires)
    (p : Position k) (h : Bit) (a : Local R T wires) :
    (reverser T wires values g ^ 2) ((p, h), a) = ((p, h), squareLabel T wires values g p h * a) := by
  rw [pow_two]
  change reverser T wires values g (reverser T wires values g ((p, h), a)) = _
  rcases EIGShiftConditions.half_zero_or_one h with rfl | rfl
  · simp only [reverser_zero, reverser_one, squareLabel, zero_add, mul_assoc]
  · simp only [reverser_one, reverser_zero, squareLabel, flip_one]
    rw [← mul_assoc (g (p, 0)) (correction T wires values p),
      (correction_commutes values p (g (p, 0))).eq.symm]
    simp only [mul_assoc]

theorem squareLabel_val (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) (h : Bit) :
    (squareLabel T wires values g p h).val =
      central ((g (p, h + 1)).val.tap + (g (p, h)).val.tap)
        (twiceBit (expansion values p + (parity (g (p, h)).val.y +
          R.output.value (g (p, h)).val.bits (g (p, h)).val.bits)))
        (R.flags.value (g (p, h)).val.bits (g (p, h)).val.bits) := by
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  change (correction T wires values p).val * ((g (p, h + 1)).val * (g (p, h)).val) = _
  rw [correction_val, swapHeight]
  have sameBits : (g (p, h)).val.bits = (g (p, h + 1)).val.bits := allowed.bits_agree p h (h + 1)
  have sameY : (g (p, h)).val.y = (g (p, h + 1)).val.y := allowed.y_agree p h (h + 1)
  have sameFlags : (g (p, h)).val.flags = (g (p, h + 1)).val.flags := allowed.flags_agree p h (h + 1)
  rw [corrected_half_product _ _ sameBits sameY sameFlags, ← sameBits, ← sameY]

theorem squareLabel_halves (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) :
    squareLabel T wires values g p 1 = squareLabel T wires values g p 0 := by
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  have sameBits : (g (p, 1)).val.bits = (g (p, 0)).val.bits := allowed.bits_agree p 1 0
  have sameY : (g (p, 1)).val.y = (g (p, 0)).val.y := allowed.y_agree p 1 0
  apply Subtype.ext
  simp only [squareLabel_val values g ok, flip_one, zero_add, sameBits, sameY]
  rw [add_comm (g (p, 0)).val.tap (g (p, 1)).val.tap]

theorem squareLabel_one_iff (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) :
    squareLabel T wires values g p 0 = 1 ↔
      (g (p, 1)).val.tap + (g (p, 0)).val.tap = 0 ∧
      expansion values p + (parity (g (p, 0)).val.y +
        R.output.value (g (p, 0)).val.bits (g (p, 0)).val.bits) = 0 ∧
      R.flags.value (g (p, 0)).val.bits (g (p, 0)).val.bits = 0 := by
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  have sameBits : (g (p, 0)).val.bits = (g (p, 1)).val.bits := allowed.bits_agree p 0 1
  have sameY : (g (p, 0)).val.y = (g (p, 1)).val.y := allowed.y_agree p 0 1
  have sameFlags : (g (p, 0)).val.flags = (g (p, 1)).val.flags := allowed.flags_agree p 0 1
  rw [← Subtype.coe_inj]
  change (correction T wires values p).val * ((g (p, 1)).val * (g (p, 0)).val) = 1 ↔ _
  rw [correction_val, swapHeight]
  rw [corrected_half_product_eq_one _ _ sameBits sameY sameFlags, ← sameBits, ← sameY]

theorem reverser_sq_eq_one (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) :
    reverser T wires values g ^ 2 = 1 ↔ ∀ p, squareLabel T wires values g p 0 = 1 := by
  constructor
  · intro square p
    have h := congrArg (fun f : Equiv.Perm (Points R T wires) => f ((p, 0), 1)) square
    rw [reverser_squared] at h
    simpa using congrArg Prod.snd h
  · intro h
    apply Equiv.ext
    rintro ⟨⟨p, half⟩, a⟩
    rw [reverser_squared]
    have localSquare : squareLabel T wires values g p half = 1 := by
      rcases EIGShiftConditions.half_zero_or_one half with rfl | rfl
      · exact h p
      · rw [squareLabel_halves values g ok p, h p]
    simp [localSquare]

end RSGPaper.EIGSourceSquare

end

-- Solutions.Work_EIGSourcePin
section

set_option autoImplicit false

namespace RSGPaper.EIGSourcePin

open EIGAmbientLabel EIGKernel EIGOrderedClosure EIGShiftAction EIGSourceLifts EIGSourceSquare
open EIGSyndrome (Corner Position expansion)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def start (R : Rule w z) (T : TapLayout k d) (wires : List (Wire k w)) : Points R T wires := (0, 1)

def finish (pin : Local R T wires) : Points R T wires := ((0, 1), pin)

theorem start_ne_finish (pin : Local R T wires) : start R T wires ≠ finish pin := by
  intro eq
  have half : (0 : Bit) = 1 := congrArg (fun x : Points R T wires => x.1.2) eq
  exact zero_ne_one half

abbrev PinnedWitness (values : Corner k → Bit) (pin : Local R T wires) (m : ℕ) :=
  ∃ f ∈ closure (sourceAction T wires values), f ^ m = 1 ∧ f (start R T wires) = finish pin ∧
    f (finish pin) = start R T wires

theorem normal_form (values : Corner k → Bit) (pin : Local R T wires)
    (f : Equiv.Perm (Points R T wires)) (member : f ∈ sourceAction T wires values)
    (sends : f (start R T wires) = finish pin) :
    ∃ g ∈ regularKernel T wires, f = reverser T wires values g ∧ g 0 = pin := by
  have positions (x : Points R T wires) : (f x).1 = x.1 + (0, 1) := by
    obtain ⟨shift, g, _, form⟩ := (show Eligible (encoded values) f from member)
    have shift_eq : shift = (0, 1) := by
      have h := congrArg Prod.fst sends
      rw [form] at h
      change 0 + shift = (0, 1) at h
      simpa only [zero_add] using h
    rw [form, shift_eq]
    rfl
  let a := rho (R := R) T wires values
  let b := a⁻¹ * f
  have legal : b ∈ sourceAction T wires values :=
    (sourceAction T wires values).mul_mem ((sourceAction T wires values).inv_mem (rho_mem values)) member
  have prod : a * b = f := by simp [a, b]
  have fixed (x : Points R T wires) : (b x).1 = x.1 := by
    have h := congrArg (fun g : Equiv.Perm (Points R T wires) => (g x).1) prod
    change (b x).1 + (0, 1) = (f x).1 at h
    rw [positions] at h
    exact add_right_cancel h
  obtain ⟨g, hg, gEq⟩ := (action_kernel _ _).1 b legal fixed
  have fEq : f = reverser T wires values g := by
    rw [← prod, gEq]
    rfl
  refine ⟨g, hg, fEq, ?_⟩
  rw [fEq] at sends
  change reverser T wires values g (((0 : Position k), 0), 1) = ((0, 1), pin) at sends
  rw [reverser_zero, mul_one] at sends
  exact congrArg Prod.snd sends

theorem reverser_sends (values : Corner k → Bit) (pin : Local R T wires) (g : Site k → Local R T wires)
    (atPin : g 0 = pin) : reverser T wires values g (start R T wires) = finish pin := by
  change reverser T wires values g (((0 : Position k), 0), 1) = _
  rw [reverser_zero, mul_one]
  exact Prod.ext rfl atPin

theorem reverser_returns (values : Corner k → Bit) (pin : Local R T wires) (g : Site k → Local R T wires)
    (atPin : g 0 = pin) (squareAtPin : squareLabel T wires values g 0 0 = 1) :
    reverser T wires values g (finish pin) = start R T wires := by
  calc
    _ = (reverser T wires values g ^ 2) (start R T wires) := by
      rw [← reverser_sends values pin g atPin, pow_two]
      rfl
    _ = _ := by
      change (reverser T wires values g ^ 2) (((0 : Position k), 0), 1) = _
      rw [reverser_squared, squareAtPin, one_mul]
      rfl

theorem pinned_sq_iff (values : Corner k → Bit) (pin : Local R T wires) :
    PinnedWitness values pin 2 ↔
      ∃ g ∈ regularKernel T wires, g 0 = pin ∧ ∀ p, squareLabel T wires values g p 0 = 1 := by
  rw [PinnedWitness, sourceAction_closed]
  constructor
  · rintro ⟨f, member, sq, sends, _⟩
    obtain ⟨g, hg, rfl, atPin⟩ := normal_form values pin f member sends
    exact ⟨g, hg, atPin, (reverser_sq_eq_one values g hg).mp sq⟩
  · rintro ⟨g, hg, atPin, localSq⟩
    exact ⟨reverser T wires values g, reverser_mem values g hg,
      (reverser_sq_eq_one values g hg).mpr localSq, reverser_sends values pin g atPin,
      reverser_returns values pin g atPin (localSq 0)⟩

theorem squareLabel_order_two (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (p : Position k) (h : Bit) :
    squareLabel T wires values g p h ^ 2 = 1 := by
  apply Subtype.ext
  change ((squareLabel T wires values g p h).val) ^ 2 = 1
  rw [squareLabel_val values g ok, square_eq]
  simp [central]
  rfl

theorem reverser_fourth (values : Corner k → Bit) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) : reverser T wires values g ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two]
  apply Equiv.ext
  rintro ⟨⟨p, h⟩, a⟩
  change (reverser T wires values g ^ 2) ((reverser T wires values g ^ 2) ((p, h), a)) = ((p, h), a)
  rw [reverser_squared, reverser_squared, ← mul_assoc, ← pow_two, squareLabel_order_two values g ok, one_mul]

theorem pinned_fourth (values : Corner k → Bit) (pin : Local R T wires) (g : Site k → Local R T wires)
    (ok : g ∈ regularKernel T wires) (atPin : g 0 = pin)
    (squareAtPin : squareLabel T wires values g 0 0 = 1) : PinnedWitness values pin 4 :=
  ⟨reverser T wires values g, le_closure _ (reverser_mem values g ok), reverser_fourth values g ok,
    reverser_sends values pin g atPin, reverser_returns values pin g atPin squareAtPin⟩

end RSGPaper.EIGSourcePin

end

-- Solutions.Work_EIGSourceConstraints
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceConstraints

open EIGAmbientLabel EIGKernel EIGShiftAction EIGSourceSquare EIGSourcePin
open EIGSyndrome (Corner Position Array expansion syndrome cornerPosition)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

def Wired (wires : List (Wire k w)) (a : Position k → Bits w) : Prop :=
  ∀ wire ∈ wires, ∀ p, wire.test (a p, a (p + wire.offset)) = 0

def flags (R : Rule w z) (a : Bits w) : Bits z := R.flags.value a a

def output (R : Rule w z) (a : Bits w) : Bit := R.output.value a a

def rawLabel (R : Rule w z) (d : ℕ) (a : Bits w) : Label R d := ⟨a, 0, 0, 0⟩

theorem rawAllowed (a : Position k → Bits w) (wired : Wired wires a) :
    Allowed T wires (fun i => rawLabel R d (a i.1)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · intro wire member p _
    exact wired wire member p
  · intro p h
    change parity 0 = tapSum T 0
    simp

def rawPin (a : Position k → Bits w) (wired : Wired wires a) : Local R T wires :=
  liftAllowed (rawAllowed a wired) 0

theorem rawWitness_pin (pin : Local R T wires) (a : Position k → Bits w) (wired : Wired wires a)
    (agrees : pin.val = rawLabel R d (a 0)) : liftAllowed (rawAllowed (T := T) a wired) 0 = pin :=
  Subtype.ext agrees.symm

theorem rawWitness_local_square (values : Corner k → Bit) (a : Position k → Bits w) (wired : Wired wires a)
    (p : Position k) (flagZero : flags R (a p) = 0) (outputs : output R (a p) = expansion values p) :
    squareLabel T wires values (liftAllowed (rawAllowed (R := R) a wired)) p 0 = 1 := by
  have ok := liftAllowed_mem (rawAllowed (R := R) (T := T) a wired)
  apply (squareLabel_one_iff values _ ok p).mpr
  change (0 : Bits d) + 0 = 0 ∧ expansion values p + (parity 0 + output R (a p)) = 0 ∧
    flags R (a p) = 0
  simp [outputs, flagZero, EIGSyndrome.bit_add_self]

theorem pinned_complete (values : Corner k → Bit) (pin : Local R T wires) (a : Position k → Bits w)
    (wired : Wired wires a) (agrees : pin.val = rawLabel R d (a 0))
    (flagZero : ∀ p, flags R (a p) = 0) (outputs : ∀ p, output R (a p) = expansion values p) :
    PinnedWitness values pin 2 := by
  refine (pinned_sq_iff values pin).mpr ⟨liftAllowed (rawAllowed a wired),
    liftAllowed_mem _, rawWitness_pin pin a wired agrees, ?_⟩
  intro p
  exact rawWitness_local_square values a wired p (flagZero p) (outputs p)

theorem pinned_has_fourth (values : Corner k → Bit) (pin : Local R T wires) (a : Position k → Bits w)
    (wired : Wired wires a) (agrees : pin.val = rawLabel R d (a 0))
    (flagZero : flags R (a 0) = 0) (outputs : output R (a 0) = expansion values 0) :
    PinnedWitness values pin 4 :=
  pinned_fourth values pin (liftAllowed (rawAllowed a wired)) (liftAllowed_mem _)
    (rawWitness_pin pin a wired agrees) (rawWitness_local_square values a wired 0 flagZero outputs)

theorem bit_equation (v p q : Bit) : v + (p + q) = 0 → p = q + v := by
  revert v p q
  decide

/-- Reading the half-zero fields of an involution gives the tested labels and a syndrome witness. -/
theorem pinned_extract (values : Corner k → Bit) (pin : Local R T wires) (has : PinnedWitness values pin 2) :
    ∃ a : Position k → Bits w, Wired wires a ∧ a 0 = pin.val.bits ∧ (∀ p, flags R (a p) = 0) ∧
      ∃ e : Array k, syndrome k e = (fun p => output R (a p)) + expansion values := by
  obtain ⟨g, ok, atPin, allSq⟩ := (pinned_sq_iff values pin).mp has
  have allowed : Allowed T wires (forgetLocal T wires g) := ok
  let a (p : Position k) := (g (p, 0)).val.bits
  let e (p : Position k) := (g (p, 0)).val.tap T.origin
  refine ⟨a, ?_, congrArg (fun x : Local R T wires => x.val.bits) atPin, ?_, e, ?_⟩
  · intro wire member p
    exact allowed.wire_zero wire member p 0
  · intro p
    exact ((squareLabel_one_iff values g ok p).mp (allSq p)).2.2
  · funext p
    have equation := ((squareLabel_one_iff values g ok p).mp (allSq p)).2.1
    change syndrome k e p = output R (a p) + expansion values p
    have syndrome_eq : parity (g (p, 0)).val.y = syndrome k e p := allowed.parity_syndrome p 0
    rw [← syndrome_eq]
    exact bit_equation _ _ _ equation

theorem input_from_syndrome (values : Corner k → Bit) (a : Position k → Bits w) (e : Array k)
    (vanishes : ∀ p, (∀ j, p j ≠ 0) → (¬ ∃ c, p = cornerPosition c) → output R (a p) = 0)
    (eq : syndrome k e = (fun p => output R (a p)) + expansion values) (c : Corner k) :
    output R (a (cornerPosition c)) = values c :=
  EIGSyndrome.syndrome_recovers_data values (fun p => output R (a p)) e vanishes eq c

end RSGPaper.EIGSourceConstraints

end

-- Solutions.Work_EIGGridWiring
section

set_option autoImplicit false

namespace RSGPaper.EIGGridWiring

open EIGAmbientLabel EIGKernel EIGAddressWires EIGGridCircuit EIGCornerMasks
open EIGSourceConstraints (Wired)
open EIGSyndrome (Position direction)

abbrev GridSites (m r : ℕ) := Position ((m + 1) + r)
abbrev Labeling (m r : ℕ) := GridSites m r → Bits (GridWidth m r)

def directions (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun i => [(i, false), (i, true)]

@[simp] theorem mem_directions {k : ℕ} (d : Fin k × Bool) : d ∈ directions k := by
  rcases d with ⟨j, b⟩
  cases b <;> exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩

private def markerWire (m r : ℕ) (j : Fin ((m + 1) + r) × Bool) : Wire ((m + 1) + r) (GridWidth m r) :=
  let c := marker ((m + 1) + r) (m + 1)
  readWire (direction j.1 j.2) c c

private def addrWire (m r : ℕ) (j i : Fin ((m + 1) + r) × Bool) : Wire ((m + 1) + r) (GridWidth m r) :=
  let offset := direction j.1 j.2
  addressWire offset (marker ((m + 1) + r) (m + 1)) (address (m + 1) i) (bitAt offset i)

private def predWire (m r : ℕ) (j : Fin (m + 1)) : Wire ((m + 1) + r) (GridWidth m r) :=
  readWire (prefixMask r j) (read ((m + 1) + r) j) (seen ((m + 1) + r) (m + 1))

private def rowWire (m r : ℕ) (j : Fin r) : Wire ((m + 1) + r) (GridWidth m r) :=
  let a := assignment ((m + 1) + r) (m + 1)
  readWire (rowMask (m + 1) j) a a

private def signWire (m r : ℕ) : Wire ((m + 1) + r) (GridWidth m r) :=
  let a := assignment ((m + 1) + r) (m + 1)
  readWire (signMask m r) a a

def wires (m r : ℕ) : List (Wire ((m + 1) + r) (GridWidth m r)) :=
  let ds := directions ((m + 1) + r)
  ds.map (markerWire m r) ++ ds.flatMap (fun j => ds.map (addrWire m r j)) ++
    (List.finRange (m + 1)).map (predWire m r) ++ (List.finRange r).map (rowWire m r) ++ [signWire m r]

structure Connections {m r : ℕ} (a : Labeling m r) : Prop where
  markSteps : ∀ (j : Fin ((m + 1) + r) × Bool) (p : GridSites m r),
    a p (marker ((m + 1) + r) (m + 1)) = a (p + direction j.1 j.2) (marker ((m + 1) + r) (m + 1))
  addressSteps : ∀ (j i : Fin ((m + 1) + r) × Bool) (p : GridSites m r),
    a (p + direction j.1 j.2) (address (m + 1) i) =
      a p (address (m + 1) i) + bitAt (direction j.1 j.2) i * a p (marker ((m + 1) + r) (m + 1))
  copies : ∀ j p, a p (read ((m + 1) + r) j) = a (p + prefixMask r j) (seen ((m + 1) + r) (m + 1))
  rowSteps : ∀ j p, a p (assignment ((m + 1) + r) (m + 1)) =
    a (p + rowMask (m + 1) j) (assignment ((m + 1) + r) (m + 1))
  signSteps : ∀ p, a p (assignment ((m + 1) + r) (m + 1)) =
    a (p + signMask m r) (assignment ((m + 1) + r) (m + 1))

theorem wired_iff {m r : ℕ} (a : Labeling m r) : Wired (wires m r) a ↔ Connections a := by
  unfold Wired wires
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.forall_mem_cons,
    mem_directions, List.mem_finRange, true_implies, and_assoc]
  simp only [markerWire, addrWire, predWire, rowWire, signWire, readWire, addressWire]
  have pair : ∀ a b : Bit, a + b = 0 ↔ a = b := by decide
  have aff : ∀ a b c : Bit, a + b + c = 0 ↔ b = a + c := by decide
  simp only [LinearMap.coe_mk, AddHom.coe_mk, aff]
  simp only [pair]
  exact ⟨fun all => ⟨all.1, all.2.1, all.2.2.1, all.2.2.2.1, all.2.2.2.2.1⟩,
    fun conn => ⟨conn.markSteps, conn.addressSteps, conn.copies, conn.rowSteps, conn.signSteps,
      fun _ member => by cases member⟩⟩

theorem pinned_addresses {m r : ℕ} (a : Labeling m r) (conn : Connections a)
    (markerAtZero : a 0 (marker ((m + 1) + r) (m + 1)) = 1)
    (addrAtZero : ∀ i, a 0 (address (m + 1) i) = 0) :
    ∀ p, a p (marker ((m + 1) + r) (m + 1)) = 1 ∧
      ∀ i, a p (address (m + 1) i) = bitAt p i :=
  address_propagation a _ _ markerAtZero addrAtZero
    (fun p j side => conn.markSteps (j, side) p) (fun p j side i => conn.addressSteps (j, side) i p)

end RSGPaper.EIGGridWiring

end

-- Solutions.Work_EIGGridLabeling
section

set_option autoImplicit false

namespace RSGPaper.EIGGridLabeling

open EIGAmbientLabel EIGCornerMasks EIGGridSemantics EIGSiteChecks EIGGridCircuit EIGGridWiring
open EIGSyndrome (Position Corner cornerPosition mark_ne_zero)

def raw {m r : ℕ} (a : Grid m r) (p : GridSites m r) : Bit :=
  if cornerOn p = 1 then fromBool (a (literalBits (readCorner p)) (rowBits (readCorner p))) else 0

theorem raw_corner {m r : ℕ} (a : Grid m r) (l : Word (m + 1)) (row : Word r) :
    raw a (cornerPosition (cornerParts l row)) = fromBool (a l row) := by
  have on := (cornerOn_iff (cornerPosition (cornerParts l row))).mpr ⟨cornerParts l row, rfl⟩
  simp [raw, on]

theorem raw_off {m r : ℕ} (a : Grid m r) (p : GridSites m r)
    (off : ¬ ∃ c, p = cornerPosition c) : raw a p = 0 := by
  simp [raw, cornerOn_off p off]

theorem raw_shift_off {m r : ℕ} (a : Grid m r) (p : GridSites m r) (mask : Corner ((m + 1) + r))
    (off : ¬ ∃ c, p = cornerPosition c) : raw a (p + diagonalMask mask) = 0 :=
  raw_off a _ (fun yes => off ((shifted_is_corner_iff p mask).mp yes))

def inputs {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit) (p : GridSites m r) : Input m r :=
  ⟨p, out p, raw a p, raw scan p, fun j => raw scan (p + prefixMask r j)⟩

def labels {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit) : Labeling m r :=
  fun p => evaluate (inputs a scan out p)

def StableRows {m r : ℕ} (a : Grid m r) : Prop :=
  ∀ l row j, a l (toggle row (singleSelection j)) = a l row

def StableSigns {m r : ℕ} (a : Grid m r) : Prop :=
  ∀ l row, a (toggle l (singleSelection 0)) row = a l row

theorem raw_row {m r : ℕ} (a : Grid m r) (stable : StableRows a) (j : Fin r) (p : GridSites m r) :
    raw a p = raw a (p + rowMask (m + 1) j) := by
  by_cases corner : ∃ c, p = cornerPosition c
  · obtain ⟨c, rfl⟩ := corner
    rw [← cornerParts_parts c, rowMask_corner, raw_corner, raw_corner, stable]
  · rw [raw_off a p corner]
    exact (raw_shift_off a p (cornerParts (fun _ => false) (singleSelection j)) corner).symm

theorem raw_sign {m r : ℕ} (a : Grid m r) (stable : StableSigns a) (p : GridSites m r) :
    raw a p = raw a (p + signMask m r) := by
  by_cases corner : ∃ c, p = cornerPosition c
  · obtain ⟨c, rfl⟩ := corner
    rw [← cornerParts_parts c, signMask_corner, raw_corner, raw_corner, stable]
  · rw [raw_off a p corner]
    exact (raw_shift_off a p (cornerParts (singleSelection (0 : Fin (m + 1))) (fun _ => false)) corner).symm

theorem labels_connected {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit)
    (rows : StableRows a) (signs : StableSigns a) : Connections (labels a scan out) := by
  constructor
  · intro j p
    simp only [labels, evaluate_marker]
  · intro j i p
    simp only [labels, evaluate_address, evaluate_marker, inputs, EIGAddressWires.bitAt_add, mul_one, add_comm]
  · intro j p
    simp only [labels, inputs, evaluate_read, evaluate_seen]
  · intro j p
    simpa only [labels, inputs, evaluate_assign] using raw_row a rows j p
  · intro p
    simpa only [labels, inputs, evaluate_assign] using raw_sign a signs p

def firstSite (m r : ℕ) : Fin ((m + 1) + r) := ⟨0, by omega⟩

theorem origin_not_corner (m r : ℕ) : ¬ ∃ c, (0 : GridSites m r) = cornerPosition c := by
  rintro ⟨c, isCorner⟩
  exact mark_ne_zero (c (firstSite m r)) (congrFun isCorner (firstSite m r)).symm

theorem origin_present_off (m r : ℕ) : presentOn (0 : GridSites m r) = 0 :=
  presentOn_off _ ⟨firstSite m r, rfl⟩

theorem labels_origin {m r : ℕ} (a scan : Grid m r) (out : GridSites m r → Bit) :
    labels a scan out 0 = evaluate (⟨0, out 0, 0, 0, 0⟩ : Input m r) := by
  unfold labels
  congr 1
  let off := origin_not_corner m r
  have copied : (fun j => raw scan (prefixMask r j)) = 0 := by
    funext j
    simpa only [zero_add, prefixMask, Pi.zero_apply] using
      raw_shift_off scan 0 (cornerParts (prefixSelection j) (fun _ => false)) off
  simp [inputs, raw_off a 0 off, raw_off scan 0 off, copied]

theorem origin_tests {m r : ℕ} (out a scan : Bit) (reads : Bits (m + 1)) :
    LocalTests (0 : GridSites m r) out a scan reads := by
  simp [LocalTests, origin_present_off, cornerOn_off _ (origin_not_corner m r)]

end RSGPaper.EIGGridLabeling

end

-- Solutions.Work_EIGGridLocal
section

set_option autoImplicit false

namespace RSGPaper.EIGGridLocal

open EIGAmbientLabel EIGCornerMasks EIGGateChains EIGGridSemantics EIGSiteChecks EIGGridCircuit EIGGridWiring
open EIGSyndrome (Position Pair Corner cornerPosition)

theorem last_bit_iff {m r : ℕ} (l : Word (m + 1)) (row : Word r) :
    prefixProduct (digits (cornerPosition (cornerParts l row))) (Fin.last (m + 1)) = 1 ↔ ∀ i, l i = true := by
  rw [prefixProduct_one_iff]
  constructor
  · intro all i
    have h := all i i.isLt
    rwa [digits_corner, fromBool_eq_one] at h
  · intro all i _
    rw [digits_corner, all i, fromBool_true]

theorem proposed_bool {m r : ℕ} (data a s : Grid m r) (l : Word (m + 1)) (row : Word r)
    (reads : Bits (m + 1)) (copied : ∀ j, reads j = fromBool (s (EIGBinaryAddress.flipPrefix l j) row)) :
    toBool (proposed (cornerPosition (cornerParts l row)) (fromBool (data l row)) (fromBool (a l row)) reads) =
      (previous s l row || hit data a l row) := by
  rw [proposed, previous_reads s l row reads copied, digits_corner]
  simp only [toBool_or, toBool_and, toBool_equal, toBool_fromBool, hit]
  exact Bool.or_comm _ _

theorem tests_corner_iff {m r : ℕ} (data a s : Grid m r) (l : Word (m + 1)) (row : Word r)
    (reads : Bits (m + 1)) (copied : ∀ j, reads j = fromBool (s (EIGBinaryAddress.flipPrefix l j) row)) :
    LocalTests (cornerPosition (cornerParts l row)) (fromBool (data l row)) (fromBool (a l row))
      (fromBool (s l row)) reads ↔
      s l row = (previous s l row || hit data a l row) ∧ ((∀ j, l j = true) → s l row = true) := by
  let p := cornerPosition (cornerParts l row)
  have corner : cornerOn p = 1 := (cornerOn_iff p).mpr ⟨cornerParts l row, rfl⟩
  have next : fromBool (s l row) = proposed p (fromBool (data l row)) (fromBool (a l row)) reads ↔
      s l row = (previous s l row || hit data a l row) := by
    rw [← toBool_injective.eq_iff, toBool_fromBool, proposed_bool data a s l row reads copied]
  have bit : ∀ a : Bit, 1 + a = 0 ↔ a = 1 := by decide
  change (_ * (1 + cornerOn p)) * _ = 0 ∧ cornerOn p * (_ + _) = 0 ∧
    (cornerOn p * prefixProduct (digits p) (Fin.last (m + 1))) * (1 + _) = 0 ↔ _
  simp only [corner, EIGSyndrome.bit_add_self, mul_zero, zero_mul, true_and, one_mul]
  rw [EIGQuadraticGates.add_eq_zero_iff, next, mul_eq_zero, bit, fromBool_eq_one]
  apply and_congr_right
  intro _
  have product : prefixProduct (digits p) (Fin.last (m + 1)) = 0 ↔ ¬ (∀ j, l j = true) := by
    constructor
    · intro off all
      exact zero_ne_one (off.symm.trans ((last_bit_iff l row).mpr all))
    · intro off
      rcases bit_zero_or_one (prefixProduct (digits p) (Fin.last (m + 1))) with zero | on
      · exact zero
      · exact (off ((last_bit_iff l row).mp on)).elim
  rw [product]
  classical
  constructor
  · rintro (no | yes) all
    · exact (no all).elim
    · exact yes
  · intro finish
    by_cases all : ∀ j, l j = true
    · exact Or.inr (finish all)
    · exact Or.inl all

theorem tests_off {m r : ℕ} (p : GridSites m r) (out a scan : Bit) (reads : Bits (m + 1))
    (off : ¬ ∃ c, p = cornerPosition c) (output_zero : (∀ j, p j ≠ 0) → out = 0) :
    LocalTests p out a scan reads := by
  simp only [LocalTests, cornerOn_off p off, add_zero, mul_one, zero_mul, and_true]
  rcases bit_zero_or_one (presentOn p) with zero | one
  · rw [zero, zero_mul]
  · rw [output_zero ((presentOn_iff p).mp one), mul_zero]

theorem tests_off_forces_zero {m r : ℕ} (p : GridSites m r) (out a scan : Bit) (reads : Bits (m + 1))
    (nonzero : ∀ j, p j ≠ 0) (off : ¬ ∃ c, p = cornerPosition c) (passes : LocalTests p out a scan reads) :
    out = 0 := by
  have h := passes.1
  rwa [(presentOn_iff p).mpr nonzero, cornerOn_off p off, add_zero, one_mul, one_mul] at h

end RSGPaper.EIGGridLocal

end

-- Solutions.Work_EIGTapLayout
section

set_option autoImplicit false

namespace RSGPaper.EIGTapLayout

open EIGKernel
open EIGSyndrome (Position Array direction syndrome syndrome_apply difference_apply)
open scoped BigOperators

def rectangleSlot (k : ℕ) : Fin (k * (2 * 2)) ≃ Fin k × (Fin 2 × Fin 2) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin k)) finProdFinEquiv.symm)

def rectangleOffset {k : ℕ} (slot : Fin k × (Fin 2 × Fin 2)) : Position k :=
  (if slot.2.1 = 0 then 0 else direction slot.1 false) +
    (if slot.2.2 = 0 then 0 else direction slot.1 true)

def offset (k : ℕ) : Fin (k * (2 * 2) + 1) → Position k :=
  Fin.cases 0 fun i => rectangleOffset (rectangleSlot k i)

def weight (k : ℕ) : Fin (k * (2 * 2) + 1) → EIGSyndrome.Bit := Fin.cases 0 (fun _ => 1)

theorem expands (k : ℕ) (a : Array k) (p : Position k) :
    syndrome k a p = ∑ i, weight k i * a (p + offset k i) := by
  rw [Fin.sum_univ_succ]
  simp only [weight, offset, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, one_mul]
  rw [Equiv.sum_comp (rectangleSlot k) (fun slot => a (p + rectangleOffset slot))]
  rw [syndrome_apply, Finset.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, difference_apply, rectangleOffset, ← add_assoc]

/-- The root and one slot for each occurrence of a rectangle term suffice. -/
def layout (k : ℕ) : TapLayout k (k * (2 * 2) + 1) where
  offset := offset k
  origin := 0
  origin_zero := rfl
  weight := weight k
  expands := expands k

end RSGPaper.EIGTapLayout

end

-- Solutions.Work_EIGGridReduction
section

set_option autoImplicit false

namespace RSGPaper.EIGGridReduction

open EIGAmbientLabel EIGKernel EIGCornerMasks EIGGridSemantics EIGSiteChecks EIGGridCircuit
open EIGGridWiring EIGGridLabeling EIGGridLocal EIGSourcePin
open EIGSyndrome (Corner cornerPosition expansion expansion_at_corner expansion_vanishes)

abbrev Data (m r : ℕ) := Fin (2 ^ r) → Fin (2 ^ m) → Bool → Bool

def values {m r : ℕ} (data : Data m r) (c : Corner ((m + 1) + r)) : Bit :=
  fromBool (dataGrid data (literalBits c) (rowBits c))

theorem values_parts {m r : ℕ} (data : Data m r) (l : Word (m + 1)) (row : Word r) :
    values data (cornerParts l row) = fromBool (dataGrid data l row) := by simp [values]

abbrev tapLayout (m r : ℕ) := EIGTapLayout.layout ((m + 1) + r)

def blank (m r : ℕ) : Grid m r := fun _ _ => false

def originInput {m r : ℕ} (data : Data m r) : Input m r := ⟨0, expansion (values data) 0, 0, 0, 0⟩

def defaultLabels {m r : ℕ} (data : Data m r) : Labeling m r :=
  labels (blank m r) (blank m r) (expansion (values data))

theorem default_wired {m r : ℕ} (data : Data m r) :
    EIGSourceConstraints.Wired (wires m r) (defaultLabels data) :=
  (wired_iff _).mpr (labels_connected _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl))

def pin {m r : ℕ} (data : Data m r) : Local (gridRule m r) (tapLayout m r) (wires m r) :=
  EIGSourceConstraints.rawPin (defaultLabels data) (default_wired data)

theorem pin_val {m r : ℕ} (data : Data m r) :
    (pin data).val = EIGSourceConstraints.rawLabel (gridRule m r) _ (evaluate (originInput data)) := by
  change EIGSourceConstraints.rawLabel _ _ (defaultLabels data 0) = _
  rw [defaultLabels, labels_origin]
  rfl

theorem evaluation_flags {m r : ℕ} (a : Input m r) (tests : LocalTests a.site a.out a.assign a.scan a.copies) :
    EIGSourceConstraints.flags (gridRule m r) (evaluate a) = 0 :=
  (flags_equiv (evaluate a) (evaluate_marker a)).mpr (evaluation_holds a tests)

theorem evaluation_output {m r : ℕ} (a : Input m r) :
    EIGSourceConstraints.output (gridRule m r) (evaluate a) = a.out := by
  change evaluate a (marker ((m + 1) + r) (m + 1)) * evaluate a (output ((m + 1) + r) (m + 1)) = _
  rw [evaluate_marker, evaluate_out, one_mul]

theorem pinned_fourth_grid {m r : ℕ} (data : Data m r) : PinnedWitness (values data) (pin data) 4 := by
  apply EIGSourceConstraints.pinned_has_fourth (values data) (pin data) (defaultLabels data) (default_wired data)
  · rfl
  · change EIGSourceConstraints.flags (gridRule m r) (labels (blank m r) (blank m r) (expansion (values data)) 0) = 0
    rw [labels_origin]
    exact evaluation_flags _ (origin_tests _ _ _ _)
  · change EIGSourceConstraints.output (gridRule m r) (labels (blank m r) (blank m r) (expansion (values data)) 0) = _
    rw [labels_origin, evaluation_output]

def extract {m r : ℕ} (a : Labeling m r) (slot : Fin (GridWidth m r)) : Grid m r :=
  fun l row => toBool (a (cornerPosition (cornerParts l row)) slot)

theorem accepts_of_fields {m r : ℕ} (data : Data m r) (a : Labeling m r) (conn : Connections a)
    (tests : ∀ p, LocalTests p (a p (output ((m + 1) + r) (m + 1))) (a p (assignment ((m + 1) + r) (m + 1)))
      (a p (seen ((m + 1) + r) (m + 1))) (fun j => a p (read ((m + 1) + r) j)))
    (recover : ∀ c, a (cornerPosition c) (output ((m + 1) + r) (m + 1)) = values data c) :
    EIGIncidence.Accepted data := by
  let k := (m + 1) + r
  let l := m + 1
  let aRaw := extract a (assignment k l)
  let scanRaw := extract a (seen k l)
  have atCorner (bits : Word l) (row : Word r) :
      scanRaw bits row = (previous scanRaw bits row || hit (dataGrid data) aRaw bits row) ∧
        ((∀ j, bits j = true) → scanRaw bits row = true) := by
    let p := cornerPosition (cornerParts bits row)
    have copied (j : Fin l) : a p (read k j) = fromBool (scanRaw (EIGBinaryAddress.flipPrefix bits j) row) := by
      rw [conn.copies, show p + prefixMask r j = _ from prefixMask_corner bits row j]
      exact (fromBool_toBool _).symm
    have t := tests p
    rw [show a p (output k l) = _ from (recover (cornerParts bits row)).trans (values_parts data bits row)] at t
    exact (tests_corner_iff (dataGrid data) aRaw scanRaw bits row _ copied).mp (by simpa [aRaw, scanRaw, extract] using t)
  apply (dataGrid_acceptance data).mp
  refine ⟨aRaw, scanRaw, ⟨?_, ?_, fun bits row => (atCorner bits row).1, fun bits row => (atCorner bits row).2⟩⟩
  · intro bits row j
    have step := conn.rowSteps j (cornerPosition (cornerParts bits row))
    rw [rowMask_corner] at step
    exact congrArg toBool step.symm
  · intro bits row
    have step := conn.signSteps (cornerPosition (cornerParts bits row))
    rw [signMask_corner] at step
    exact congrArg toBool step.symm

theorem grid_sound {m r : ℕ} (data : Data m r) (has : PinnedWitness (values data) (pin data) 2) :
    EIGIncidence.Accepted data := by
  let k := (m + 1) + r
  let l := m + 1
  obtain ⟨a, wired, atPin, flags, e, syndrome⟩ := EIGSourceConstraints.pinned_extract _ _ has
  have conn := (wired_iff a).mp wired
  have origin : a 0 = evaluate (originInput data) := by
    rw [atPin, pin_val]
    rfl
  have coordinates := pinned_addresses a conn
    (by rw [origin, evaluate_marker]) (fun i => by rw [origin, evaluate_address]; exact EIGAddressWires.bitAt_zero i)
  have diagonal (p : GridSites m r) : EIGSourceConstraints.output (gridRule m r) (a p) = a p (output k l) := by
    exact EIGQuadraticGates.output_eq _ _ _ _ (coordinates p).1
  have allTests (p : GridSites m r) := tests_of_gates (a p) p (coordinates p).1 (coordinates p).2
    ((flags_equiv (a p) (coordinates p).1).mp (flags p))
  have off (p : GridSites m r) (nonzero : ∀ i, p i ≠ 0) (notCorner : ¬ ∃ c, p = cornerPosition c) :
      EIGSourceConstraints.output (gridRule m r) (a p) = 0 := by
    rw [diagonal]
    exact tests_off_forces_zero _ _ _ _ _ nonzero notCorner (allTests p)
  apply accepts_of_fields data a conn allTests
  intro c
  rw [← diagonal]
  exact EIGSourceConstraints.input_from_syndrome _ a e off syndrome c

theorem complete_tests {m r : ℕ} (data : Data m r) (a s : Grid m r) (ok : Valid (dataGrid data) a s)
    (p : GridSites m r) :
    LocalTests p (expansion (values data) p) (raw a p) (raw s p) (fun j => raw s (p + prefixMask r j)) := by
  by_cases on : ∃ c, p = cornerPosition c
  · obtain ⟨c, rfl⟩ := on
    rw [← cornerParts_parts c]
    rw [expansion_at_corner, values_parts, raw_corner, raw_corner]
    apply (tests_corner_iff (dataGrid data) a s _ _ _ _).mpr
    · exact ⟨ok.step _ _, ok.terminal _ _⟩
    · intro j
      rw [prefixMask_corner, raw_corner]
  · exact tests_off _ _ _ _ _ on (fun nonzero => expansion_vanishes (values data) p nonzero on)

theorem grid_complete {m r : ℕ} (data : Data m r) (accepted : EIGIncidence.Accepted data) :
    PinnedWitness (values data) (pin data) 2 := by
  obtain ⟨a, s, ok⟩ := (dataGrid_acceptance data).mpr accepted
  let fields : Labeling m r := labels a s (expansion (values data))
  have wired := (wired_iff fields).mpr (labels_connected a s _ ok.sameRows ok.sameSigns)
  apply EIGSourceConstraints.pinned_complete (values data) (pin data) fields wired
  · rw [pin_val]
    change _ = EIGSourceConstraints.rawLabel _ _ (labels a s (expansion (values data)) 0)
    rw [labels_origin]
    rfl
  · intro p
    exact evaluation_flags _ (complete_tests data a s ok p)
  · intro p
    exact evaluation_output (inputs a s (expansion (values data)) p)

theorem pinned_grid_iff {m r : ℕ} (data : Data m r) :
    PinnedWitness (values data) (pin data) 2 ↔ EIGIncidence.Accepted data :=
  ⟨grid_sound data, grid_complete data⟩

end RSGPaper.EIGGridReduction

end

-- Solutions.Work_EIGCartesian
section

set_option autoImplicit false

namespace RSGPaper.EIGCartesian

open RSGRecognition SimpleGraph

def common {X : Type} (G : SimpleGraph X) (x y : X) : Set X :=
  {z | G.Adj x z ∧ G.Adj y z}

theorem common_card_map {X : Type} {G : SimpleGraph X} (f : GraphAut G) (x y : X) :
    (common G (f.val x) (f.val y)).ncard = (common G x y).ncard := by
  have same := Nat.card_congr (Equiv.subtypeEquiv f.val (p := common G x y)
    (q := common G (f.val x) (f.val y)) (fun _ => ((f.property _ _).and (f.property _ _)).symm))
  change Nat.card (↑(common G x y) : Type) = Nat.card (↑(common G (f.val x) (f.val y)) : Type) at same
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at same
  exact same.symm

theorem common_first_direction {X : Type} {G : SimpleGraph X} {a b c : X} (different : a ≠ b) :
    (common (G □ G) (a, c) (b, c)).ncard = (common G a b).ncard := by
  have view (z : X × X) :
      z ∈ common (G □ G) (a, c) (b, c) ↔ z.1 ∈ common G a b ∧ z.2 = c := by
    change _ ∧ _ ↔ (_ ∧ _) ∧ _
    simp only [SimpleGraph.boxProd_adj]
    constructor
    · rintro ⟨left | left, right | right⟩
      · exact ⟨⟨left.1, right.1⟩, left.2.symm⟩
      · exact (G.irrefl (by simpa only [← left.2] using right.1 : G.Adj c c)).elim
      · exact (G.irrefl (by simpa only [← right.2] using left.1 : G.Adj c c)).elim
      · exact (different (left.2.trans right.2.symm)).elim
    · rintro ⟨⟨first, second⟩, layer⟩
      exact ⟨Or.inl ⟨first, layer.symm⟩, Or.inl ⟨second, layer.symm⟩⟩
  let e : common (G □ G) (a, c) (b, c) ≃ common G a b :=
    { toFun := fun z => ⟨z.val.1, ((view z.val).mp z.property).1⟩
      invFun := fun z => ⟨(z.val, c), (view (z.val, c)).mpr ⟨z.property, rfl⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl ((view z.val).mp z.property).2.symm)
      right_inv := fun _ => rfl }
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr e

theorem common_second_direction {X : Type} {G : SimpleGraph X} {a b c : X} (different : a ≠ b) :
    (common (G □ G) (c, a) (c, b)).ncard = (common G a b).ncard := by
  let flip := SimpleGraph.boxProdComm G G
  let f : GraphAut (G □ G) := ⟨flip.toEquiv, fun _ _ => flip.map_rel_iff⟩
  exact (common_card_map f (c, a) (c, b)).symm.trans (common_first_direction different)

/-- Distinct incident Cartesian directions give exactly the two corners of a rectangle as common neighbors. -/
theorem common_different_directions {X : Type} {G : SimpleGraph X} {a b c d : X}
    (first : G.Adj a b) (second : G.Adj c d) :
    (common (G □ G) (b, c) (a, d)).ncard = 2 := by
  have firstDifferent := G.ne_of_adj first
  have secondDifferent := G.ne_of_adj second
  have description : common (G □ G) (b, c) (a, d) = {(a, c), (b, d)} := by
    ext z
    change ((G □ G).Adj (b, c) z ∧ (G □ G).Adj (a, d) z) ↔ z ∈ ({(a, c), (b, d)} : Set (X × X))
    simp only [SimpleGraph.boxProd_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨left | left, right | right⟩
      · exact (secondDifferent (left.2.trans right.2.symm)).elim
      · exact Or.inl (Prod.ext right.2.symm left.2.symm)
      · exact Or.inr (Prod.ext left.2.symm right.2.symm)
      · exact (firstDifferent (right.2.trans left.2.symm)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨first.symm, rfl⟩, Or.inr ⟨second.symm, rfl⟩⟩
      · exact ⟨Or.inr ⟨second, rfl⟩, Or.inl ⟨first, rfl⟩⟩
  rw [description]
  exact Set.ncard_pair (fun same => firstDifferent (congrArg Prod.fst same))

/-- The two edges have the same coordinate direction based on the second coordinates.
For actual edges, unchanged first and unchanged second are mutually exclusive. -/
def SameDirection {X : Type} (root x y : X × X) : Prop := (root.2 = x.2 ↔ root.2 = y.2)

theorem sameDirection_iff_common_ne_two {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    {root x y : X × X} (first : (G □ G).Adj root x) (second : (G □ G).Adj root y) (distinct : x ≠ y) :
    SameDirection root x y ↔ (common (G □ G) x y).ncard ≠ 2 := by
  rcases root with ⟨u, v⟩
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases (SimpleGraph.boxProd_adj.mp first) with ⟨first, sameB⟩ | ⟨first, sameA⟩ <;>
    rcases (SimpleGraph.boxProd_adj.mp second) with ⟨second, sameD⟩ | ⟨second, sameC⟩
  · change v = b at sameB
    change v = d at sameD
    subst b
    subst d
    have unequal : a ≠ c := fun h => distinct (Prod.ext h rfl)
    rw [common_first_direction unequal]
    exact ⟨fun _ => source u a c first second unequal, fun _ => Iff.rfl⟩
  · change v = b at sameB
    change u = c at sameC
    subst b
    subst c
    rw [common_different_directions first second]
    simp [SameDirection, G.ne_of_adj second]
  · change u = a at sameA
    change v = d at sameD
    subst a
    subst d
    have symmetry : common (G □ G) (u, b) (c, v) = common (G □ G) (c, v) (u, b) := by
      ext z
      exact and_comm
    rw [symmetry, common_different_directions second first]
    simp [SameDirection, G.ne_of_adj first]
  · change u = a at sameA
    change u = c at sameC
    subst a
    subst c
    have unequal : b ≠ d := fun h => distinct (Prod.ext rfl h)
    rw [common_second_direction unequal]
    refine ⟨fun _ => source v b d first second unequal, fun _ => ?_⟩
    simp [SameDirection, G.ne_of_adj first, G.ne_of_adj second]

theorem sameDirection_map_iff {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (f : GraphAut (G □ G)) {root x y : X × X} (first : (G □ G).Adj root x)
    (second : (G □ G).Adj root y) (distinct : x ≠ y) :
    SameDirection (f.val root) (f.val x) (f.val y) ↔ SameDirection root x y := by
  rw [sameDirection_iff_common_ne_two source ((f.property _ _).mpr first) ((f.property _ _).mpr second)
    (f.val.injective.ne distinct), common_card_map, ← sameDirection_iff_common_ne_two source first second distinct]

private def KeepsFirst {X : Type} {G : SimpleGraph X} (f : GraphAut (G □ G)) (root : X × X) : Prop :=
  ∃ x, (G □ G).Adj root x ∧ root.2 = x.2 ∧ (f.val root).2 = (f.val x).2

private theorem keeps_first_iff {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (f : GraphAut (G □ G)) {root x : X × X} (edge : (G □ G).Adj root x) (same : root.2 = x.2) :
    KeepsFirst f root ↔ (f.val root).2 = (f.val x).2 := by
  constructor
  · rintro ⟨a, aEdge, sameA, imageA⟩
    by_cases equal : a = x
    · simpa only [equal] using imageA
    · have sameDirection : SameDirection root a x := ⟨fun _ => same, fun _ => sameA⟩
      exact ((sameDirection_map_iff source f aEdge edge equal).mpr sameDirection).mp imageA
  · intro image
    exact ⟨x, edge, same, image⟩

private theorem keeps_second_iff {X : Type} {G : SimpleGraph X}
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (neighbor : ∀ x, ∃ y, G.Adj x y) (f : GraphAut (G □ G))
    {root x : X × X} (edge : (G □ G).Adj root x) (different : root.2 ≠ x.2) :
    KeepsFirst f root ↔ (f.val root).2 ≠ (f.val x).2 := by
  classical
  obtain ⟨p, gp⟩ := neighbor root.1
  let a := (p, root.2)
  have edgeA : (G □ G).Adj root a := Or.inl ⟨gp, rfl⟩
  have distinct : a ≠ x := by
    intro eq
    have sameSide : a.2 = x.2 := congrArg Prod.snd eq
    exact different sameSide
  have opposite : ¬ SameDirection root a x := fun same => different (same.mp rfl)
  have images := (sameDirection_map_iff source f edgeA edge distinct).not.mpr opposite
  rw [keeps_first_iff source f edgeA rfl]
  change ¬ ((f.val root).2 = (f.val a).2 ↔ (f.val root).2 = (f.val x).2) at images
  tauto

private theorem constantAlong {V C : Type} {G : SimpleGraph V}
    (p : V → C) (edge : ∀ x y, G.Adj x y → p x = p y) {x y : V} (path : G.Reachable x y) :
    p x = p y := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ next ih => exact ih.trans (edge _ _ next)

private theorem first_eq_of_second_ne {X : Type} {G : SimpleGraph X} {x y : X × X}
    (edge : (G □ G).Adj x y) (different : x.2 ≠ y.2) : x.1 = y.1 :=
  (edge.resolve_left (fun h => different h.2)).2

/-- An automorphism of a connected Cartesian square preserves both coordinate fibers
or exchanges the two coordinate fiber systems globally. -/
theorem coordinate_fibers {X : Type} [Nontrivial X] {G : SimpleGraph X}
    (connected : G.Connected)
    (source : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → (common G a b).ncard ≠ 2)
    (f : GraphAut (G □ G)) :
    ((∀ x y : X × X, x.1 = y.1 → (f.val x).1 = (f.val y).1) ∧
      (∀ x y : X × X, x.2 = y.2 → (f.val x).2 = (f.val y).2)) ∨
    ((∀ x y : X × X, x.1 = y.1 → (f.val x).2 = (f.val y).2) ∧
      (∀ x y : X × X, x.2 = y.2 → (f.val x).1 = (f.val y).1)) := by
  classical
  have neighbors := connected.preconnected.exists_adj_of_nontrivial
  have edgeConstant (x y : X × X) (edge : (G □ G).Adj x y) : KeepsFirst f x = KeepsFirst f y := by
    apply propext
    by_cases same : x.2 = y.2
    · exact (keeps_first_iff source f edge same).trans
        (eq_comm.trans (keeps_first_iff source f edge.symm same.symm).symm)
    · have symmetric : ((f.val x).2 ≠ (f.val y).2) ↔ (f.val y).2 ≠ (f.val x).2 :=
        ⟨Ne.symm, Ne.symm⟩
      exact (keeps_second_iff source neighbors f edge same).trans
        (symmetric.trans (keeps_second_iff source neighbors f edge.symm (Ne.symm same)).symm)
  obtain ⟨root⟩ := connected.nonempty
  have constant (x : X × X) : KeepsFirst f x = KeepsFirst f (root, root) :=
    constantAlong (KeepsFirst f) edgeConstant ((connected.boxProd connected) x (root, root))
  by_cases keep : KeepsFirst f (root, root)
  · left
    have all (x : X × X) : KeepsFirst f x := (constant x).symm ▸ keep
    constructor
    · rintro ⟨p, a⟩ ⟨q, b⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (p, z)).1) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (p, i) (p, j) := SimpleGraph.boxProd_adj_right.mpr edge
      have diff := (keeps_second_iff source neighbors f step (G.ne_of_adj edge)).mp (all (p, i))
      exact first_eq_of_second_ne ((f.property _ _).mpr step) diff
    · rintro ⟨a, p⟩ ⟨b, q⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (z, p)).2) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (i, p) (j, p) := SimpleGraph.boxProd_adj_left.mpr edge
      exact (keeps_first_iff source f step rfl).mp (all (i, p))
  · right
    have none (x : X × X) : ¬ KeepsFirst f x := fun h => keep (constant x ▸ h)
    constructor
    · rintro ⟨p, a⟩ ⟨q, b⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (p, z)).2) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (p, i) (p, j) := SimpleGraph.boxProd_adj_right.mpr edge
      by_contra unequal
      exact none (p, i) ((keeps_second_iff source neighbors f step (G.ne_of_adj edge)).mpr unequal)
    · rintro ⟨a, p⟩ ⟨b, q⟩ (same : p = q)
      subst q
      apply constantAlong (fun z => (f.val (z, p)).1) _ (connected a b)
      intro i j edge
      have step : (G □ G).Adj (i, p) (j, p) := SimpleGraph.boxProd_adj_left.mpr edge
      have diff : (f.val (i, p)).2 ≠ (f.val (j, p)).2 :=
        fun equality => none (i, p) ((keeps_first_iff source f step rfl).mpr equality)
      exact first_eq_of_second_ne ((f.property _ _).mpr step) diff

end RSGPaper.EIGCartesian

end

-- Solutions.Work_EIGReference
section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace RSGPaper.EIGReference

open RSGRecognition

abbrev Label := ZMod 13
abbrev Vertex := Label × Bool

def allowed (d : Label) : Prop := d = 0 ∨ d = 1 ∨ d = 3

instance (d : Label) : Decidable (allowed d) := inferInstanceAs (Decidable (d = 0 ∨ d = 1 ∨ d = 3))

def adjacency (x y : Vertex) : Prop :=
  (x.2 = false ∧ y.2 = true ∧ allowed (y.1 - x.1)) ∨
    (x.2 = true ∧ y.2 = false ∧ allowed (x.1 - y.1))

/-- The bipartite circulant on 26 vertices that distinguishes the two orientations. -/
def graph : SimpleGraph Vertex where
  Adj := adjacency
  symm := ⟨by
    intro x y h
    rcases h with ⟨a, b, edge⟩ | ⟨a, b, edge⟩
    · exact Or.inr ⟨b, a, edge⟩
    · exact Or.inl ⟨b, a, edge⟩⟩
  loopless := ⟨by
    intro x
    rintro (⟨a, b, _⟩ | ⟨a, b, _⟩)
    · exact Bool.false_ne_true (a.symm.trans b)
    · exact Bool.false_ne_true (b.symm.trans a)⟩

theorem opposite {x y : Vertex} (edge : graph.Adj x y) : x.2 ≠ y.2 := by
  rcases edge with ⟨a, b, _⟩ | ⟨a, b, _⟩
  · rw [a, b]
    decide
  · rw [a, b]
    decide

@[simp] theorem adj_false_true (i j : Label) : graph.Adj (i, false) (j, true) ↔ allowed (j - i) := by
  change adjacency (i, false) (j, true) ↔ _
  simp [adjacency]

@[simp] theorem adj_true_false (i j : Label) : graph.Adj (i, true) (j, false) ↔ allowed (i - j) := by
  change adjacency (i, true) (j, false) ↔ _
  simp [adjacency]

private theorem neighbor_chain (x : Label) : graph.Reachable (x, false) (x + 1, false) := by
  have first : graph.Adj (x, false) (x + 1, true) := by
    rw [adj_false_true, show x + 1 - x = 1 by ring]
    exact Or.inr (Or.inl rfl)
  have second : graph.Adj (x + 1, true) (x + 1, false) := by
    rw [adj_true_false, sub_self]
    exact Or.inl rfl
  exact first.reachable.trans second.reachable

theorem connected : graph.Connected := by
  have reachesNat (n : ℕ) : graph.Reachable (0, false) ((n : Label), false) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans (neighbor_chain (n : Label))
  have reachesLeft (i : Label) : graph.Reachable (0, false) (i, false) := by
    simpa only [ZMod.natCast_zmod_val] using reachesNat i.val
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨(0, false), ?_⟩
  rintro ⟨x, b⟩
  cases b
  · exact reachesLeft x
  · have edge : graph.Adj (x, false) (x, true) := by
      rw [adj_false_true, sub_self]
      exact Or.inl rfl
    exact (reachesLeft x).trans edge.reachable

def translate (d : Label) : GraphAut graph := by
  let e : Equiv.Perm Vertex :=
    { toFun := fun a => (a.1 + d, a.2)
      invFun := fun a => (a.1 - d, a.2)
      left_inv := fun a => Prod.ext (by simp) rfl
      right_inv := fun a => Prod.ext (by simp) rfl }
  refine ⟨e, fun a b => ?_⟩
  change adjacency (a.1 + d, a.2) (b.1 + d, b.2) ↔ adjacency a b
  simp [adjacency]

def cross (d : Label) : Vertex → Vertex := fun x => (d - x.1, !x.2)

theorem cross_twice (d : Label) : Function.Involutive (cross d) := by
  intro a
  apply Prod.ext
  · change d - (d - a.1) = a.1
    ring
  · simp [cross]

def reflected (d : Label) : GraphAut graph := by
  refine ⟨⟨cross d, cross d, cross_twice d, cross_twice d⟩, fun a b => ?_⟩
  change adjacency (cross d a) (cross d b) ↔ adjacency a b
  have forward : (d - a.1) - (d - b.1) = b.1 - a.1 := by ring
  have backward : (d - b.1) - (d - a.1) = a.1 - b.1 := by ring
  rcases a with ⟨a, ba⟩
  rcases b with ⟨b, bb⟩
  cases ba <;> cases bb <;> simp [cross, adjacency, forward, backward]

theorem reflected_square (d : Label) : reflected d * reflected d = 1 :=
  Subtype.ext (Equiv.ext (cross_twice d))

theorem vertexTransitive : IsVertexTransitive graph := by
  rintro ⟨x, b⟩ ⟨y, c⟩
  by_cases same : b = c
  · refine ⟨translate (y - x), ?_⟩
    change (x + (y - x), b) = (y, c)
    exact Prod.ext (by ring) same
  · refine ⟨reflected (x + y), ?_⟩
    change (x + y - x, !b) = (y, c)
    exact Prod.ext (by ring) (by cases b <;> cases c <;> simp_all)

theorem reverse_edge (x y : Vertex) (edge : graph.Adj x y) :
    ∃ f : GraphAut graph, f * f = 1 ∧ f.val x = y ∧ f.val y = x := by
  have different := opposite edge
  have flip (b c : Bool) (h : b ≠ c) : (!b) = c := by cases b <;> cases c <;> simp_all
  refine ⟨reflected (x.1 + y.1), reflected_square _, ?_, ?_⟩
  · change (x.1 + y.1 - x.1, !x.2) = y
    exact Prod.ext (by ring) (flip _ _ different)
  · change (x.1 + y.1 - y.1, !y.2) = x
    exact Prod.ext (by ring) (flip _ _ different.symm)

private theorem distinct_neighbor_left : ∀ u v i j : Label, u ≠ v → i ≠ j →
    allowed (i - u) → allowed (i - v) → allowed (j - u) → ¬ allowed (j - v) := by decide

private theorem distinct_neighbor_right : ∀ u v i j : Label, u ≠ v → i ≠ j →
    allowed (u - i) → allowed (v - i) → allowed (u - j) → ¬ allowed (v - j) := by decide

/-- Distinct neighbors of a vertex do not have a second common neighbor. -/
theorem unique_common_of_adj (a b x y : Vertex)
    (different : a ≠ b) (ax : graph.Adj a x) (bx : graph.Adj b x)
    (ay : graph.Adj a y) (by' : graph.Adj b y) : x = y := by
  rcases a with ⟨a, ba⟩
  rcases b with ⟨b, bb⟩
  rcases x with ⟨x, bx'⟩
  rcases y with ⟨y, by''⟩
  have dx := opposite ax
  have db := opposite bx
  have dy := opposite ay
  cases ba <;> cases bb <;> cases bx' <;> cases by'' <;> simp_all
  · by_contra distinct
    exact distinct_neighbor_left a b x y different distinct ax bx ay by'
  · by_contra distinct
    exact distinct_neighbor_right a b x y different distinct ax bx ay by'

private theorem left_step (x : Label) : graph.Adj (x, false) (x + 1, true) := by
  rw [adj_false_true, show x + 1 - x = 1 by ring]
  exact Or.inr (Or.inl rfl)

private theorem direct_edge (x : Label) : graph.Adj (x, false) (x, true) := by
  rw [adj_false_true, sub_self]
  exact Or.inl rfl

private theorem preserves_sides (f : GraphAut graph) (atZero : (f.val (0, false)).2 = false) (x : Vertex) :
    (f.val x).2 = x.2 := by
  have sidesNat (n : ℕ) : (f.val ((n : Label), false)).2 = false := by
    induction n with
    | zero => exact atZero
    | succ n ih =>
      rw [Nat.cast_succ]
      have one := opposite ((f.property _ _).mpr (left_step (n : Label)))
      have two := opposite ((f.property _ _).mpr (direct_edge ((n : Label) + 1)))
      rw [ih] at one
      generalize s : (f.val ((n : Label) + 1, true)).2 = a at one two
      generalize t : (f.val ((n : Label) + 1, false)).2 = b at two ⊢
      cases a <;> cases b <;> simp_all
  have left (n : Label) : (f.val (n, false)).2 = false := by
    simpa only [ZMod.natCast_zmod_val] using sidesNat n.val
  rcases x with ⟨n, s⟩
  cases s
  · exact left n
  · have edge := opposite ((f.property _ _).mpr (direct_edge n))
    rw [left] at edge
    generalize h : (f.val (n, true)).2 = a at edge ⊢
    cases a <;> simp_all

private def leftAction (f : GraphAut graph) (sides : ∀ x : Vertex, (f.val x).2 = x.2) : Equiv.Perm Label where
  toFun x := (f.val (x, false)).1
  invFun x := (f.val.symm (x, false)).1
  left_inv x := by
    have image : ((f.val (x, false)).1, false) = f.val (x, false) := Prod.ext rfl (sides (x, false)).symm
    change (f.val.symm ((f.val (x, false)).1, false)).1 = x
    rw [image, Equiv.symm_apply_apply]
  right_inv x := by
    have side : (f.val.symm (x, false)).2 = false := by
      have h := sides (f.val.symm (x, false))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have image : ((f.val.symm (x, false)).1, false) = f.val.symm (x, false) := Prod.ext rfl side.symm
    change (f.val ((f.val.symm (x, false)).1, false)).1 = x
    rw [image, Equiv.apply_symm_apply]

private def near (a b : Label) : Prop :=
  b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = -1 ∨ b - a = -2 ∨ b - a = -3

private instance (a b : Label) : Decidable (near a b) := inferInstanceAs
  (Decidable (b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = -1 ∨ b - a = -2 ∨ b - a = -3))

private theorem near_iff : ∀ a b : Label, near a b ↔
    a ≠ b ∧ ∃ i : Label, allowed (i - a) ∧ allowed (i - b) := by decide

private def nearCount (a b : Label) : ℕ :=
  (Finset.univ.filter (fun i : Label => near a i ∧ near b i)).card

private theorem step_iff_count : ∀ a b : Label, a ≠ b →
    ((b - a = 1 ∨ b - a = -1) ↔ nearCount a b = 4) := by decide

private theorem near_action (f : GraphAut graph) (sides : ∀ x : Vertex, (f.val x).2 = x.2)
    (a b : Label) : near (leftAction f sides a) (leftAction f sides b) ↔ near a b := by
  let e := leftAction f sides
  have image (x : Label) : f.val (x, false) = (e x, false) := Prod.ext rfl (sides _)
  have right (i : Label) : (f.val (i, true)).2 = true := sides _
  have liftForward (x i : Label) : allowed (i - x) → allowed ((f.val (i, true)).1 - e x) := by
    intro h
    have mapped := (f.property (x, false) (i, true)).mpr ((adj_false_true x i).mpr h)
    have rightImage : f.val (i, true) = ((f.val (i, true)).1, true) := Prod.ext rfl (right i)
    rw [image x, rightImage] at mapped
    exact (adj_false_true _ _).mp mapped
  constructor
  · intro h
    obtain ⟨different, i, ai, bi⟩ := (near_iff _ _).mp h
    have inverseSide : (f.val.symm (i, true)).2 = true := by
      have same := sides (f.val.symm (i, true))
      rw [Equiv.apply_symm_apply] at same
      exact same.symm
    let j := (f.val.symm (i, true)).1
    have inverse : f.val.symm (i, true) = (j, true) := Prod.ext rfl inverseSide
    have sends : f.val (j, true) = (i, true) := by rw [← inverse, Equiv.apply_symm_apply]
    have transfer (x : Label) (edge : allowed (i - e x)) : allowed (j - x) := by
      apply (adj_false_true x j).mp
      apply (f.property _ _).mp
      rw [image, sends]
      exact (adj_false_true _ _).mpr edge
    exact (near_iff _ _).mpr ⟨fun same => different (congrArg e same), j, transfer a ai, transfer b bi⟩
  · intro h
    obtain ⟨different, i, ai, bi⟩ := (near_iff _ _).mp h
    exact (near_iff _ _).mpr ⟨e.injective.ne different, _, liftForward a i ai, liftForward b i bi⟩

private theorem left_preserves_step (f : GraphAut graph) (sides : ∀ x : Vertex, (f.val x).2 = x.2)
    (a b : Label) (step : b - a = 1 ∨ b - a = -1) :
    leftAction f sides b - leftAction f sides a = 1 ∨ leftAction f sides b - leftAction f sides a = -1 := by
  let e := leftAction f sides
  have different : a ≠ b := by
    intro same
    subst b
    simp only [sub_self] at step
    exact (by decide : ¬ ((0 : Label) = 1 ∨ (0 : Label) = -1)) step
  have countEq : nearCount a b = nearCount (e a) (e b) := by
    have h := Nat.card_congr (Equiv.subtypeEquiv e (p := fun i => near a i ∧ near b i)
      (q := fun i => near (e a) i ∧ near (e b) i) (fun i =>
        (near_action f sides a i).symm.and (near_action f sides b i).symm))
    simpa only [nearCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  exact (step_iff_count _ _ (e.injective.ne different)).mpr
    (countEq.symm.trans ((step_iff_count a b different).mp step))

private theorem no_reflected_neighborhood : ∀ j : Label, ∃ x : Label,
    allowed (0 - x) ∧ ¬ allowed (j - (1 - x)) := by decide

/-- The ordered orbit of the pair is disjoint from its transpose. -/
theorem cannot_exchange_reference_pair (f : GraphAut graph) :
    ¬ (f.val (0, false) = (1, false) ∧ f.val (1, false) = (0, false)) := by
  rintro ⟨forward, backward⟩
  have sides := preserves_sides f (congrArg Prod.snd forward)
  let e := leftAction f sides
  have zero : e 0 = 1 := congrArg Prod.fst forward
  have one : e 1 = 0 := congrArg Prod.fst backward
  have reflectedNat (n : ℕ) : e (n : Label) = 1 - (n : Label) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa using zero
    | one => simpa using one
    | more n ih next =>
      have step : ((n + 2 : ℕ) : Label) - ((n + 1 : ℕ) : Label) = 1 := by
        push_cast
        ring
      have action := left_preserves_step f sides _ _ (Or.inl step)
      change e (((n + 2 : ℕ) : Label)) - e (((n + 1 : ℕ) : Label)) = 1 ∨
        e (((n + 2 : ℕ) : Label)) - e (((n + 1 : ℕ) : Label)) = -1 at action
      rcases action with inc | dec
      · rw [next] at inc
        have same : e (((n + 2 : ℕ) : Label)) = e (n : Label) := by
          rw [ih]
          push_cast at inc ⊢
          linear_combination inc
        have equal := e.injective same
        have impossible : (2 : Label) = 0 := by
          push_cast at equal
          linear_combination equal
        exact (by decide : (2 : Label) ≠ 0) impossible |>.elim
      · rw [next] at dec
        push_cast at dec ⊢
        linear_combination dec
  have reflectedAll (x : Label) : e x = 1 - x := by
    simpa only [ZMod.natCast_zmod_val] using reflectedNat x.val
  let j := (f.val (0, true)).1
  obtain ⟨x, source, impossible⟩ := no_reflected_neighborhood j
  have a : f.val (x, false) = (1 - x, false) := Prod.ext (reflectedAll x) (sides _)
  have b : f.val (0, true) = (j, true) := Prod.ext rfl (sides _)
  have adj := (f.property _ _).mpr ((adj_false_true x 0).mpr source)
  rw [a, b] at adj
  exact impossible ((adj_false_true _ _).mp adj)

def orientation (x y : Vertex) : Prop :=
  ∃ f : GraphAut graph, f.val (0, false) = x ∧ f.val (1, false) = y

theorem orientation_preserved (f : GraphAut graph) (x y : Vertex) :
    orientation (f.val x) (f.val y) ↔ orientation x y := by
  constructor
  · rintro ⟨g, gx, gy⟩
    refine ⟨f⁻¹ * g, ?_, ?_⟩
    · change f.val.symm (g.val (0, false)) = x
      rw [gx, Equiv.symm_apply_apply]
    · change f.val.symm (g.val (1, false)) = y
      rw [gy, Equiv.symm_apply_apply]
  · rintro ⟨g, gx, gy⟩
    exact ⟨f * g, congrArg f.val gx, congrArg f.val gy⟩

theorem orientation_asymmetric {x y : Vertex} (forward : orientation x y) : ¬ orientation y x := by
  obtain ⟨f, fx, fy⟩ := forward
  rintro ⟨g, gy, gx⟩
  apply cannot_exchange_reference_pair (f⁻¹ * g)
  constructor
  · change f.val.symm (g.val (0, false)) = (1, false)
    rw [gy, ← fy, Equiv.symm_apply_apply]
  · change f.val.symm (g.val (1, false)) = (0, false)
    rw [gx, ← fx, Equiv.symm_apply_apply]

private theorem orientation_left_direction (f : GraphAut graph) (a b : Label)
    (first : f.val (0, false) = (a, false)) (second : f.val (1, false) = (b, false)) :
    b - a = 1 := by
  have sides := preserves_sides f (congrArg Prod.snd first)
  have direction := left_preserves_step f sides 0 1 (Or.inl (by simp))
  have atZero : leftAction f sides 0 = a := congrArg Prod.fst first
  have atOne : leftAction f sides 1 = b := congrArg Prod.fst second
  rw [atZero, atOne] at direction
  rcases direction with positive | negative
  · exact positive
  · let g := translate (1 - a) * f
    have contradiction := cannot_exchange_reference_pair g
    exfalso
    apply contradiction
    constructor
    · change (translate (1 - a)).val (f.val (0, false)) = (1, false)
      rw [first]
      exact Prod.ext (by change a + (1 - a) = 1; ring) rfl
    · change (translate (1 - a)).val (f.val (1, false)) = (0, false)
      rw [second]
      exact Prod.ext (by change b + (1 - a) = 0; linear_combination negative) rfl

/-- A direct test for the reference orbital used by the graph reduction. -/
theorem orientation_iff (x y : Vertex) :
    orientation x y ↔ x.2 = y.2 ∧
      (if x.2 then y.1 - x.1 = -1 else y.1 - x.1 = 1) := by
  rcases x with ⟨a, sideA⟩
  rcases y with ⟨b, sideB⟩
  constructor
  · rintro ⟨f, first, second⟩
    cases sideA
    · have sides := preserves_sides f (congrArg Prod.snd first)
      have side : sideB = false := (congrArg Prod.snd second).symm.trans (sides (1, false))
      subst sideB
      exact ⟨rfl, orientation_left_direction f a b first second⟩
    · let g := reflected 0 * f
      have first' : g.val (0, false) = (0 - a, false) := by
        change (reflected 0).val (f.val (0, false)) = _
        rw [first]
        rfl
      have sides := preserves_sides g (congrArg Prod.snd first')
      have second' : g.val (1, false) = (0 - b, !sideB) := by
        change (reflected 0).val (f.val (1, false)) = _
        rw [second]
        rfl
      have side : (!sideB) = false := (congrArg Prod.snd second').symm.trans (sides (1, false))
      have eqSide : sideB = true := by cases sideB <;> simp_all
      subst sideB
      have direction := orientation_left_direction g (0 - a) (0 - b) first' second'
      refine ⟨rfl, ?_⟩
      change b - a = -1
      linear_combination -direction
  · rintro ⟨h, direction⟩
    change sideA = sideB at h
    subst sideB
    cases sideA
    · change b - a = 1 at direction
      refine ⟨translate a, ?_, ?_⟩
      · exact Prod.ext (by change 0 + a = a; simp) rfl
      · exact Prod.ext (by change 1 + a = b; linear_combination -direction) rfl
    · change b - a = -1 at direction
      refine ⟨reflected a, ?_, ?_⟩
      · exact Prod.ext (by change a - 0 = a; simp) rfl
      · exact Prod.ext (by change a - 1 = b; linear_combination -direction) rfl

end RSGPaper.EIGReference

end

-- Solutions.Work_EIGWreath
section

set_option autoImplicit false

namespace RSGPaper.EIGWreath

open RSGPaper.EIGOrderedClosure

def blockMap {X : Type} (sides : Equiv.Perm Bool) (actions : Bool → Equiv.Perm X) :
    Equiv.Perm (X × Bool) where
  toFun p := (actions p.2 p.1, sides p.2)
  invFun p := ((actions (sides.symm p.2)).symm p.1, sides.symm p.2)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv p := by
    apply Prod.ext <;> simp

@[simp] theorem blockMap_apply {X : Type} (sides : Equiv.Perm Bool)
    (actions : Bool → Equiv.Perm X) (p : X × Bool) :
    blockMap sides actions p = (actions p.2 p.1, sides p.2) := rfl

/-- Two independent copies of the label action and a permutation of the two copies. -/
def group {X : Type} (A : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm (X × Bool)) where
  carrier := {f | ∃ (sides : Equiv.Perm Bool) (actions : Bool → Equiv.Perm X),
    (∀ s, actions s ∈ A) ∧ f = blockMap sides actions}
  one_mem' := by
    refine ⟨1, fun _ => 1, fun _ => A.one_mem, ?_⟩
    apply Equiv.ext
    intro p
    rfl
  mul_mem' := by
    rintro f g ⟨t, a, inA, rfl⟩ ⟨u, b, inB, rfl⟩
    refine ⟨t * u, fun s => a (u s) * b s, fun s => A.mul_mem (inA _) (inB _), ?_⟩
    apply Equiv.ext
    intro p
    rfl
  inv_mem' := by
    rintro f ⟨t, a, inA, rfl⟩
    refine ⟨t.symm, fun s => (a (t.symm s))⁻¹, fun s => A.inv_mem (inA _), ?_⟩
    apply Equiv.ext
    intro p
    rfl

theorem blockMap_mem {X : Type} {A : Subgroup (Equiv.Perm X)} (sides : Equiv.Perm Bool)
    (actions : Bool → Equiv.Perm X) (inA : ∀ s, actions s ∈ A) : blockMap sides actions ∈ group A :=
  ⟨sides, actions, inA, rfl⟩

theorem same_copy_pair {X : Type} (A : Subgroup (Equiv.Perm X)) (s t : Bool) (a b c d : X) :
    (∃ f ∈ group A, f (a, s) = (c, t) ∧ f (b, s) = (d, t)) ↔
    ∃ f ∈ A, f a = c ∧ f b = d := by
  constructor
  · rintro ⟨f, ⟨sides, actions, members, rfl⟩, first, second⟩
    exact ⟨actions s, members s, congrArg Prod.fst first, congrArg Prod.fst second⟩
  · rintro ⟨f, mem, first, second⟩
    refine ⟨blockMap (Equiv.swap s t) (fun _ => f), blockMap_mem _ _ (fun _ => mem), ?_, ?_⟩
    · exact Prod.ext first (Equiv.swap_apply_left s t)
    · exact Prod.ext second (Equiv.swap_apply_left s t)

theorem cross_copy_pair {X : Type} (A : Subgroup (Equiv.Perm X))
    (transitive : ∀ a b : X, ∃ f ∈ A, f a = b)
    {a b c d : X × Bool} (cross : a.2 ≠ b.2) (cross' : c.2 ≠ d.2) :
    ∃ f ∈ group A, f a = c ∧ f b = d := by
  obtain ⟨g, inG, left⟩ := transitive a.1 c.1
  obtain ⟨h, inH, right⟩ := transitive b.1 d.1
  let side := Equiv.swap a.2 c.2
  have target : side a.2 = c.2 := Equiv.swap_apply_left _ _
  have rightSide : side b.2 = d.2 := by
    have different : side b.2 ≠ c.2 := by rw [← target]; exact side.injective.ne cross.symm
    generalize cEq : c.2 = C at different cross'
    generalize dEq : d.2 = D at cross' ⊢
    generalize sEq : side b.2 = B at different ⊢
    cases B <;> cases C <;> cases D <;> simp_all
  let action (s : Bool) := if s = a.2 then g else h
  refine ⟨blockMap side action, blockMap_mem _ _ (fun s => ?_), ?_, ?_⟩
  · by_cases sSame : s = a.2
    · simpa [action, sSame] using inG
    · simpa [action, sSame] using inH
  · exact Prod.ext (by simpa [action] using left) target
  · exact Prod.ext (by simpa [action, cross.symm] using right) rightSide

private theorem same_copy_preserved {X : Type} {A : Subgroup (Equiv.Perm X)}
    {f : Equiv.Perm (X × Bool)} (closed : f ∈ closure (group A)) (p q : X × Bool) :
    (f p).2 = (f q).2 ↔ p.2 = q.2 := by
  obtain ⟨g, ⟨sides, actions, _, rfl⟩, gp, gq⟩ := closed p q
  rw [← gp, ← gq]
  change sides p.2 = sides q.2 ↔ p.2 = q.2
  exact sides.injective.eq_iff

private def layerPerm {X : Type} (f : Equiv.Perm (X × Bool)) (sides : Equiv.Perm Bool)
    (projects : ∀ p, (f p).2 = sides p.2) (s : Bool) : Equiv.Perm X where
  toFun x := (f (x, s)).1
  invFun y := (f.symm (y, sides s)).1
  left_inv x := by
    have q : ((f (x, s)).1, sides s) = f (x, s) := Prod.ext rfl (projects (x, s)).symm
    change (f.symm ((f (x, s)).1, sides s)).1 = x
    rw [q, Equiv.symm_apply_apply]
  right_inv y := by
    let p := f.symm (y, sides s)
    have side : p.2 = s := by
      apply sides.injective
      rw [← projects p]
      exact congrArg Prod.snd (f.apply_symm_apply (y, sides s))
    change (f (p.1, s)).1 = y
    have q : (p.1, s) = p := Prod.ext rfl side.symm
    rw [q]
    exact congrArg Prod.fst (f.apply_symm_apply (y, sides s))

private theorem side_perm {X : Type} [Nonempty X] {A : Subgroup (Equiv.Perm X)}
    {f : Equiv.Perm (X × Bool)} (closed : f ∈ closure (group A)) :
    ∃ sides : Equiv.Perm Bool, ∀ p, (f p).2 = sides p.2 := by
  obtain ⟨root⟩ := (inferInstance : Nonempty X)
  let image (s : Bool) := (f (root, s)).2
  have injective : Function.Injective image := fun b c h => (same_copy_preserved closed (root, b) (root, c)).mp h
  let sides : Equiv.Perm Bool := Equiv.ofBijective image (⟨injective, Finite.surjective_of_injective injective⟩)
  refine ⟨sides, ?_⟩
  intro p
  exact (same_copy_preserved closed p (root, p.2)).mpr rfl

/-- Taking the ordered-pair closure commutes with making the two-copy wreath action. -/
theorem closure_group_eq {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X)) :
    closure (group A) = group (closure A) := by
  ext f
  constructor
  · intro closed
    obtain ⟨sides, projects⟩ := side_perm closed
    let layer := layerPerm f sides projects
    have inLayer (b : Bool) : layer b ∈ closure A := by
      intro x y
      obtain ⟨g, ⟨otherSides, actions, members, rfl⟩, first, second⟩ := closed (x, b) (y, b)
      exact ⟨actions b, members b, congrArg Prod.fst first, congrArg Prod.fst second⟩
    refine ⟨sides, layer, inLayer, ?_⟩
    apply Equiv.ext
    intro p
    exact Prod.ext rfl (projects p)
  · rintro ⟨sides, actions, inClosure, rfl⟩ p q
    by_cases same : p.2 = q.2
    · obtain ⟨a, member, fp, fq⟩ := inClosure p.2 p.1 q.1
      refine ⟨blockMap sides (fun _ => a), blockMap_mem _ _ (fun _ => member), ?_, ?_⟩
      · exact Prod.ext fp rfl
      · change (a q.1, sides q.2) = (actions q.2 q.1, sides q.2)
        rw [← same]
        exact Prod.ext fq rfl
    · obtain ⟨a, inA, fp, _⟩ := inClosure p.2 p.1 p.1
      obtain ⟨b, inB, fq, _⟩ := inClosure q.2 q.1 q.1
      let action (s : Bool) := if s = p.2 then a else b
      refine ⟨blockMap sides action, blockMap_mem _ _ (fun s => ?_), ?_, ?_⟩
      · by_cases h : s = p.2
        · simpa [action, h] using inA
        · simpa [action, h] using inB
      · exact Prod.ext (by simpa [action] using fp) rfl
      · exact Prod.ext (by simpa [action, Ne.symm same] using fq) rfl

end RSGPaper.EIGWreath

end

-- Solutions.Work_EIGCartesianInstances
section

set_option autoImplicit false

namespace RSGPaper.EIGCartesian

open RSGRecognition RSGPaper.EIGWreath

theorem reference_common_ne_two (v a b : EIGReference.Vertex)
    (first : EIGReference.graph.Adj v a) (second : EIGReference.graph.Adj v b) (different : a ≠ b) :
    (common EIGReference.graph a b).ncard ≠ 2 := by
  have single : common EIGReference.graph a b = {v} := by
    ext x
    change EIGReference.graph.Adj a x ∧ EIGReference.graph.Adj b x ↔ x = v
    exact ⟨fun h => EIGReference.unique_common_of_adj a b x v different h.1 h.2 first.symm second.symm,
      fun eq => eq.symm ▸ ⟨first.symm, second.symm⟩⟩
  rw [single, Set.ncard_singleton]
  decide

def double {X : Type} : SimpleGraph (X × Bool) where
  Adj p q := p.2 ≠ q.2
  symm := ⟨by intro a b h; exact Ne.symm h⟩
  loopless := ⟨by intro a; exact fun h => h rfl⟩

private theorem bool_opposite_same {a b c : Bool} (first : a ≠ c) (second : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

theorem double_connected {X : Type} [Nonempty X] : (double (X := X)).Connected := by
  obtain ⟨r⟩ := (inferInstance : Nonempty X)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨(r, false), ?_⟩
  rintro ⟨p, side⟩
  cases side
  · have first : (double (X := X)).Adj (r, false) (r, true) := Bool.false_ne_true
    have second : (double (X := X)).Adj (r, true) (p, false) := Ne.symm Bool.false_ne_true
    exact first.reachable.trans second.reachable
  · have edge : (double (X := X)).Adj (r, false) (p, true) := Bool.false_ne_true
    exact edge.reachable

theorem double_common_card {X : Type} {v a b : X × Bool}
    (first : (double (X := X)).Adj v a) (second : (double (X := X)).Adj v b) :
    (common (double (X := X)) a b).ncard = Nat.card X := by
  have sameSide : a.2 = b.2 := bool_opposite_same (Ne.symm first) (Ne.symm second)
  let e : common (double (X := X)) a b ≃ X :=
    { toFun := fun x => x.val.1
      invFun := fun x => ⟨(x, !a.2), bool_ne_not a.2, fun h => bool_ne_not a.2 (sameSide.trans h)⟩
      left_inv := fun x => by
        apply Subtype.ext
        have same : (!a.2) = x.val.2 :=
          bool_opposite_same (Ne.symm (bool_ne_not a.2)) (Ne.symm x.property.1)
        exact Prod.ext rfl same
      right_inv := fun _ => rfl }
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr e

theorem double_common_ne_two {X : Type} (large : 3 ≤ Nat.card X) (v a b : X × Bool)
    (first : (double (X := X)).Adj v a) (second : (double (X := X)).Adj v b) (_ : a ≠ b) :
    (common (double (X := X)) a b).ncard ≠ 2 := by
  rw [double_common_card first second]
  omega

theorem double_adj_iff_of_mem {X : Type} {A : Subgroup (Equiv.Perm X)} {f : Equiv.Perm (X × Bool)}
    (member : f ∈ group A) (x y : X × Bool) :
    (double (X := X)).Adj (f x) (f y) ↔ (double (X := X)).Adj x y := by
  obtain ⟨side, action, _, rfl⟩ := member
  change side x.2 ≠ side y.2 ↔ x.2 ≠ y.2
  exact not_congr side.injective.eq_iff

/-- The geometry graph on two copies already has a reversing involution in the wreath action at every edge. -/
theorem double_reverse_edge {X : Type} (A : Subgroup (Equiv.Perm X))
    (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (x y : X × Bool)
    (edge : (double (X := X)).Adj x y) :
    ∃ f ∈ group A, f * f = 1 ∧ f x = y ∧ f y = x := by
  obtain ⟨a, member, label⟩ := transitive x.1 y.1
  have inverse : a.symm y.1 = x.1 := a.symm_apply_eq.mpr label.symm
  let side := Equiv.swap x.2 y.2
  let actions (b : Bool) : Equiv.Perm X := if b = x.2 then a else a⁻¹
  let f := blockMap side actions
  have sideDiff : x.2 ≠ y.2 := edge
  have inA (b : Bool) : actions b ∈ A := by
    by_cases same : b = x.2
    · simpa [actions, same] using member
    · simpa [actions, same] using A.inv_mem member
  have sendsX : f x = y := Prod.ext (by simpa [f, actions] using label) (Equiv.swap_apply_left _ _)
  have sendsY : f y = x := Prod.ext (by simpa [f, actions, Ne.symm sideDiff] using inverse) (Equiv.swap_apply_right _ _)
  refine ⟨f, blockMap_mem _ _ inA, ?_, sendsX, sendsY⟩
  apply Equiv.ext
  rintro ⟨z, b⟩
  have choices : b = x.2 ∨ b = y.2 := by
    by_cases eq : b = x.2
    · exact Or.inl eq
    · exact Or.inr (bool_opposite_same eq (Ne.symm sideDiff))
  change f (f (z, b)) = (z, b)
  rcases choices with rfl | rfl
  · simp [f, side, actions, Ne.symm sideDiff]
  · simp [f, side, actions, Ne.symm sideDiff]

end RSGPaper.EIGCartesian

end

-- Solutions.Work_EIGProductGeometry
section

set_option autoImplicit false

namespace RSGPaper.EIGProductGeometry

open RSGRecognition SimpleGraph

def leftGeometry {X Y : Type} (G : SimpleGraph X) (p q : X × Y) : Prop :=
  G.Adj p.1 q.1 ∧ p.2 = q.2

def rightGeometry {X Y : Type} (H : SimpleGraph Y) (p q : X × Y) : Prop :=
  H.Adj p.2 q.2 ∧ p.1 = q.1

theorem split_of_constancy {X Y : Type} [Nonempty X] [Nonempty Y] (f : Equiv.Perm (X × Y))
    (left : ∀ p q, p.1 = q.1 → (f p).1 = (f q).1)
    (right : ∀ p q, p.2 = q.2 → (f p).2 = (f q).2) :
    ∃ (a : Equiv.Perm X) (b : Equiv.Perm Y), ∀ p : X × Y, f p = (a p.1, b p.2) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let a (x : X) := (f (x, y₀)).1
  let b (y : Y) := (f (x₀, y)).2
  have aImage (p : X × Y) : (f p).1 = a p.1 := left p (p.1, y₀) rfl
  have bImage (p : X × Y) : (f p).2 = b p.2 := right p (x₀, p.2) rfl
  have aBij : Function.Bijective a := by
    constructor
    · intro x y equal
      have sides : (f (x, y₀)).2 = (f (y, y₀)).2 := right _ _ rfl
      exact congrArg Prod.fst (f.injective (Prod.ext equal sides))
    · intro x
      obtain ⟨p, target⟩ := f.surjective (x, y₀)
      exact ⟨p.1, (aImage p).symm.trans (congrArg Prod.fst target)⟩
  have bBij : Function.Bijective b := by
    constructor
    · intro x y equal
      have sides : (f (x₀, x)).1 = (f (x₀, y)).1 := left _ _ rfl
      exact congrArg Prod.snd (f.injective (Prod.ext sides equal))
    · intro y
      obtain ⟨p, target⟩ := f.surjective (x₀, y)
      exact ⟨p.2, (bImage p).symm.trans (congrArg Prod.snd target)⟩
  exact ⟨Equiv.ofBijective a aBij, Equiv.ofBijective b bBij,
    fun p => Prod.ext (aImage p) (bImage p)⟩

private theorem constant_on_walk {X Y : Type} {G : SimpleGraph X} (image : X → Y)
    (preserves : ∀ x y, G.Adj x y → image x = image y) {x y : X} (path : G.Reachable x y) :
    image x = image y := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (preserves _ _ edge)

/-- The two geometry colors recover the factors of the product. -/
theorem split_geometry {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y}
    (connectedG : G.Connected) (connectedH : H.Connected) (f : Equiv.Perm (X × Y))
    (left : ∀ p q, leftGeometry G (f p) (f q) ↔ leftGeometry G p q)
    (right : ∀ p q, rightGeometry H (f p) (f q) ↔ rightGeometry H p q) :
    ∃ (a : GraphAut G) (b : GraphAut H), ∀ p : X × Y, f p = (a.val p.1, b.val p.2) := by
  letI : Nonempty X := connectedG.nonempty
  letI : Nonempty Y := connectedH.nonempty
  have constLeft (p q : X × Y) (same : p.1 = q.1) : (f p).1 = (f q).1 := by
    rcases p with ⟨x, p⟩
    rcases q with ⟨y, q⟩
    change x = y at same
    subst y
    exact constant_on_walk (fun i => (f (x, i)).1)
      (fun i j edge => ((right (x, i) (x, j)).mpr ⟨edge, rfl⟩).2) (connectedH p q)
  have constRight (p q : X × Y) (same : p.2 = q.2) : (f p).2 = (f q).2 := by
    rcases p with ⟨p, x⟩
    rcases q with ⟨q, y⟩
    change x = y at same
    subst y
    exact constant_on_walk (fun i => (f (i, x)).2)
      (fun i j edge => ((left (i, x) (j, x)).mpr ⟨edge, rfl⟩).2) (connectedG p q)
  obtain ⟨a, b, product⟩ := split_of_constancy f constLeft constRight
  obtain ⟨x₀⟩ := connectedG.nonempty
  obtain ⟨y₀⟩ := connectedH.nonempty
  have leftAut (x y : X) : G.Adj (a x) (a y) ↔ G.Adj x y := by
    have e := left (x, y₀) (y, y₀)
    rw [product, product] at e
    exact ⟨fun h => (e.mp ⟨h, rfl⟩).1, fun h => (e.mpr ⟨h, rfl⟩).1⟩
  have rightAut (x y : Y) : H.Adj (b x) (b y) ↔ H.Adj x y := by
    have e := right (x₀, x) (x₀, y)
    rw [product, product] at e
    exact ⟨fun h => (e.mp ⟨h, rfl⟩).1, fun h => (e.mpr ⟨h, rfl⟩).1⟩
  exact ⟨⟨a, leftAut⟩, ⟨b, rightAut⟩, product⟩

/-- Recover the actions on the two directions when an automorphism preserves coordinate fibers. -/
theorem split_cartesian {X : Type} [Nonempty X] {G : SimpleGraph X} (f : GraphAut (G □ G))
    (left : ∀ p q, p.1 = q.1 → (f.val p).1 = (f.val q).1)
    (right : ∀ p q, p.2 = q.2 → (f.val p).2 = (f.val q).2) :
    ∃ (a b : GraphAut G), ∀ p : X × X, f.val p = (a.val p.1, b.val p.2) := by
  obtain ⟨a, b, product⟩ := split_of_constancy f.val left right
  obtain ⟨root⟩ := (inferInstance : Nonempty X)
  have leftAut (x y : X) : G.Adj (a x) (a y) ↔ G.Adj x y := by
    have e := f.property (x, root) (y, root)
    rw [product, product, SimpleGraph.boxProd_adj_left, SimpleGraph.boxProd_adj_left] at e
    exact e
  have rightAut (x y : X) : G.Adj (b x) (b y) ↔ G.Adj x y := by
    have e := f.property (root, x) (root, y)
    rw [product, product, SimpleGraph.boxProd_adj_right, SimpleGraph.boxProd_adj_right] at e
    exact e
  exact ⟨⟨a, leftAut⟩, ⟨b, rightAut⟩, product⟩

end RSGPaper.EIGProductGeometry

end

-- Solutions.Work_EIGTransporterGraph
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure RSGPaper.EIGProductGeometry

abbrev Side (X : Type) := X × Bool
abbrev Ref := EIGReference.Vertex
abbrev Vertex (X : Type) := (Side X × Side X) × (Ref × Ref)

def pairOrbit {X : Type} (A : Subgroup (Equiv.Perm X)) (p q : X × X) : Prop :=
  ∃ g ∈ A, g p.1 = q.1 ∧ g p.2 = q.2

theorem pairOrbit_refl {X : Type} (A : Subgroup (Equiv.Perm X)) (p : X × X) : pairOrbit A p p :=
  ⟨1, A.one_mem, rfl, rfl⟩

theorem pairOrbit_symm {X : Type} {A : Subgroup (Equiv.Perm X)} {p q : X × X}
    (h : pairOrbit A p q) : pairOrbit A q p := by
  obtain ⟨g, member, a, b⟩ := h
  exact ⟨g⁻¹, A.inv_mem member, g.symm_apply_eq.mpr a.symm, g.symm_apply_eq.mpr b.symm⟩

theorem pairOrbit_trans {X : Type} {A : Subgroup (Equiv.Perm X)} {p q r : X × X}
    (first : pairOrbit A p q) (second : pairOrbit A q r) : pairOrbit A p r := by
  obtain ⟨g, inG, a, b⟩ := first
  obtain ⟨h, inH, c, d⟩ := second
  exact ⟨h * g, A.mul_mem inH inG, (congrArg h a).trans c, (congrArg h b).trans d⟩

theorem pairOrbit_distinct {X : Type} {A : Subgroup (Equiv.Perm X)} {p q : X × X}
    (h : pairOrbit A p q) (distinct : p.1 ≠ p.2) : q.1 ≠ q.2 := by
  obtain ⟨g, _, a, b⟩ := h
  exact fun same => distinct (g.injective (a.trans (same.trans b.symm)))

theorem orbit_action {X : Type} {A : Subgroup (Equiv.Perm X)}
    {g : Equiv.Perm X} (inClosure : g ∈ closure A) (r : X × X) (x y : X) :
    pairOrbit A r (g x, g y) ↔ pairOrbit A r (x, y) := by
  have steps : pairOrbit A (x, y) (g x, g y) := inClosure x y
  exact ⟨fun h => pairOrbit_trans h (pairOrbit_symm steps), fun h => pairOrbit_trans h steps⟩

theorem orientation_ne {x y : Ref} (h : EIGReference.orientation x y) : x ≠ y := by
  obtain ⟨f, first, second⟩ := h
  intro equal
  have same : ((0 : EIGReference.Label), false) = (1, false) :=
    f.val.injective (first.trans (equal.trans second.symm))
  exact (by decide : (0 : EIGReference.Label) ≠ 1) (congrArg Prod.fst same)

def designatedPair {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (x y : Side X) : Prop :=
  pairOrbit (EIGWreath.group A) ((u, false), (v, false)) (x, y) ∨
    pairOrbit (EIGWreath.group A) ((u, false), (v, false)) (y, x)

theorem designatedPair_symm {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {x y : Side X}
    (h : designatedPair A u v x y) : designatedPair A u v y x := h.symm

theorem designatedPair_ne {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {x y : Side X}
    (different : u ≠ v) (h : designatedPair A u v x y) : x ≠ y := by
  have pair : ((u, false) : Side X) ≠ (v, false) := fun same => different (congrArg Prod.fst same)
  exact h.elim (fun h => pairOrbit_distinct h pair) (fun h => Ne.symm (pairOrbit_distinct h pair))

def movesOne {X : Type} (r : X → X → Prop) (x y : X × X) : Prop :=
  (r x.1 y.1 ∧ x.2 = y.2) ∨ (r x.2 y.2 ∧ x.1 = y.1)

theorem movesOne_symm {X : Type} {r : X → X → Prop} (symmetric : ∀ x y, r x y → r y x)
    {x y : X × X} (h : movesOne r x y) : movesOne r y x :=
  h.imp (fun a => ⟨symmetric _ _ a.1, a.2.symm⟩) (fun a => ⟨symmetric _ _ a.1, a.2.symm⟩)

theorem movesOne_ne {X : Type} {r : X → X → Prop} (distinct : ∀ x y, r x y → x ≠ y)
    {x y : X × X} (h : movesOne r x y) : x ≠ y :=
  fun same => h.elim (fun h => distinct _ _ h.1 (congrArg Prod.fst same))
    (fun h => distinct _ _ h.1 (congrArg Prod.snd same))

def baseGeometry {X : Type} (x y : Vertex X) : Prop :=
  leftGeometry (EIGCartesian.double □ EIGCartesian.double) x y

def referenceGeometry {X : Type} (x y : Vertex X) : Prop :=
  rightGeometry (EIGReference.graph □ EIGReference.graph) x y

def orderedPattern {X : Type} (A : Subgroup (Equiv.Perm X)) (r : Side X × Side X)
    (x y : Vertex X) : Prop :=
  pairOrbit (EIGWreath.group A) r (x.1.1, y.1.1) ∧
    pairOrbit (EIGWreath.group A) r (y.1.2, x.1.2) ∧
    EIGReference.orientation x.2.1 y.2.1 ∧ EIGReference.orientation y.2.2 x.2.2

def orbital {X : Type} (A : Subgroup (Equiv.Perm X)) (r : Side X × Side X)
    (x y : Vertex X) : Prop :=
  orderedPattern A r x y ∨ orderedPattern A r y x

def designated {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (x y : Vertex X) : Prop :=
  movesOne (designatedPair A u v) x.1 y.1 ∧ movesOne EIGReference.graph.Adj x.2 y.2

/-- The simple graph obtained by forgetting the geometry, orbital, and designated edge colors. -/
def graph {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) : SimpleGraph (Vertex X) where
  Adj x y := baseGeometry x y ∨ referenceGeometry x y ∨
    (∃ r : Side X × Side X, r.1 ≠ r.2 ∧ orbital A r x y) ∨ designated A u v x y
  symm := ⟨by
    intro x y edge
    rcases edge with base | ref | ⟨r, different, orbit⟩ | desig
    · exact Or.inl ⟨base.1.symm, base.2.symm⟩
    · exact Or.inr (Or.inl ⟨ref.1.symm, ref.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, different, orbit.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨movesOne_symm (fun _ _ h => designatedPair_symm h) desig.1,
        movesOne_symm (fun _ _ h => h.symm) desig.2⟩))⟩
  loopless := ⟨by
    intro x edge
    rcases edge with base | ref | ⟨r, _, orbit⟩ | desig
    · exact (EIGCartesian.double □ EIGCartesian.double).irrefl base.1
    · exact (EIGReference.graph □ EIGReference.graph).irrefl ref.1
    · rcases orbit with form | form <;> exact (orientation_ne form.2.2.1) rfl
    · exact movesOne_ne (fun _ _ h => EIGReference.graph.ne_of_adj h) desig.2 rfl⟩

structure Respects {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (f : Equiv.Perm (Vertex X)) : Prop where
  base : ∀ x y, baseGeometry (f x) (f y) ↔ baseGeometry x y
  reference : ∀ x y, referenceGeometry (f x) (f y) ↔ referenceGeometry x y
  orbits : ∀ r, r.1 ≠ r.2 → ∀ x y, orbital A r (f x) (f y) ↔ orbital A r x y
  designated : ∀ x y, designated A u v (f x) (f y) ↔ designated A u v x y

def automorphism {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {f : Equiv.Perm (Vertex X)}
    (preserves : Respects A u v f) : GraphAut (graph A u v) := by
  refine ⟨f, fun x y => ?_⟩
  simp only [graph, preserves.base x y, preserves.reference x y, preserves.designated x y]
  have orbit : (∃ r : Side X × Side X, r.1 ≠ r.2 ∧ orbital A r (f x) (f y)) ↔
      ∃ r : Side X × Side X, r.1 ≠ r.2 ∧ orbital A r x y := by
    exact ⟨fun ⟨r, h, a⟩ => ⟨r, h, (preserves.orbits r h x y).mp a⟩,
      fun ⟨r, h, a⟩ => ⟨r, h, (preserves.orbits r h x y).mpr a⟩⟩
  rw [orbit]

theorem connected {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X)) (u v : X) :
    (graph A u v).Connected := by
  let base : SimpleGraph (Side X × Side X) := EIGCartesian.double □ EIGCartesian.double
  let ref : SimpleGraph (Ref × Ref) := EIGReference.graph □ EIGReference.graph
  have baseConnected : base.Connected := EIGCartesian.double_connected.boxProd EIGCartesian.double_connected
  have refConnected : ref.Connected := EIGReference.connected.boxProd EIGReference.connected
  have paths := baseConnected.boxProd refConnected
  have containment : base.boxProd ref ≤ graph A u v := by
    intro x y edge
    rcases edge with left | right
    · exact Or.inl left
    · exact Or.inr (Or.inl right)
  exact SimpleGraph.Connected.mono containment paths

end RSGPaper.EIGTransporterGraph

end

-- Solutions.Work_EIGTransporterActions
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure RSGPaper.EIGProductGeometry

theorem Respects.mul {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} {f g : Equiv.Perm (Vertex X)}
    (left : Respects A u v f) (right : Respects A u v g) : Respects A u v (f * g) :=
  ⟨fun x y => (left.base (g x) (g y)).trans (right.base x y),
    fun x y => (left.reference (g x) (g y)).trans (right.reference x y),
    fun r distinct x y => (left.orbits r distinct (g x) (g y)).trans (right.orbits r distinct x y),
    fun x y => (left.designated (g x) (g y)).trans (right.designated x y)⟩

theorem double_adj_iff_of_closure {X : Type} {A : Subgroup (Equiv.Perm X)} {f : Equiv.Perm (Side X)}
    (member : f ∈ closure (EIGWreath.group A)) (x y : Side X) :
    (EIGCartesian.double (X := X)).Adj (f x) (f y) ↔ (EIGCartesian.double (X := X)).Adj x y := by
  obtain ⟨g, inG, left, right⟩ := member x y
  rw [← left, ← right]
  exact EIGCartesian.double_adj_iff_of_mem inG x y

theorem designatedPair_action {X : Type} {A : Subgroup (Equiv.Perm X)} {f : Equiv.Perm (Side X)}
    (member : f ∈ closure (EIGWreath.group A)) (u v : X) (x y : Side X) :
    designatedPair A u v (f x) (f y) ↔ designatedPair A u v x y :=
  (orbit_action member _ x y).or (orbit_action member _ y x)

theorem movesOne_action {X : Type} {r : X → X → Prop} (a b : Equiv.Perm X)
    (keepsA : ∀ x y, r (a x) (a y) ↔ r x y) (keepsB : ∀ x y, r (b x) (b y) ↔ r x y)
    (x y : X × X) : movesOne r (a x.1, b x.2) (a y.1, b y.2) ↔ movesOne r x y := by
  simp only [movesOne, keepsA x.1 y.1, keepsB x.2 y.2, a.injective.eq_iff, b.injective.eq_iff]

abbrev CoordinateActions (X : Type) :=
  (Equiv.Perm (Side X) × Equiv.Perm (Side X)) × (GraphAut EIGReference.graph × GraphAut EIGReference.graph)

def coordinateHom (X : Type) : CoordinateActions X →* Equiv.Perm (Vertex X) where
  toFun p := (p.1.1.prodCongr p.1.2).prodCongr (p.2.1.val.prodCongr p.2.2.val)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def coordinateMap {X : Type} (a b : Equiv.Perm (Side X)) (p q : GraphAut EIGReference.graph) :
    Equiv.Perm (Vertex X) := coordinateHom X ((a, b), (p, q))

@[simp] theorem coordinateMap_apply {X : Type} (a b : Equiv.Perm (Side X))
    (p q : GraphAut EIGReference.graph) (x : Vertex X) :
    coordinateMap a b p q x = ((a x.1.1, b x.1.2), (p.val x.2.1, q.val x.2.2)) := rfl

theorem coordinateMap_respects {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (a b : Equiv.Perm (Side X)) (p q : GraphAut EIGReference.graph)
    (inA : a ∈ closure (EIGWreath.group A)) (inB : b ∈ closure (EIGWreath.group A)) :
    Respects A u v (coordinateMap a b p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [baseGeometry, leftGeometry, coordinateMap_apply, SimpleGraph.boxProd_adj,
      double_adj_iff_of_closure inA, double_adj_iff_of_closure inB, Prod.mk.injEq,
      a.injective.eq_iff, b.injective.eq_iff, p.val.injective.eq_iff, q.val.injective.eq_iff]
    simp only [Prod.ext_iff]
  · intro x y
    simp only [referenceGeometry, rightGeometry, coordinateMap_apply, SimpleGraph.boxProd_adj,
      p.property x.2.1 y.2.1, q.property x.2.2 y.2.2, Prod.mk.injEq,
      a.injective.eq_iff, b.injective.eq_iff, p.val.injective.eq_iff, q.val.injective.eq_iff]
    simp only [Prod.ext_iff]
  · intro r _ x y
    simp only [orbital, orderedPattern, coordinateMap_apply, orbit_action inA, orbit_action inB,
      EIGReference.orientation_preserved p, EIGReference.orientation_preserved q]
  · intro x y
    simp only [designated, coordinateMap_apply]
    exact (movesOne_action a b (designatedPair_action inA u v) (designatedPair_action inB u v) x.1 y.1).and
      (movesOne_action p.val q.val p.property q.property x.2 y.2)

theorem coordinateMap_pow {X : Type} {a b : Equiv.Perm (Side X)} {p q : GraphAut EIGReference.graph}
    {m : ℕ} (pa : a ^ m = 1) (pb : b ^ m = 1) (pp : p ^ m = 1) (pq : q ^ m = 1) :
    coordinateMap a b p q ^ m = 1 := by
  unfold coordinateMap
  rw [← map_pow, show (((a, b), (p, q)) : CoordinateActions X) ^ m = 1 from
    Prod.ext (Prod.ext pa pb) (Prod.ext pp pq), map_one]

def swapBoth (X : Type) : Equiv.Perm (Vertex X) :=
  (Equiv.prodComm (Side X) (Side X)).prodCongr (Equiv.prodComm Ref Ref)

@[simp] theorem swapBoth_apply {X : Type} (x : Vertex X) :
    swapBoth X x = ((x.1.2, x.1.1), (x.2.2, x.2.1)) := rfl

theorem swapBoth_respects {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) :
    Respects A u v (swapBoth X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [baseGeometry, leftGeometry, swapBoth_apply, SimpleGraph.boxProd_adj, Prod.mk.injEq, Prod.ext_iff]
    tauto
  · intro x y
    simp only [referenceGeometry, rightGeometry, swapBoth_apply, SimpleGraph.boxProd_adj, Prod.mk.injEq,
      Prod.ext_iff]
    tauto
  · intro r _ x y
    simp only [orbital, orderedPattern, swapBoth_apply]
    tauto
  · intro x y
    simp only [designated, movesOne, swapBoth_apply]
    tauto

theorem colored_transitive {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (transitive : ∀ a b : X, ∃ f ∈ A, f a = b) (x y : Vertex X) :
    ∃ f : Equiv.Perm (Vertex X), Respects A u v f ∧ f x = y := by
  have together (a b : Side X) : ∃ f ∈ EIGWreath.group A, f a = b := by
    obtain ⟨h, inH, sends⟩ := transitive a.1 b.1
    let f := EIGWreath.blockMap (Equiv.swap a.2 b.2) (fun _ => h)
    exact ⟨f, EIGWreath.blockMap_mem _ _ (fun _ => inH), Prod.ext sends (Equiv.swap_apply_left _ _)⟩
  obtain ⟨f, inF, a⟩ := together x.1.1 y.1.1
  obtain ⟨g, inG, b⟩ := together x.1.2 y.1.2
  obtain ⟨r, c⟩ := EIGReference.vertexTransitive x.2.1 y.2.1
  obtain ⟨s, d⟩ := EIGReference.vertexTransitive x.2.2 y.2.2
  exact ⟨coordinateMap f g r s, coordinateMap_respects A u v f g r s
    (le_closure _ inF) (le_closure _ inG), Prod.ext (Prod.ext a b) (Prod.ext c d)⟩

end RSGPaper.EIGTransporterGraph

end

-- Solutions.Work_EIGTransporterRecover
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure RSGPaper.EIGProductGeometry

def pinnedStart {X : Type} (u : X) : Vertex X :=
  (((u, false), (u, false)), ((0, false), (0, false)))

def pinnedEnd {X : Type} (u v : X) : Vertex X :=
  (((v, false), (u, false)), ((0, true), (0, false)))

theorem pinned_designated {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) :
    designated A u v (pinnedStart u) (pinnedEnd u v) := by
  refine ⟨Or.inl ⟨Or.inl (pairOrbit_refl _ _), rfl⟩, Or.inl ⟨?_, rfl⟩⟩
  exact (EIGReference.adj_false_true 0 0).mpr (Or.inl (sub_self 0))

theorem pinned_adjacent {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) :
    (graph A u v).Adj (pinnedStart u) (pinnedEnd u v) :=
  Or.inr (Or.inr (Or.inr (pinned_designated A u v)))

private theorem recover_independent {X : Type} [Nonempty X] {A : Subgroup (Equiv.Perm X)} {u v : X}
    (large : 3 ≤ Nat.card X) (distinct : u ≠ v) (f : Equiv.Perm (Vertex X)) (respects : Respects A u v f)
    (sends : f (pinnedStart u) = pinnedEnd u v) (returns : f (pinnedEnd u v) = pinnedStart u) :
    ∃ (a b : GraphAut (EIGCartesian.double (X := X))) (p q : GraphAut EIGReference.graph),
      ∀ x, f x = ((a.val x.1.1, b.val x.1.2), (p.val x.2.1, q.val x.2.2)) := by
  have base := (EIGCartesian.double_connected (X := X)).boxProd (EIGCartesian.double_connected (X := X))
  have ref := EIGReference.connected.boxProd EIGReference.connected
  obtain ⟨g, h, product⟩ := split_geometry base ref f respects.base respects.reference
  have gSends : g.val (pinnedStart u).1 = (pinnedEnd u v).1 :=
    congrArg Prod.fst ((product _).symm.trans sends)
  have gReturns : g.val (pinnedEnd u v).1 = (pinnedStart u).1 :=
    congrArg Prod.fst ((product _).symm.trans returns)
  have hSends : h.val (pinnedStart u).2 = (pinnedEnd u v).2 :=
    congrArg Prod.snd ((product _).symm.trans sends)
  have hReturns : h.val (pinnedEnd u v).2 = (pinnedStart u).2 :=
    congrArg Prod.snd ((product _).symm.trans returns)
  have baseDirection := EIGCartesian.coordinate_fibers EIGCartesian.double_connected
    (EIGCartesian.double_common_ne_two large) g
  have refDirection := EIGCartesian.coordinate_fibers EIGReference.connected
    EIGCartesian.reference_common_ne_two h
  rcases baseDirection with ⟨g1, g2⟩ | swaps
  · rcases refDirection with ⟨h1, h2⟩ | refSwaps
    · obtain ⟨a, b, baseProduct⟩ := split_cartesian g g1 g2
      obtain ⟨p, q, refProduct⟩ := split_cartesian h h1 h2
      refine ⟨a, b, p, q, fun x => ?_⟩
      rw [product x, baseProduct, refProduct]
    · have contradiction := refSwaps.2 (pinnedStart u).2 (pinnedEnd u v).2 rfl
      rw [hSends, hReturns] at contradiction
      have sides : true = false := congrArg Prod.snd contradiction
      exact (Bool.false_ne_true sides.symm).elim
  · have contradiction := swaps.2 (pinnedStart u).1 (pinnedEnd u v).1 rfl
    rw [gSends, gReturns] at contradiction
    have same : v = u := congrArg Prod.fst contradiction
    exact (distinct same.symm).elim

private theorem first_action_preserves_orbits {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X}
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y)
    (f : Equiv.Perm (Vertex X)) (respects : Respects A u v f)
    (a b : GraphAut (EIGCartesian.double (X := X))) (p q : GraphAut EIGReference.graph)
    (product : ∀ x, f x = ((a.val x.1.1, b.val x.1.2), (p.val x.2.1, q.val x.2.2))) :
    a.val ∈ closure (EIGWreath.group A) := by
  intro x y
  by_cases same : x = y
  · subst y
    obtain ⟨g, inG, sends⟩ := transitive x.1 (a.val x).1
    exact (EIGWreath.same_copy_pair A x.2 (a.val x).2 x.1 x.1 (a.val x).1 (a.val x).1).mpr
      ⟨g, inG, sends, sends⟩
  · let left : Vertex X := ((x, y), ((0, false), (1, false)))
    let right : Vertex X := ((y, x), ((1, false), (0, false)))
    have ref : EIGReference.orientation (0, false) (1, false) := ⟨1, rfl, rfl⟩
    have pattern : orderedPattern A (x, y) left right :=
      ⟨pairOrbit_refl _ _, pairOrbit_refl _ _, ref, ref⟩
    have result := (respects.orbits (x, y) same left right).mpr (Or.inl pattern)
    rcases result with forward | reversed
    · have h := forward.1
      rw [product left, product right] at h
      exact h
    · have h := reversed.2.2.1
      rw [product right, product left] at h
      have oriented := (EIGReference.orientation_preserved p (0, false) (1, false)).mpr ref
      exact (EIGReference.orientation_asymmetric oriented h).elim

/-- Recover the pinned involution from any color-preserving reversal of the chosen edge. -/
theorem recover_transporter {X : Type} [Nonempty X] {A : Subgroup (Equiv.Perm X)} {u v : X}
    (large : 3 ≤ Nat.card X) (distinct : u ≠ v)
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y)
    (f : Equiv.Perm (Vertex X)) (respects : Respects A u v f) (square : f * f = 1)
    (sends : f (pinnedStart u) = pinnedEnd u v) (returns : f (pinnedEnd u v) = pinnedStart u) :
    ∃ g ∈ closure A, g * g = 1 ∧ g u = v ∧ g v = u := by
  obtain ⟨a, b, p, q, product⟩ := recover_independent large distinct f respects sends returns
  have inClosed := first_action_preserves_orbits transitive f respects a b p q product
  have aSends : a.val (u, false) = (v, false) :=
    congrArg (fun x : Vertex X => x.1.1) ((product _).symm.trans sends)
  have aReturns : a.val (v, false) = (u, false) :=
    congrArg (fun x : Vertex X => x.1.1) ((product _).symm.trans returns)
  have aInvolutive (x : Side X) : a.val (a.val x) = x := by
    let site : Vertex X := ((x, (u, false)), ((0, false), (0, false)))
    have twice : f (f site) = site := congrArg (fun g : Equiv.Perm (Vertex X) => g site) square
    have h := congrArg (fun x : Vertex X => x.1.1) twice
    rw [product (f site), product site] at h
    exact h
  rw [EIGWreath.closure_group_eq A] at inClosed
  obtain ⟨side, actions, members, aEq⟩ := inClosed
  rw [aEq] at aSends aReturns aInvolutive
  have fixedSide : side false = false := congrArg Prod.snd aSends
  refine ⟨actions false, members false, ?_, congrArg Prod.fst aSends, congrArg Prod.fst aReturns⟩
  apply Equiv.ext
  intro x
  have h := congrArg Prod.fst (aInvolutive (x, false))
  change (actions false) ((actions false) x) = x
  simpa only [EIGWreath.blockMap_apply, fixedSide] using h

end RSGPaper.EIGTransporterGraph

end

-- Solutions.Work_EIGTransporterForward
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure

def ColoredExchange {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (power : ℕ)
    (x y : Vertex X) : Prop :=
  ∃ f : Equiv.Perm (Vertex X), Respects A u v f ∧ f ^ power = 1 ∧ f x = y ∧ f y = x

private theorem power_of_square {K : Type} [Monoid K] {f : K} (square : f * f = 1) (n : ℕ) :
    f ^ (2 * n) = 1 := by rw [pow_mul, pow_two, square, one_pow]

private theorem paired_exchange {X K : Type} [Monoid K] {r : X → X → Prop}
    (act : K → X → X) (identity : ∀ x, act 1 x = x) (m : ℕ)
    (witness : ∀ x y, r x y → ∃ f : K, f ^ m = 1 ∧ act f x = y ∧ act f y = x)
    (x y : X × X) (edge : movesOne r x y) :
    ∃ a b : K, a ^ m = 1 ∧ b ^ m = 1 ∧ (act a x.1, act b x.2) = y ∧ (act a y.1, act b y.2) = x := by
  rcases edge with ⟨first, same⟩ | ⟨second, same⟩
  · obtain ⟨a, pow, forward, backward⟩ := witness _ _ first
    exact ⟨a, 1, pow, one_pow _,
      Prod.ext forward ((identity _).trans same), Prod.ext backward ((identity _).trans same.symm)⟩
  · obtain ⟨b, pow, forward, backward⟩ := witness _ _ second
    exact ⟨1, b, one_pow _, pow,
      Prod.ext ((identity _).trans same) forward, Prod.ext ((identity _).trans same.symm) backward⟩

private theorem combine {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (m : ℕ) (x y : Vertex X)
    (a b : closure (EIGWreath.group A)) (p q : GraphAut EIGReference.graph)
    (pa : a ^ m = 1) (pb : b ^ m = 1) (pp : p ^ m = 1) (pq : q ^ m = 1)
    (base : (a.val x.1.1, b.val x.1.2) = y.1) (baseBack : (a.val y.1.1, b.val y.1.2) = x.1)
    (ref : (p.val x.2.1, q.val x.2.2) = y.2) (refBack : (p.val y.2.1, q.val y.2.2) = x.2) :
    ColoredExchange A u v m x y := by
  let coercion := (closure (EIGWreath.group A)).subtype
  have aPower : a.val ^ m = 1 := by
    have h := congrArg coercion pa
    rw [map_pow, map_one] at h
    exact h
  have bPower : b.val ^ m = 1 := by
    have h := congrArg coercion pb
    rw [map_pow, map_one] at h
    exact h
  exact ⟨coordinateMap a.val b.val p q, coordinateMap_respects A u v a.val b.val p q a.property b.property,
    coordinateMap_pow aPower bPower pp pq, Prod.ext base ref, Prod.ext baseBack refBack⟩

private theorem base_geometry_witness {X : Type} (A : Subgroup (Equiv.Perm X))
    (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (m : ℕ) (x y : Side X)
    (edge : (EIGCartesian.double (X := X)).Adj x y) :
    ∃ f : closure (EIGWreath.group A), f ^ (2 * m) = 1 ∧ f.val x = y ∧ f.val y = x := by
  obtain ⟨f, member, square, forward, backward⟩ := EIGCartesian.double_reverse_edge A transitive x y edge
  refine ⟨⟨f, le_closure _ member⟩, ?_, forward, backward⟩
  exact Subtype.ext (power_of_square square m)

private theorem ref_geometry_witness (m : ℕ) (x y : Ref) (edge : EIGReference.graph.Adj x y) :
    ∃ f : GraphAut EIGReference.graph, f ^ (2 * m) = 1 ∧ f.val x = y ∧ f.val y = x := by
  obtain ⟨f, square, forward, backward⟩ := EIGReference.reverse_edge x y edge
  exact ⟨f, power_of_square square m, forward, backward⟩

private theorem reverse_base_geometry {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (m : ℕ) (x y : Vertex X)
    (edge : baseGeometry x y) : ColoredExchange A u v (2 * m) x y := by
  obtain ⟨a, b, pa, pb, forward, backward⟩ :=
    paired_exchange (fun (f : closure (EIGWreath.group A)) p => f.val p) (fun _ => rfl)
      (2 * m) (base_geometry_witness A transitive m) x.1 y.1 edge.1
  exact combine A u v (2 * m) x y a b 1 1 pa pb (one_pow _) (one_pow _) forward backward
    edge.2 edge.2.symm

private theorem reverse_ref_geometry {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (m : ℕ) (x y : Vertex X) (edge : referenceGeometry x y) :
    ColoredExchange A u v (2 * m) x y := by
  obtain ⟨a, b, pa, pb, forward, backward⟩ :=
    paired_exchange (fun (f : GraphAut EIGReference.graph) p => f.val p) (fun _ => rfl)
      (2 * m) (ref_geometry_witness m) x.2 y.2 edge.1
  exact combine A u v (2 * m) x y 1 1 a b (one_pow _) (one_pow _) pa pb
    edge.2 edge.2.symm forward backward

private theorem reverse_ordered_pattern {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X)
    (m : ℕ) (x y : Vertex X) (r : Side X × Side X) (edge : orderedPattern A r x y) :
    ColoredExchange A u v (2 * m) x y := by
  obtain ⟨a, inA, b1, b2⟩ := pairOrbit_trans (pairOrbit_symm edge.2.1) edge.1
  obtain ⟨refL, left1, left2⟩ := edge.2.2.1
  obtain ⟨refR, right1, right2⟩ := edge.2.2.2
  let b := refL * refR⁻¹
  have c1 : b.val y.2.2 = x.2.1 := by
    change refL.val (refR.val.symm y.2.2) = x.2.1
    rw [← right1, Equiv.symm_apply_apply, left1]
  have c2 : b.val x.2.2 = y.2.1 := by
    change refL.val (refR.val.symm x.2.2) = y.2.1
    rw [← right2, Equiv.symm_apply_apply, left2]
  let f := (twistedSwap a).prodCongr (twistedSwap b.val)
  have representation : f = coordinateMap a a⁻¹ b b⁻¹ * swapBoth X := Equiv.ext fun _ => rfl
  have respects : Respects A u v f := by
    rw [representation]
    exact (coordinateMap_respects A u v a a⁻¹ b b⁻¹ (le_closure _ inA)
      (le_closure _ ((EIGWreath.group A).inv_mem inA))).mul (swapBoth_respects A u v)
  have square : f * f = 1 := by
    apply Equiv.ext
    intro site
    exact Prod.ext ((twistedSwap a).left_inv site.1) ((twistedSwap b.val).left_inv site.2)
  obtain ⟨base, baseBack⟩ := twistedSwap_exchanges a (a := x.1) (b := y.1) b1 b2
  obtain ⟨ref, refBack⟩ := twistedSwap_exchanges b.val (a := x.2) (b := y.2) c1 c2
  exact ⟨f, respects, power_of_square square m, Prod.ext base ref, Prod.ext baseBack refBack⟩

private def blockActions (X : Type) : (Bool → Equiv.Perm X) →* Equiv.Perm (Side X) where
  toFun actions := EIGWreath.blockMap 1 actions
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

private theorem designated_pair_witness {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X))
    (u v : X) (m : ℕ) (g : Equiv.Perm X) (inG : g ∈ closure A)
    (power : g ^ m = 1) (sends : g u = v) (returns : g v = u) (x y : Side X)
    (edge : designatedPair A u v x y) :
    ∃ f : closure (EIGWreath.group A), f ^ m = 1 ∧ f.val x = y ∧ f.val y = x := by
  let actions (s : Bool) : Equiv.Perm X := if s then 1 else g
  let lifted := blockActions X actions
  have membership : lifted ∈ closure (EIGWreath.group A) := by
    rw [EIGWreath.closure_group_eq]
    apply EIGWreath.blockMap_mem
    intro s
    cases s
    · exact inG
    · exact (closure A).one_mem
  have liftPow : lifted ^ m = 1 := by
    change (blockActions X actions) ^ m = 1
    have powers : actions ^ m = 1 := by
      funext s
      change (actions s) ^ m = 1
      cases s
      · exact power
      · exact one_pow _
    rw [← map_pow, powers, map_one]
  have liftForward : lifted (u, false) = (v, false) := Prod.ext sends rfl
  have liftBack : lifted (v, false) = (u, false) := Prod.ext returns rfl
  have orbit_has_exchange (a b : Side X) (orbit : pairOrbit (EIGWreath.group A) ((u, false), (v, false)) (a, b)) :
      ∃ f : closure (EIGWreath.group A), f ^ m = 1 ∧ f.val a = b ∧ f.val b = a := by
    obtain ⟨h, inH, hA, hB⟩ := orbit
    change h (u, false) = a at hA
    change h (v, false) = b at hB
    let f := h * lifted * h⁻¹
    have hClosed := le_closure (EIGWreath.group A) inH
    have mem := (closure (EIGWreath.group A)).mul_mem
      ((closure (EIGWreath.group A)).mul_mem hClosed membership)
      ((closure (EIGWreath.group A)).inv_mem hClosed)
    have fPow : f ^ m = 1 := by
      change (MulAut.conj h lifted) ^ m = 1
      rw [← map_pow, liftPow, map_one]
    refine ⟨⟨f, mem⟩, Subtype.ext fPow, ?_, ?_⟩
    · change h (lifted (h.symm a)) = b
      rw [← hA, Equiv.symm_apply_apply, liftForward, hB]
    · change h (lifted (h.symm b)) = a
      rw [← hB, Equiv.symm_apply_apply, liftBack, hA]
  rcases edge with forward | backward
  · exact orbit_has_exchange x y forward
  · obtain ⟨f, pow, send, back⟩ := orbit_has_exchange y x backward
    exact ⟨f, pow, back, send⟩

theorem every_colored_edge_exchange {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X))
    (u v : X) (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) (m : ℕ)
    (pinned : ∃ g ∈ closure A, g ^ (2 * m) = 1 ∧ g u = v ∧ g v = u)
    (x y : Vertex X) (edge : (graph A u v).Adj x y) : ColoredExchange A u v (2 * m) x y := by
  rcases edge with base | ref | ⟨r, _, orbitalEdge⟩ | desig
  · exact reverse_base_geometry A u v transitive m x y base
  · exact reverse_ref_geometry A u v m x y ref
  · rcases orbitalEdge with forward | backward
    · exact reverse_ordered_pattern A u v m x y r forward
    · obtain ⟨f, respect, pow, fwd, back⟩ := reverse_ordered_pattern A u v m y x r backward
      exact ⟨f, respect, pow, back, fwd⟩
  · obtain ⟨g, member, pow, fwd, back⟩ := pinned
    obtain ⟨a, b, pa, pb, first, firstBack⟩ :=
      paired_exchange (fun (f : closure (EIGWreath.group A)) p => f.val p) (fun _ => rfl)
        (2 * m) (designated_pair_witness A u v (2 * m) g member pow fwd back) x.1 y.1 desig.1
    obtain ⟨p, q, pp, pq, second, secondBack⟩ :=
      paired_exchange (fun (f : GraphAut EIGReference.graph) p => f.val p) (fun _ => rfl)
        (2 * m) (ref_geometry_witness m) x.2 y.2 desig.2
    exact combine A u v (2 * m) x y a b p q pa pb pp pq first firstBack second secondBack

theorem colored_eig_iff {X : Type} [Nonempty X] (A : Subgroup (Equiv.Perm X)) (u v : X)
    (large : 3 ≤ Nat.card X) (distinct : u ≠ v) (transitive : ∀ x y : X, ∃ f ∈ A, f x = y) :
    (∀ x y, (graph A u v).Adj x y → ColoredExchange A u v 2 x y) ↔
      ∃ g ∈ closure A, g * g = 1 ∧ g u = v ∧ g v = u := by
  constructor
  · intro all
    obtain ⟨f, respects, square, forward, backward⟩ :=
      all _ _ (pinned_adjacent A u v)
    exact recover_transporter large distinct transitive f respects (by simpa only [pow_two] using square)
      forward backward
  · rintro ⟨g, member, square, forward, backward⟩ x y edge
    exact every_colored_edge_exchange A u v transitive 1
      ⟨g, member, power_of_square square 1, forward, backward⟩ x y edge

end RSGPaper.EIGTransporterGraph

end

-- Solutions.Work_EIGColorLift
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

open RSGRecognition

structure Palette (V : Type) (s : ℕ) where
  color : V → V → Option (Fin s)
  symm : ∀ a b, color a b = color b a
  loopless : ∀ a, color a a = none

def baseGraph {V : Type} {s : ℕ} (palette : Palette V s) : SimpleGraph V where
  Adj a b := ∃ c, palette.color a b = some c
  symm := ⟨by
    rintro a b ⟨c, edge⟩
    exact ⟨c, (palette.symm b a).trans edge⟩⟩
  loopless := ⟨by
    rintro a ⟨c, edge⟩
    rw [palette.loopless a] at edge
    cases edge⟩

def Band (q c : ℕ) (difference : ZMod q) : Prop :=
  ∃ i : Fin (2 * c + 1), (i.val : ZMod q) - (c : ZMod q) = difference

theorem band_zero (q c : ℕ) : Band q c 0 :=
  ⟨⟨c, by omega⟩, sub_self _⟩

theorem band_neg {q c : ℕ} {difference : ZMod q} (seen : Band q c difference) :
    Band q c (-difference) := by
  obtain ⟨i, equation⟩ := seen
  have hi : i.val ≤ 2 * c := by have := i.isLt; omega
  refine ⟨⟨2 * c - i.val, by omega⟩, ?_⟩
  change ((2 * c - i.val : ℕ) : ZMod q) - (c : ZMod q) = -difference
  rw [Nat.cast_sub hi, ← equation]
  push_cast
  ring

theorem band_mono {q a b : ℕ} (radius : a ≤ b) {difference : ZMod q} (seen : Band q a difference) :
    Band q b difference := by
  obtain ⟨i, equation⟩ := seen
  refine ⟨⟨i.val + (b - a), by have := i.isLt; omega⟩, ?_⟩
  change ((i.val + (b - a) : ℕ) : ZMod q) - (b : ZMod q) = difference
  rw [Nat.cast_add, Nat.cast_sub radius, ← equation]
  ring

abbrev Vertex (V : Type) (q : ℕ) := V × ZMod q

def adjacency {V : Type} {s q : ℕ} (palette : Palette V s) (x y : Vertex V q) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    ∃ c, palette.color x.1 y.1 = some c ∧ Band q (c.val + 1) (y.2 - x.2)

/-- Replace each vertex by a clique of cyclic labels and each colored edge by a band of label pairs. -/
def graph {V : Type} {s : ℕ} (palette : Palette V s) (q : ℕ) : SimpleGraph (Vertex V q) where
  Adj := adjacency palette
  symm := ⟨by
    intro a b edge
    rcases edge with ⟨same, diff⟩ | ⟨c, color, band⟩
    · exact Or.inl ⟨same.symm, Ne.symm diff⟩
    · exact Or.inr ⟨c, (palette.symm b.1 a.1).trans color, by simpa only [neg_sub] using band_neg band⟩⟩
  loopless := ⟨by
    rintro a (⟨_, different⟩ | ⟨_, color, _⟩)
    · exact different rfl
    · rw [palette.loopless] at color
      cases color⟩

theorem connected {V : Type} {s q : ℕ} {palette : Palette V s} (h : (baseGraph palette).Connected) :
    (graph palette q).Connected := by
  let embed : baseGraph palette →g graph palette q :=
    ⟨fun u => (u, 0), by
      rintro a b ⟨c, color⟩
      exact Or.inr ⟨c, color, by simpa only [sub_self] using band_zero q (c.val + 1)⟩⟩
  obtain ⟨root⟩ := h.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨embed root, ?_⟩
  rintro ⟨u, label⟩
  have path : (graph palette q).Reachable (embed root) (u, 0) := (h root u).map embed
  by_cases same : label = 0
  · simpa only [same] using path
  · have edge : (graph palette q).Adj (u, 0) (u, label) := Or.inl ⟨rfl, Ne.symm same⟩
    exact path.trans edge.reachable

def translate {q : ℕ} (k : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := x + k
  invFun x := x - k
  left_inv x := by simp
  right_inv x := by simp

def reflect {q : ℕ} (k : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := k - x
  invFun x := k - x
  left_inv x := by ring
  right_inv x := by ring

theorem reflect_square {q : ℕ} (k : ZMod q) : reflect k * reflect k = 1 :=
  Equiv.ext fun x => (reflect k).left_inv x

theorem translate_preserves_band {q : ℕ} (k : ZMod q) (c : ℕ) (i j : ZMod q) :
    Band q c (translate k j - translate k i) ↔ Band q c (j - i) := by
  change Band q c (j + k - (i + k)) ↔ Band q c (j - i)
  rw [show j + k - (i + k) = j - i by ring]

theorem reflect_preserves_band {q : ℕ} (k : ZMod q) (c : ℕ) (i j : ZMod q) :
    Band q c (reflect k j - reflect k i) ↔ Band q c (j - i) := by
  change Band q c (k - j - (k - i)) ↔ Band q c (j - i)
  rw [show k - j - (k - i) = -(j - i) by ring]
  exact ⟨fun h => by simpa only [neg_neg] using band_neg h, band_neg⟩

def lift {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : Equiv.Perm V) (label : Equiv.Perm (ZMod q))
    (keepsColor : ∀ u v, palette.color (base u) (base v) = palette.color u v)
    (keepsBand : ∀ c i j, Band q c (label j - label i) ↔ Band q c (j - i)) :
    GraphAut (graph palette q) := by
  refine ⟨base.prodCongr label, fun x y => ?_⟩
  change ((base x.1 = base y.1 ∧ label x.2 ≠ label y.2) ∨
    ∃ c, palette.color (base x.1) (base y.1) = some c ∧ Band q (c.val + 1) (label y.2 - label x.2)) ↔
      ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ ∃ c, palette.color x.1 y.1 = some c ∧ Band q (c.val + 1) (y.2 - x.2))
  simp only [base.injective.eq_iff, ne_eq, label.injective.eq_iff, keepsColor x.1 y.1, keepsBand]

@[simp] theorem lift_apply {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : Equiv.Perm V) (label : Equiv.Perm (ZMod q))
    (keepsColor : ∀ u v, palette.color (base u) (base v) = palette.color u v)
    (keepsBand : ∀ c i j, Band q c (label j - label i) ↔ Band q c (j - i)) (x : Vertex V q) :
    (lift base label keepsColor keepsBand).val x = (base x.1, label x.2) := rfl

theorem vertexTransitive {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : ∀ x y : V, ∃ f : Equiv.Perm V, (∀ u v, palette.color (f u) (f v) = palette.color u v) ∧ f x = y) :
    IsVertexTransitive (graph palette q) := by
  intro x y
  obtain ⟨f, color, sends⟩ := base x.1 y.1
  let shift := y.2 - x.2
  refine ⟨lift f (translate shift) color (translate_preserves_band shift), Prod.ext sends ?_⟩
  change x.2 + (y.2 - x.2) = y.2
  ring

end RSGPaper.EIGColorLift

end

-- Solutions.Work_EIGPalette
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

private noncomputable def pick {V C : Type} {s : ℕ} (index : C ↪ Fin s) (R : C → V → V → Prop)
    (x y : V) : Option (Fin s) := by
  classical
  exact if h : ∃ c, R c x y then some (index (Classical.choose h)) else none

private theorem pick_eq_some {V C : Type} {s : ℕ} (index : C ↪ Fin s) {R : C → V → V → Prop}
    (unique : ∀ x y c d, R c x y → R d x y → c = d) (c : C) (x y : V) :
    pick index R x y = some (index c) ↔ R c x y := by
  unfold pick
  split
  · rename_i has
    constructor
    · intro equals
      have e : Classical.choose has = c := index.injective (Option.some.inj equals)
      exact e ▸ Classical.choose_spec has
    · intro yes
      have e := unique x y (Classical.choose has) c (Classical.choose_spec has) yes
      rw [e]
  · rename_i absent
    constructor
    · intro impossible
      cases impossible
    · intro yes
      exact (absent ⟨c, yes⟩).elim

private theorem pick_preserves {V C : Type} {s : ℕ} (index : C ↪ Fin s) {R : C → V → V → Prop}
    (unique : ∀ x y c d, R c x y → R d x y → c = d) {x y u v : V}
    (same : ∀ c, R c x y ↔ R c u v) : pick index R x y = pick index R u v := by
  classical
  by_cases existsColor : ∃ c, R c x y
  · obtain ⟨c, selected⟩ := existsColor
    rw [(pick_eq_some index unique c x y).mpr selected, (pick_eq_some index unique c u v).mpr ((same c).mp selected)]
  · have absent : ¬ ∃ c, R c u v := fun ⟨c, h⟩ => existsColor ⟨c, (same c).mpr h⟩
    simp [pick, existsColor, absent]

/-- Number pairwise disjoint symmetric relations to obtain an edge palette. -/
noncomputable def paletteOfRelations {V C : Type} {s : ℕ} (index : C ↪ Fin s) (R : C → V → V → Prop)
    (symmetric : ∀ c x y, R c x y ↔ R c y x) (loopless : ∀ c x, ¬ R c x x)
    (unique : ∀ x y c d, R c x y → R d x y → c = d) : Palette V s where
  color := pick index R
  symm := fun x y => pick_preserves index unique (fun c => symmetric c x y)
  loopless := by
    intro x
    have h : ¬ ∃ c, R c x x := fun ⟨c, edge⟩ => loopless c x edge
    simp [pick, h]

section Properties

variable {V C : Type} {s : ℕ} (index : C ↪ Fin s) {R : C → V → V → Prop}
  (symmetric : ∀ c x y, R c x y ↔ R c y x) (loopless : ∀ c x, ¬ R c x x)
  (unique : ∀ x y c d, R c x y → R d x y → c = d)

theorem paletteOfRelations_color (x y : V) (c : C) :
    (paletteOfRelations index R symmetric loopless unique).color x y = some (index c) ↔ R c x y :=
  pick_eq_some index unique c x y

theorem paletteOfRelations_adj (x y : V) :
    (baseGraph (paletteOfRelations index R symmetric loopless unique)).Adj x y ↔ ∃ c, R c x y := by
  classical
  constructor
  · rintro ⟨n, edge⟩
    by_contra h
    change pick index R x y = some n at edge
    simp [pick, h] at edge
  · rintro ⟨c, edge⟩
    exact ⟨index c, (paletteOfRelations_color index symmetric loopless unique x y c).mpr edge⟩

theorem paletteOfRelations_preserve (f : Equiv.Perm V) :
    (∀ x y, (paletteOfRelations index R symmetric loopless unique).color (f x) (f y) =
      (paletteOfRelations index R symmetric loopless unique).color x y) ↔
    ∀ c x y, R c (f x) (f y) ↔ R c x y := by
  constructor
  · intro preserve c x y
    rw [← paletteOfRelations_color index symmetric loopless unique (f x) (f y) c,
      ← paletteOfRelations_color index symmetric loopless unique x y c, preserve x y]
  · intro preserve x y
    exact pick_preserves index unique (fun c => preserve c x y)

end Properties

end RSGPaper.EIGColorLift

end

-- Solutions.Work_EIGTransporterColors
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition SimpleGraph RSGPaper.EIGOrderedClosure

abbrev Offdiag (X : Type) := {r : Side X × Side X // r.1 ≠ r.2}

def orbitalSetoid {X : Type} (A : Subgroup (Equiv.Perm X)) : Setoid (Offdiag X) where
  r a b := pairOrbit (EIGWreath.group A) a.val b.val
  iseqv :=
    ⟨fun a => pairOrbit_refl _ a.val, fun h => pairOrbit_symm h, fun h g => pairOrbit_trans h g⟩

abbrev Orbit {X : Type} (A : Subgroup (Equiv.Perm X)) := Quotient (orbitalSetoid A)

inductive Color {X : Type} (A : Subgroup (Equiv.Perm X)) where
  | base
  | reference
  | designated
  | orbit (r : Orbit A)

private theorem orbital_invariant {X : Type} {A : Subgroup (Equiv.Perm X)} {a b : Side X × Side X}
    (same : pairOrbit (EIGWreath.group A) a b) (x y : Vertex X) :
    orbital A a x y ↔ orbital A b x y := by
  have samePairs (p : Side X × Side X) : pairOrbit (EIGWreath.group A) a p ↔
      pairOrbit (EIGWreath.group A) b p :=
    ⟨fun h => pairOrbit_trans (pairOrbit_symm same) h, fun h => pairOrbit_trans same h⟩
  simp only [orbital, orderedPattern, samePairs]

def orbitalColor {X : Type} (A : Subgroup (Equiv.Perm X)) (r : Orbit A) (x y : Vertex X) : Prop :=
  Quotient.liftOn r (fun a => orbital A a.val x y) (fun _ _ same => propext (orbital_invariant same x y))

def hasColor {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (c : Color A) (x y : Vertex X) : Prop :=
  match c with
  | .base => baseGeometry x y
  | .reference => referenceGeometry x y
  | .designated => designated A u v x y
  | .orbit r => orbitalColor A r x y

theorem matches_symm {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (c : Color A) (x y : Vertex X) :
    hasColor u v c x y ↔ hasColor u v c y x := by
  have baseFlip (p q : Vertex X) (h : baseGeometry p q) : baseGeometry q p := ⟨h.1.symm, h.2.symm⟩
  have refFlip (p q : Vertex X) (h : referenceGeometry p q) : referenceGeometry q p := ⟨h.1.symm, h.2.symm⟩
  have desigFlip (p q : Vertex X) (h : designated A u v p q) : designated A u v q p :=
    ⟨movesOne_symm (fun _ _ h => designatedPair_symm h) h.1, movesOne_symm (fun _ _ h => h.symm) h.2⟩
  cases c with
  | base => exact ⟨baseFlip x y, baseFlip y x⟩
  | reference => exact ⟨refFlip x y, refFlip y x⟩
  | designated => exact ⟨desigFlip x y, desigFlip y x⟩
  | orbit r =>
    refine Quotient.inductionOn r fun a => ?_
    exact or_comm

theorem exists_matches_iff_adj {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (x y : Vertex X) :
    (∃ c : Color A, hasColor u v c x y) ↔ (graph A u v).Adj x y := by
  constructor
  · rintro ⟨c, edge⟩
    cases c with
    | base => exact Or.inl edge
    | reference => exact Or.inr (Or.inl edge)
    | designated => exact Or.inr (Or.inr (Or.inr edge))
    | orbit r =>
      revert edge
      refine Quotient.inductionOn r fun a edge => ?_
      exact Or.inr (Or.inr (Or.inl ⟨a.val, a.property, edge⟩))
  · rintro (base | ref | ⟨r, different, orbit⟩ | desig)
    · exact ⟨.base, base⟩
    · exact ⟨.reference, ref⟩
    · exact ⟨.orbit (Quotient.mk _ ⟨r, different⟩), orbit⟩
    · exact ⟨.designated, desig⟩

theorem matches_loopless {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (c : Color A) (x : Vertex X) :
    ¬ hasColor u v c x x :=
  fun h => (graph A u v).irrefl ((exists_matches_iff_adj A u v x x).mp ⟨c, h⟩)

private theorem orbital_id_equal {X : Type} {A : Subgroup (Equiv.Perm X)} {r s : Orbit A}
    (x y : Vertex X) (h : orbitalColor A r x y) (k : orbitalColor A s x y) : r = s := by
  revert h k
  refine Quotient.inductionOn₂ r s fun a b h k => ?_
  change orbital A a.val x y at h
  change orbital A b.val x y at k
  apply Quotient.sound
  rcases h with first | first <;> rcases k with second | second
  · exact pairOrbit_trans first.1 (pairOrbit_symm second.1)
  · exact (EIGReference.orientation_asymmetric first.2.2.1 second.2.2.1).elim
  · exact (EIGReference.orientation_asymmetric first.2.2.1 second.2.2.1).elim
  · exact pairOrbit_trans first.1 (pairOrbit_symm second.1)

private def shape {X : Type} {A : Subgroup (Equiv.Perm X)} (c : Color A) (x y : Vertex X) : Prop :=
  match c with
  | .base => x.1 ≠ y.1 ∧ x.2 = y.2
  | .reference => x.1 = y.1 ∧ x.2 ≠ y.2
  | .designated => x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2)
  | .orbit _ => x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2

private theorem matches_shape {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} (distinct : u ≠ v)
    (c : Color A) (x y : Vertex X) (h : hasColor u v c x y) : shape c x y := by
  cases c with
  | base => exact ⟨(EIGCartesian.double □ EIGCartesian.double).ne_of_adj h.1, h.2⟩
  | reference => exact ⟨h.2, (EIGReference.graph □ EIGReference.graph).ne_of_adj h.1⟩
  | designated =>
    have base := movesOne_ne (fun _ _ edge => designatedPair_ne distinct edge) h.1
    have ref := movesOne_ne (fun _ _ edge => EIGReference.graph.ne_of_adj edge) h.2
    exact ⟨base, ref, h.1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
  | orbit r =>
    revert h
    refine Quotient.inductionOn r fun a h => ?_
    change orbital A a.val x y at h
    have coordinates : x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2 ∧ x.2.1 ≠ y.2.1 := by
      rcases h with forward | backward
      · exact ⟨pairOrbit_distinct forward.1 a.property, Ne.symm (pairOrbit_distinct forward.2.1 a.property),
          orientation_ne forward.2.2.1⟩
      · exact ⟨Ne.symm (pairOrbit_distinct backward.1 a.property), pairOrbit_distinct backward.2.1 a.property,
          Ne.symm (orientation_ne backward.2.2.1)⟩
    exact ⟨fun e => coordinates.1 (congrArg Prod.fst e), fun e => coordinates.2.2 (congrArg Prod.fst e),
      coordinates.1, coordinates.2.1⟩

theorem matches_unique {X : Type} {A : Subgroup (Equiv.Perm X)} {u v : X} (distinct : u ≠ v)
    (x y : Vertex X) (c d : Color A) (first : hasColor u v c x y) (second : hasColor u v d x y) : c = d := by
  have left := matches_shape distinct c x y first
  have right := matches_shape distinct d x y second
  cases c <;> cases d
  all_goals try rfl
  all_goals simp only [shape] at left right
  all_goals try (exfalso; tauto)
  exact congrArg Color.orbit (orbital_id_equal x y first second)

theorem respects_iff_matches {X : Type} {A : Subgroup (Equiv.Perm X)} (u v : X) (f : Equiv.Perm (Vertex X)) :
    Respects A u v f ↔ ∀ c : Color A, ∀ x y, hasColor u v c (f x) (f y) ↔ hasColor u v c x y := by
  constructor
  · intro respects c x y
    cases c with
    | base => exact respects.base x y
    | reference => exact respects.reference x y
    | designated => exact respects.designated x y
    | orbit r =>
      refine Quotient.inductionOn r (fun a => ?_)
      exact respects.orbits a.val a.property x y
  · intro matchesAll
    exact ⟨matchesAll .base, matchesAll .reference,
      fun r distinct => matchesAll (.orbit (Quotient.mk _ ⟨r, distinct⟩)), matchesAll .designated⟩

end RSGPaper.EIGTransporterGraph

end

-- Solutions.Work_EIGColorLiftProjection
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

open RSGRecognition

/-- A clique on all cyclic labels must stay within one fiber. Across fibers its vertices
inject into the original vertex set times the widest band. -/
theorem clique_roots_equal {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (vertices : ZMod q → Vertex V q)
    (injective : Function.Injective vertices)
    (clique : ∀ i j, i ≠ j → (graph palette q).Adj (vertices i) (vertices j)) :
    ∀ i j, (vertices i).1 = (vertices j).1 := by
  classical
  intro i j
  by_contra different
  let outside (v : V) := if (vertices i).1 = v then j else i
  have differentRoot (v : V) : (vertices (outside v)).1 ≠ v := by
    by_cases same : (vertices i).1 = v
    · rw [show outside v = j by simp [outside, same], ← same]
      exact Ne.symm different
    · simpa [outside, same] using same
  have band (k : ZMod q) :
      Band q s ((vertices k).2 - (vertices (outside (vertices k).1)).2) := by
    have other := differentRoot (vertices k).1
    have unequal : outside (vertices k).1 ≠ k := fun equal => other (congrArg (fun t => (vertices t).1) equal)
    rcases clique _ _ unequal with same | ⟨color, _, band⟩
    · exact (other same.1).elim
    · exact band_mono (by have := color.isLt; omega) band
  let index (k : ZMod q) := Classical.choose (band k)
  have indexEq (k : ZMod q) :
      ((index k).val : ZMod q) - (s : ZMod q) =
        (vertices k).2 - (vertices (outside (vertices k).1)).2 := Classical.choose_spec (band k)
  let encode (k : ZMod q) : V × Fin (2 * s + 1) := ((vertices k).1, index k)
  have codes : Function.Injective encode := by
    intro a b same
    change ((vertices a).1, index a) = ((vertices b).1, index b) at same
    have root : (vertices a).1 = (vertices b).1 := congrArg (fun p : V × Fin (2 * s + 1) => p.1) same
    have entry : index a = index b := congrArg (fun p : V × Fin (2 * s + 1) => p.2) same
    have first := indexEq a
    have second := indexEq b
    rw [← root, ← entry] at second
    have labels : (vertices a).2 = (vertices b).2 := sub_left_inj.mp (first.symm.trans second)
    exact injective (Prod.ext root labels)
  have bound := Nat.card_le_card_of_injective encode codes
  have order : Nat.card (ZMod q) = q := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [order, Nat.card_prod, Nat.card_fin] at bound
  exact (not_le_of_gt large) bound

theorem maps_fiber {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (f : GraphAut (graph palette q))
    (v : V) (i j : ZMod q) : (f.val (v, i)).1 = (f.val (v, j)).1 := by
  let vertices : ZMod q → Vertex V q := fun a => f.val (v, a)
  have injective : Function.Injective vertices := fun _ _ h =>
    congrArg Prod.snd (f.val.injective h)
  have clique (a b : ZMod q) (different : a ≠ b) : (graph palette q).Adj (vertices a) (vertices b) :=
    (f.property _ _).mpr (Or.inl ⟨rfl, different⟩)
  exact clique_roots_equal large vertices injective clique i j

section Projection

variable {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
variable (large : Nat.card V * (2 * s + 1) < q)

private def projected (f : GraphAut (graph palette q)) (v : V) : V := (f.val (v, 0)).1

include large

private theorem projected_apply (f : GraphAut (graph palette q)) (x : Vertex V q) :
    (f.val x).1 = projected f x.1 :=
  maps_fiber large f x.1 x.2 0

private theorem projected_left_inv (f : GraphAut (graph palette q)) :
    Function.LeftInverse (projected (f⁻¹)) (projected f) := by
  intro v
  have mapped := projected_apply large (f⁻¹) (f.val (v, 0))
  change (f.val.symm (f.val (v, 0))).1 = projected (f⁻¹) (projected f v) at mapped
  rw [Equiv.symm_apply_apply] at mapped
  exact mapped.symm

private theorem projected_right_inv (f : GraphAut (graph palette q)) :
    Function.RightInverse (projected (f⁻¹)) (projected f) := by
  intro v
  have mapped := projected_left_inv large (f⁻¹) v
  rwa [inv_inv] at mapped

/-- Every automorphism of the lifted graph permutes its fibers. -/
def project : GraphAut (graph palette q) →* Equiv.Perm V where
  toFun f := ⟨projected f, projected (f⁻¹), projected_left_inv large f, projected_right_inv large f⟩
  map_one' := Equiv.ext fun _ => rfl
  map_mul' f g := by
    apply Equiv.ext
    intro v
    change (f.val (g.val (v, 0))).1 = projected f (projected g v)
    exact projected_apply large f (g.val (v, 0))

theorem project_apply (f : GraphAut (graph palette q)) (x : Vertex V q) :
    project large f x.1 = (f.val x).1 :=
  (projected_apply large f x).symm

private def labelAction (f : GraphAut (graph palette q)) (v : V) : Equiv.Perm (ZMod q) where
  toFun i := (f.val (v, i)).2
  invFun i := (f.val.symm (project large f v, i)).2
  left_inv i := by
    have equal : (project large f v, (f.val (v, i)).2) = f.val (v, i) :=
      Prod.ext (project_apply large f (v, i)) rfl
    change (f.val.symm (project large f v, (f.val (v, i)).2)).2 = i
    rw [equal, Equiv.symm_apply_apply]
  right_inv i := by
    let prev := f.val.symm (project large f v, i)
    have mapped := project_apply large (f⁻¹) (project large f v, i)
    have loc : prev.1 = v := mapped.symm.trans (projected_left_inv large f v)
    have equal : (v, prev.2) = prev := Prod.ext loc.symm rfl
    change (f.val (v, prev.2)).2 = i
    rw [equal]
    exact congrArg Prod.snd (f.val.apply_symm_apply (project large f v, i))

theorem fiber_action (f : GraphAut (graph palette q)) (v : V) :
    ∃ g : Equiv.Perm (ZMod q), ∀ i, f.val (v, i) = (project large f v, g i) :=
  ⟨labelAction large f v, fun i => Prod.ext (project_apply large f (v, i)).symm rfl⟩

end Projection

end RSGPaper.EIGColorLift

end

-- Solutions.Work_EIGColorLiftWitness
section

set_option autoImplicit false

namespace RSGPaper.EIGColorLift

open RSGRecognition

def bandSize {s : ℕ} (o : Option (Fin s)) : ℕ :=
  match o with
  | none => 0
  | some c => 2 * (c.val + 1) + 1

theorem bandSize_injective {s : ℕ} : Function.Injective (bandSize (s := s)) := by
  intro a b equal
  rcases a with (_ | a) <;> rcases b with (_ | b)
  · rfl
  · simp [bandSize] at equal
  · simp [bandSize] at equal
  · apply congrArg Option.some
    apply Fin.ext
    simp only [bandSize] at equal
    omega

private abbrev NeighborLabels {V : Type} {s q : ℕ} (palette : Palette V s) (u v : V) (i : ZMod q) :=
  {j : ZMod q // (graph palette q).Adj (u, i) (v, j)}

private theorem neighborLabels_card {V : Type} {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : 2 * s + 1 ≤ q) {u v : V} (different : u ≠ v) (i : ZMod q) :
    Nat.card (NeighborLabels palette u v i) = bandSize (palette.color u v) := by
  cases colorCase : palette.color u v with
  | none =>
    have empty : IsEmpty (NeighborLabels palette u v i) := by
      refine ⟨fun j => ?_⟩
      rcases j.property with h | ⟨c, edge, _⟩
      · exact different h.1
      · change palette.color u v = some c at edge
        rw [colorCase] at edge
        cases edge
    exact Nat.card_eq_zero.mpr (Or.inl empty)
  | some c =>
    let r := c.val + 1
    have radius : 2 * r + 1 ≤ q := by
      have h := c.isLt
      dsimp [r]
      omega
    let label (j : Fin (2 * r + 1)) : NeighborLabels palette u v i :=
      ⟨i + (j.val : ZMod q) - (r : ZMod q),
        Or.inr ⟨c, colorCase, j, by ring⟩⟩
    have injective : Function.Injective label := by
      intro a b equal
      have h : i + (a.val : ZMod q) - (r : ZMod q) = i + (b.val : ZMod q) - (r : ZMod q) :=
        congrArg Subtype.val equal
      have casts : (a.val : ZMod q) = (b.val : ZMod q) := add_left_cancel (sub_left_inj.mp h)
      have values := congrArg ZMod.val casts
      rw [ZMod.val_natCast_of_lt (a.isLt.trans_le radius), ZMod.val_natCast_of_lt (b.isLt.trans_le radius)] at values
      exact Fin.ext values
    have surjective : Function.Surjective label := by
      intro j
      rcases j.property with same | ⟨color, edge, band⟩
      · exact (different same.1).elim
      · change palette.color u v = some color at edge
        have equal : color = c := Option.some.inj (edge.symm.trans colorCase)
        subst color
        obtain ⟨k, h⟩ := band
        refine ⟨k, Subtype.ext ?_⟩
        change i + (k.val : ZMod q) - (r : ZMod q) = j.val
        change (k.val : ZMod q) - (r : ZMod q) = j.val - i at h
        linear_combination h
    have count := Nat.card_congr (Equiv.ofBijective label ⟨injective, surjective⟩).symm
    rw [Nat.card_fin] at count
    exact count

/-- The number of neighbors in another fiber recovers the original edge color. -/
theorem project_keepsColor {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (f : GraphAut (graph palette q)) (u v : V) :
    palette.color (project large f u) (project large f v) = palette.color u v := by
  by_cases same : u = v
  · subst v
    simp only [palette.loopless]
  haveI : Nonempty V := ⟨u⟩
  have positive : 1 ≤ Nat.card V := Nat.card_pos
  have bound : 2 * s + 1 ≤ q := by
    have le := Nat.mul_le_mul_right (2 * s + 1) positive
    omega
  obtain ⟨g, atU⟩ := fiber_action large f u
  obtain ⟨h, atV⟩ := fiber_action large f v
  let moved := project large f
  have preserved (i : ZMod q) : (graph palette q).Adj (u, 0) (v, i) ↔
      (graph palette q).Adj (moved u, g 0) (moved v, h i) := by
    have edge := (f.property (u, 0) (v, i)).symm
    rw [atU, atV] at edge
    exact edge
  have sizes := Nat.card_congr (Equiv.subtypeEquiv h
    (p := fun i => (graph palette q).Adj (u, 0) (v, i))
    (q := fun i => (graph palette q).Adj (moved u, g 0) (moved v, i)) preserved)
  have colorSize := neighborLabels_card (palette := palette) bound same (0 : ZMod q)
  have imageSize := neighborLabels_card (palette := palette) bound (moved.injective.ne same) (g 0)
  change Nat.card (NeighborLabels palette u v 0) =
    Nat.card (NeighborLabels palette (moved u) (moved v) (g 0)) at sizes
  exact bandSize_injective (imageSize.symm.trans (sizes.symm.trans colorSize))

private def pairing (V W : Type) : Equiv.Perm V × Equiv.Perm W →* Equiv.Perm (V × W) where
  toFun p := p.1.prodCongr p.2
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

private theorem lift_power_of {V : Type} {s q : ℕ} {palette : Palette V s}
    (base : Equiv.Perm V) (label : Equiv.Perm (ZMod q))
    (colors : ∀ u v, palette.color (base u) (base v) = palette.color u v)
    (band : ∀ c i j, Band q c (label j - label i) ↔ Band q c (j - i))
    (m : ℕ) (basePower : base ^ m = 1) (labelPower : label ^ m = 1) :
    (lift base label colors band) ^ m = 1 := by
  apply Subtype.ext
  change pairing V (ZMod q) (base, label) ^ m = 1
  rw [← map_pow, show (base, label) ^ m = 1 from Prod.ext basePower labelPower, map_one]

def ColorExchanges {V : Type} {s : ℕ} (palette : Palette V s) (m : ℕ) : Prop :=
  ∀ u v, (baseGraph palette).Adj u v →
    ∃ f : Equiv.Perm V, (∀ x y, palette.color (f x) (f y) = palette.color x y) ∧
      f ^ m = 1 ∧ f u = v ∧ f v = u

def Exchanges {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ u v, G.Adj u v → ∃ f : GraphAut G, f ^ m = 1 ∧ f.val u = v ∧ f.val v = u

theorem lift_exchanges {V : Type} {s q : ℕ} {palette : Palette V s} (m : ℕ)
    (source : ColorExchanges palette (2 * m)) : Exchanges (graph palette q) (2 * m) := by
  intro u v edge
  let k := u.2 + v.2
  have sends : reflect k u.2 = v.2 := by change u.2 + v.2 - u.2 = v.2; ring
  have returns : reflect k v.2 = u.2 := by change u.2 + v.2 - v.2 = u.2; ring
  have order : reflect k ^ (2 * m) = 1 := by rw [pow_mul, pow_two, reflect_square, one_pow]
  have withBase (f : Equiv.Perm V) (colors : ∀ x y, palette.color (f x) (f y) = palette.color x y)
      (power : f ^ (2 * m) = 1) (forward : f u.1 = v.1) (backward : f v.1 = u.1) :
      ∃ a : GraphAut (graph palette q), a ^ (2 * m) = 1 ∧ a.val u = v ∧ a.val v = u :=
    ⟨lift f (reflect k) colors (reflect_preserves_band k),
      lift_power_of f (reflect k) colors (reflect_preserves_band k) _ power order,
      Prod.ext forward sends, Prod.ext backward returns⟩
  rcases edge with ⟨same, _⟩ | ⟨c, color, _⟩
  · exact withBase 1 (fun _ _ => rfl) (one_pow _) same same.symm
  · obtain ⟨f, colors, power, forward, backward⟩ := source u.1 v.1 ⟨c, color⟩
    exact withBase f colors power forward backward

theorem project_exchanges {V : Type} [Finite V] {s q : ℕ} [NeZero q] {palette : Palette V s}
    (large : Nat.card V * (2 * s + 1) < q) (m : ℕ)
    (source : Exchanges (graph palette q) m) : ColorExchanges palette m := by
  intro u v edge
  obtain ⟨c, color⟩ := edge
  have lifted : (graph palette q).Adj (u, 0) (v, 0) :=
    Or.inr ⟨c, color, by simpa only [sub_self] using band_zero q (c.val + 1)⟩
  obtain ⟨f, power, forward, backward⟩ := source _ _ lifted
  refine ⟨project large f, project_keepsColor large f, ?_, ?_, ?_⟩
  · rw [← map_pow, power, map_one]
  · change project large f ((u, 0) : Vertex V q).1 = ((v, 0) : Vertex V q).1
    rw [project_apply, forward]
  · change project large f ((v, 0) : Vertex V q).1 = ((u, 0) : Vertex V q).1
    rw [project_apply, backward]

end RSGPaper.EIGColorLift

end

-- Solutions.Work_EIGBipartite
section

set_option autoImplicit false

namespace RSGPaper.EIGBipartite

open RSGRecognition

theorem bipartite {V : Type} (G : SimpleGraph V) (q : ℕ) : (graph G q).IsBipartite := by
  let side : Bool ≃ Fin 2 := finTwoEquiv.symm
  refine ⟨SimpleGraph.Coloring.mk (fun x => side x.2.2) ?_⟩
  intro x y edge
  exact side.injective.ne edge.1

private theorem bool_same_of_ne {a b c : Bool} (first : a ≠ c) (second : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem same_root_opposite_side {V : Type} {G : SimpleGraph V} {q : ℕ}
    {x y : Vertex V q} (root : x.1 = y.1) (side : x.2.2 ≠ y.2.2) : (graph G q).Adj x y :=
  ⟨side, Or.inl root⟩

private theorem reach_same_root {V : Type} {G : SimpleGraph V} {q : ℕ}
    {x y : Vertex V q} (root : x.1 = y.1) : (graph G q).Reachable x y := by
  by_cases side : x.2.2 = y.2.2
  · let z : Vertex V q := (x.1, x.2.1, !x.2.2)
    have different : x.2.2 ≠ z.2.2 := by
      change x.2.2 ≠ !x.2.2
      cases x.2.2 <;> decide
    have first : (graph G q).Adj x z := same_root_opposite_side rfl different
    have other : y.2.2 ≠ z.2.2 := fun equal => different (side.trans equal)
    have second : (graph G q).Adj z y := same_root_opposite_side root other.symm
    exact first.reachable.trans second.reachable
  · exact (same_root_opposite_side (G := G) root side).reachable

theorem connected {V : Type} {G : SimpleGraph V} {q : ℕ}
    (base : G.Connected) (positive : 0 < q) : (graph G q).Connected := by
  let k : Fin q := ⟨0, positive⟩
  let lift (x : V) : Vertex V q := (x, k, false)
  have projectEdge {x y : V} (edge : G.Adj x y) :
      (graph G q).Reachable (lift x) (lift y) := by
    let y' : Vertex V q := (y, k, true)
    have first : (graph G q).Adj (lift x) y' := ⟨Bool.false_ne_true, Or.inr ⟨rfl, edge⟩⟩
    exact first.reachable.trans (reach_same_root rfl)
  have lifted (x y : V) : (graph G q).Reachable (lift x) (lift y) := by
    have path := base x y
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (projectEdge edge)
  obtain ⟨root⟩ := base.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨lift root, ?_⟩
  intro x
  exact (lifted root x.1).trans (reach_same_root rfl)

private def Common {V : Type} {q : ℕ} (G : SimpleGraph V) (x y : Vertex V q) :=
  {z : Vertex V q // (graph G q).Adj x z ∧ (graph G q).Adj y z}

private theorem common_card_map {V : Type} {q : ℕ} {G : SimpleGraph V}
    (f : GraphAut (graph G q)) (x y : Vertex V q) :
    Nat.card (Common G (f.val x) (f.val y)) = Nat.card (Common G x y) := by
  apply Eq.symm
  exact Nat.card_congr (Equiv.subtypeEquiv f.val (fun z =>
    ((f.property x z).and (f.property y z)).symm))

private theorem common_as_large_as_fiber {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (x y : Vertex V q) :
    q ≤ Nat.card (Common G x y) ↔ x.1 = y.1 ∧ x.2.2 = y.2.2 := by
  letI : Finite (Vertex V q) := inferInstanceAs (Finite (V × Fin q × Bool))
  letI : Finite (Common G x y) := Finite.of_injective Subtype.val Subtype.val_injective
  constructor
  · intro many
    have existsCommon : Nonempty (Common G x y) := by
      exact (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Common G x y))).1
    obtain ⟨a⟩ := existsCommon
    have side := bool_same_of_ne a.property.1.1 a.property.2.1
    refine ⟨?_, side⟩
    by_contra unequal
    let toBase (z : Common G x y) := z.val.1
    have injection : Function.Injective toBase := by
      intro z w sameBase
      apply Subtype.ext
      have sameSide := bool_same_of_ne z.property.1.1.symm w.property.1.1.symm
      have sameLabel : z.val.2.1 = w.val.2.1 := by
        by_cases same : x.1 = z.val.1
        · have h : y.1 ≠ z.val.1 := fun equal => unequal (same.trans equal.symm)
          have h' : y.1 ≠ w.val.1 := fun equal => h (equal.trans sameBase.symm)
          exact ((z.property.2.2.resolve_left h).1).symm.trans (w.property.2.2.resolve_left h').1
        · have h' : x.1 ≠ w.val.1 := fun equal => same (equal.trans sameBase.symm)
          exact ((z.property.1.2.resolve_left same).1).symm.trans (w.property.1.2.resolve_left h').1
      exact Prod.ext sameBase (Prod.ext sameLabel sameSide)
    have bound := Nat.card_le_card_of_injective toBase injection
    omega
  · rintro ⟨sameBase, sameSide⟩
    let common (i : Fin q) : Common G x y := by
      let z : Vertex V q := (x.1, i, !x.2.2)
      have opposite : x.2.2 ≠ z.2.2 := by
        change x.2.2 ≠ !x.2.2
        cases x.2.2 <;> decide
      exact ⟨z, same_root_opposite_side rfl opposite,
        same_root_opposite_side sameBase.symm (fun equal => opposite (sameSide.trans equal))⟩
    have injection : Function.Injective common := fun i j equal =>
      congrArg (fun w : Common G x y => w.val.2.1) equal
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective common injection

private theorem maps_same_half {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (f : GraphAut (graph G q)) (x y : Vertex V q)
    (sameBase : x.1 = y.1) (sameSide : x.2.2 = y.2.2) :
    (f.val x).1 = (f.val y).1 ∧ (f.val x).2.2 = (f.val y).2.2 := by
  apply (common_as_large_as_fiber large _ _).mp
  rw [common_card_map f]
  exact (common_as_large_as_fiber large x y).mpr ⟨sameBase, sameSide⟩

private theorem two_neighbors_force_root {V : Type} {G : SimpleGraph V} {q : ℕ} {x y z : Vertex V q}
    (sameBase : y.1 = z.1) (sameSide : y.2.2 = z.2.2) (different : y ≠ z)
    (a : (graph G q).Adj x y) (b : (graph G q).Adj x z) : x.1 = y.1 := by
  by_contra differentBase
  have differentOther : x.1 ≠ z.1 := fun h => differentBase (h.trans sameBase.symm)
  have label := (a.2.resolve_left differentBase).1.symm.trans (b.2.resolve_left differentOther).1
  exact different (Prod.ext sameBase (Prod.ext label sameSide))

private theorem exists_other_label {q : ℕ} (wide : 1 < q) (i : Fin q) : ∃ j : Fin q, i ≠ j := by
  let zero : Fin q := ⟨0, by omega⟩
  let one : Fin q := ⟨1, wide⟩
  by_cases equal : i = zero
  · exact ⟨one, fun same => Nat.zero_ne_one (congrArg Fin.val (equal.symm.trans same))⟩
  · exact ⟨zero, equal⟩

theorem maps_same_fiber {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (wide : 1 < q) (f : GraphAut (graph G q)) (x y : Vertex V q)
    (same : x.1 = y.1) : (f.val x).1 = (f.val y).1 := by
  by_cases sameSide : x.2.2 = y.2.2
  · exact (maps_same_half large f x y same sameSide).1
  · obtain ⟨k, distinct⟩ := exists_other_label wide y.2.1
    let z : Vertex V q := (y.1, k, y.2.2)
    have fDistinct : f.val y ≠ f.val z := f.val.injective.ne (fun h =>
      distinct (congrArg (fun a : Vertex V q => a.2.1) h))
    have fSame := maps_same_half large f y z rfl rfl
    exact two_neighbors_force_root fSame.1 fSame.2 fDistinct
      ((f.property x y).mpr (same_root_opposite_side same sameSide))
      ((f.property x z).mpr (same_root_opposite_side same sameSide))

section Projection

variable {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
variable (large : Nat.card V < q) (wide : 1 < q)

private def baseVertex (x : V) : Vertex V q := (x, ⟨0, by omega⟩, false)

private def projected (f : GraphAut (graph G q)) (x : V) : V :=
  (f.val (baseVertex wide x)).1

include large wide

private theorem projected_apply (f : GraphAut (graph G q)) (x : Vertex V q) :
    (f.val x).1 = projected wide f x.1 :=
  maps_same_fiber large wide f x (baseVertex wide x.1) rfl

private theorem projected_left_inv (f : GraphAut (graph G q)) :
    Function.LeftInverse (projected wide (f⁻¹)) (projected wide f) := by
  intro x
  have same := projected_apply large wide (f⁻¹) (f.val (baseVertex wide x))
  change (f.val.symm (f.val (baseVertex wide x))).1 = projected wide (f⁻¹) (projected wide f x) at same
  simpa only [Equiv.symm_apply_apply, baseVertex] using same.symm

private theorem projected_right_inv (f : GraphAut (graph G q)) :
    Function.RightInverse (projected wide (f⁻¹)) (projected wide f) := by
  intro x
  have h := projected_left_inv large wide (f⁻¹) x
  rwa [inv_inv] at h

private theorem projected_preserves (f : GraphAut (graph G q)) (x y : V) :
    G.Adj x y → G.Adj (projected wide f x) (projected wide f y) := by
  intro edge
  let x' := baseVertex wide x
  let y' : Vertex V q := (y, x'.2.1, true)
  have lifted : (graph G q).Adj x' y' := ⟨Bool.false_ne_true, Or.inr ⟨rfl, edge⟩⟩
  have mapped := (f.property x' y').mpr lifted
  have distinct : (f.val x').1 ≠ (f.val y').1 := by
    rw [projected_apply large wide f x', projected_apply large wide f y']
    exact (projected_left_inv large wide f).injective.ne (G.ne_of_adj edge)
  have across := (mapped.2.resolve_left distinct).2
  rw [projected_apply large wide f x', projected_apply large wide f y'] at across
  exact across

/-- An automorphism of the bipartite lift induces an automorphism of the base. -/
def project : GraphAut (graph G q) →* GraphAut G where
  toFun f :=
    ⟨⟨projected wide f, projected wide (f⁻¹), projected_left_inv large wide f, projected_right_inv large wide f⟩,
      fun x y => ⟨fun mapped => by
        have h := projected_preserves large wide (f⁻¹) _ _ mapped
        change G.Adj (projected wide (f⁻¹) (projected wide f x))
          (projected wide (f⁻¹) (projected wide f y)) at h
        rw [projected_left_inv large wide f x, projected_left_inv large wide f y] at h
        exact h, projected_preserves large wide f x y⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (f.val (g.val (baseVertex wide x))).1 = projected wide f (projected wide g x)
    exact projected_apply large wide f (g.val (baseVertex wide x))

@[simp] theorem project_apply (f : GraphAut (graph G q)) (x : Vertex V q) :
    (project large wide f).val x.1 = (f.val x).1 :=
  (projected_apply large wide f x).symm

end Projection

section Lift

variable {V : Type} {G : SimpleGraph V} {q : ℕ}

/-- Independent base, label and side automorphisms of the bipartite lift. -/
def lift : GraphAut G × Equiv.Perm (Fin q) × Equiv.Perm Bool →* GraphAut (graph G q) where
  toFun p := ⟨p.1.val.prodCongr (p.2.1.prodCongr p.2.2), by
    intro x y
    change (p.2.2 x.2.2 ≠ p.2.2 y.2.2 ∧
      (p.1.val x.1 = p.1.val y.1 ∨ (p.2.1 x.2.1 = p.2.1 y.2.1 ∧ G.Adj (p.1.val x.1) (p.1.val y.1)))) ↔
        x.2.2 ≠ y.2.2 ∧ (x.1 = y.1 ∨ (x.2.1 = y.2.1 ∧ G.Adj x.1 y.1))
    simp only [ne_eq, p.2.2.injective.eq_iff, p.1.val.injective.eq_iff, p.2.1.injective.eq_iff,
      p.1.property x.1 y.1]⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl

@[simp] theorem lift_apply (f : GraphAut G) (labels : Equiv.Perm (Fin q)) (sides : Equiv.Perm Bool)
    (x : Vertex V q) : (lift (f, labels, sides)).val x = (f.val x.1, labels x.2.1, sides x.2.2) := rfl

theorem vertexTransitive (transitive : IsVertexTransitive G) : IsVertexTransitive (graph G q) := by
  classical
  rintro ⟨x, i, b⟩ ⟨y, j, c⟩
  obtain ⟨f, sends⟩ := transitive x y
  refine ⟨lift (f, Equiv.swap i j, Equiv.swap b c), ?_⟩
  simp [sends]

theorem edge_exchange_iff {A : Type} (H : SimpleGraph A) :
    IsEIG H ↔ ∀ x y, H.Adj x y →
      ∃ f : GraphAut H, f * f = 1 ∧ f.val x = y ∧ f.val y = x := by
  constructor
  · intro eig x y edge
    obtain ⟨f, square, _, exchanges⟩ := eig ⟨s(x, y), edge⟩
    exact ⟨f, square, exchanges x y rfl⟩
  · intro exchanges a
    obtain ⟨x, y, rep⟩ : ∃ x y, a.val = s(x, y) :=
      a.val.inductionOn fun x y => ⟨x, y, rfl⟩
    have edge : H.Adj x y := by
      have h := a.property
      rwa [rep] at h
    obtain ⟨f, square, forward, backward⟩ := exchanges x y edge
    refine ⟨f, square, ?_, ?_⟩
    · intro identity
      have fixed := congrArg (fun g : GraphAut H => g.val x) identity
      exact (H.ne_of_adj edge) (fixed.symm.trans forward)
    · intro u v same
      rw [rep] at same
      rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨forward, backward⟩
      · exact ⟨backward, forward⟩

private theorem swap_cross (b c : Bool) (different : b ≠ c) :
    Equiv.swap false true b = c ∧ Equiv.swap false true c = b := by
  cases b <;> cases c <;> simp_all

private theorem lift_exchange_of_power (x y : Vertex V q) (f : GraphAut G)
    (labels : Equiv.Perm (Fin q)) (sides : Equiv.Perm Bool)
    (send : f.val x.1 = y.1) (sendBack : f.val y.1 = x.1)
    (label : labels x.2.1 = y.2.1) (labelBack : labels y.2.1 = x.2.1)
    (side : sides x.2.2 = y.2.2) (sideBack : sides y.2.2 = x.2.2)
    (m : ℕ) (fPower : f ^ m = 1) (labelPower : labels ^ m = 1) (sidePower : sides ^ m = 1) :
    ∃ g : GraphAut (graph G q), g.val x = y ∧ g.val y = x ∧ g ^ m = 1 := by
  refine ⟨lift (f, labels, sides), ?_, ?_, ?_⟩
  · exact Prod.ext send (Prod.ext label side)
  · exact Prod.ext sendBack (Prod.ext labelBack sideBack)
  · change lift (f, labels, sides) ^ m = 1
    rw [← map_pow, show (f, labels, sides) ^ m = 1 from Prod.ext fPower (Prod.ext labelPower sidePower), map_one]

private theorem swap_pow_even {A : Type} [DecidableEq A] (a b : A) (m : ℕ) :
    (Equiv.swap a b) ^ (2 * m) = 1 := by
  rw [pow_mul, pow_two]
  simp

theorem exchanges_of_power (m : ℕ)
    (base : ∀ x y, G.Adj x y → ∃ f : GraphAut G, f.val x = y ∧ f.val y = x ∧ f ^ (2 * m) = 1) :
    ∀ x y, (graph G q).Adj x y →
      ∃ g : GraphAut (graph G q), g.val x = y ∧ g.val y = x ∧ g ^ (2 * m) = 1 := by
  intro x y edge
  obtain ⟨side, sideBack⟩ := swap_cross _ _ edge.1
  have sides := swap_pow_even false true m
  rcases edge.2 with same | ⟨label, h⟩
  · exact lift_exchange_of_power x y 1 (Equiv.swap x.2.1 y.2.1) (Equiv.swap false true)
      same same.symm (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) side sideBack
      (2 * m) (one_pow _) (swap_pow_even _ _ _) sides
  · obtain ⟨f, send, sendBack, power⟩ := base _ _ h
    exact lift_exchange_of_power x y f 1 (Equiv.swap false true)
      send sendBack label label.symm side sideBack (2 * m) power (one_pow _) sides

theorem isEIG_of_isEIG (eig : IsEIG G) : IsEIG (graph G q) := by
  apply (edge_exchange_iff _).mpr
  have lifts := exchanges_of_power (G := G) (q := q) 1 (fun x y h => by
    obtain ⟨f, square, a, b⟩ := (edge_exchange_iff G).mp eig x y h
    exact ⟨f, a, b, by simpa only [Nat.mul_one, pow_two] using square⟩)
  intro x y edge
  obtain ⟨f, send, sendBack, power⟩ := lifts x y edge
  exact ⟨f, by simpa only [Nat.mul_one, pow_two] using power, send, sendBack⟩

end Lift

theorem isEIG_iff {V : Type} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (large : Nat.card V < q) (wide : 1 < q) : IsEIG (graph G q) ↔ IsEIG G := by
  refine ⟨?_, isEIG_of_isEIG⟩
  intro eig
  apply (edge_exchange_iff G).mpr
  intro x y edge
  let u : Vertex V q := baseVertex wide x
  let v : Vertex V q := (y, u.2.1, true)
  have across : (graph G q).Adj u v := ⟨Bool.false_ne_true, Or.inr ⟨rfl, edge⟩⟩
  obtain ⟨f, square, forward, backward⟩ := (edge_exchange_iff _).mp eig u v across
  let g := project large wide f
  refine ⟨g, ?_, ?_, ?_⟩
  · change project large wide f * project large wide f = 1
    rw [← map_mul, square, map_one]
  · change (project large wide f).val u.1 = v.1
    rw [project_apply, forward]
  · change (project large wide f).val v.1 = u.1
    rw [project_apply, backward]

private theorem distinguish_same_side {V : Type} {G : SimpleGraph V} {q : ℕ}
    (neighbor : ∀ x : V, ∃ y, G.Adj x y) (wide : 1 < q) (x y : Vertex V q)
    (side : x.2.2 = y.2.2) (distinct : x ≠ y) :
    ∃ z, (graph G q).Adj x z ∧ ¬ (graph G q).Adj y z := by
  have opposite : x.2.2 ≠ !x.2.2 := by cases x.2.2 <;> decide
  by_cases sameBase : x.1 = y.1
  · obtain ⟨v, edge⟩ := neighbor x.1
    let z : Vertex V q := (v, x.2.1, !x.2.2)
    have notSameLabel : y.2.1 ≠ x.2.1 := fun sameLabel =>
      distinct (Prod.ext sameBase (Prod.ext sameLabel.symm side))
    refine ⟨z, ⟨opposite, Or.inr ⟨rfl, edge⟩⟩, fun adjacent => ?_⟩
    rcases adjacent.2 with same | ⟨label, _⟩
    · exact G.ne_of_adj edge (sameBase.trans same)
    · exact notSameLabel label
  · obtain ⟨i, label⟩ := exists_other_label wide y.2.1
    let z : Vertex V q := (x.1, i, !x.2.2)
    refine ⟨z, same_root_opposite_side rfl opposite, fun adjacent => ?_⟩
    rcases adjacent.2 with same | ⟨sameLabel, _⟩
    · exact sameBase same.symm
    · exact label sameLabel

theorem noNontrivialModule {V : Type} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    {q : ℕ} (connectedBase : G.Connected) (wide : 1 < q) : NoNontrivialModule (graph G q) := by
  intro M module
  classical
  by_cases nonempty : M.Nonempty
  · obtain ⟨root, inModule⟩ := nonempty
    by_cases opposite : ∃ y ∈ M, y.2.2 ≠ root.2.2
    · obtain ⟨y, yMem, otherSide⟩ := opposite
      have stays {a b : Vertex V q} (edge : (graph G q).Adj a b) (inside : a ∈ M) : b ∈ M := by
        by_contra outside
        obtain seesAll | seesNone := module b outside
        · have first := seesAll root inModule
          have second := seesAll y yMem
          exact otherSide (bool_same_of_ne second.1.symm first.1.symm)
        · exact seesNone a inside ((graph G q).adj_symm edge)
      right
      apply Set.eq_univ_of_forall
      intro z
      have route := connected connectedBase (by omega : 0 < q) root z
      rw [SimpleGraph.reachable_eq_reflTransGen] at route
      induction route with
      | refl => exact inModule
      | tail _ next ih => exact stays next ih
    · left
      have sameSide (x : Vertex V q) (mem : x ∈ M) : x.2.2 = root.2.2 := by
        by_contra unequal
        exact opposite ⟨x, mem, unequal⟩
      apply (Set.ncard_le_one_iff_subsingleton).2
      intro x inX y inY
      by_contra distinct
      obtain ⟨z, xAdj, yAdj⟩ := distinguish_same_side connectedBase.preconnected.exists_adj_of_nontrivial
        wide x y ((sameSide x inX).trans (sameSide y inY).symm) distinct
      have outside : z ∉ M := fun mem => xAdj.1 ((sameSide x inX).trans (sameSide z mem).symm)
      obtain seesAll | seesNone := module z outside
      · exact yAdj ((graph G q).adj_symm (seesAll y inY))
      · exact seesNone x inX ((graph G q).adj_symm xAdj)
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp nonempty, Set.ncard_empty]
    decide

theorem lift_spec {V : Type} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    let H := graph G (Nat.card V + 1)
    H.Connected ∧ H.IsBipartite ∧ NoNontrivialModule H ∧
      (IsVertexTransitive G → IsVertexTransitive H) ∧ (IsEIG H ↔ IsEIG G) ∧
      ((∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) →
       (∀ u v, H.Adj u v → ∃ f : GraphAut H, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1)) := by
  have wide : 1 < Nat.card V + 1 := by have h : 0 < Nat.card V := Nat.card_pos; omega
  exact ⟨connected hG (by omega), bipartite G _, noNontrivialModule hG wide,
    vertexTransitive, isEIG_iff (Nat.lt_succ_self _) wide, exchanges_of_power 2⟩

end RSGPaper.EIGBipartite

end

-- Solutions.Work_EIGTransporterAssembly
section

set_option autoImplicit false

namespace RSGPaper.EIGTransporterGraph

open RSGRecognition RSGPaper.EIGOrderedClosure

noncomputable def palette {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) : EIGColorLift.Palette (Vertex X) s :=
  EIGColorLift.paletteOfRelations index (hasColor u v) (matches_symm u v) (matches_loopless u v)
    (matches_unique distinct)

theorem palette_baseGraph {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) :
    EIGColorLift.baseGraph (palette index distinct) = graph A u v := by
  ext x y
  exact (EIGColorLift.paletteOfRelations_adj index (matches_symm u v) (matches_loopless u v)
    (matches_unique distinct) x y).trans (exists_matches_iff_adj A u v x y)

theorem palette_colors_iff {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (f : Equiv.Perm (Vertex X)) :
    (∀ x y, (palette index distinct).color (f x) (f y) = (palette index distinct).color x y) ↔ Respects A u v f :=
  (EIGColorLift.paletteOfRelations_preserve index (matches_symm u v) (matches_loopless u v)
    (matches_unique distinct) f).trans (respects_iff_matches u v f).symm

theorem palette_exchanges_iff {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (m : ℕ) :
    EIGColorLift.ColorExchanges (palette index distinct) m ↔
      ∀ x y, (graph A u v).Adj x y → ColoredExchange A u v m x y := by
  unfold EIGColorLift.ColorExchanges
  rw [palette_baseGraph index distinct]
  constructor
  · intro all x y edge
    obtain ⟨f, colors, pow, forward, backward⟩ := all x y edge
    exact ⟨f, (palette_colors_iff index distinct f).mp colors, pow, forward, backward⟩
  · intro all x y edge
    obtain ⟨f, respects, pow, forward, backward⟩ := all x y edge
    exact ⟨f, (palette_colors_iff index distinct f).mpr respects, pow, forward, backward⟩

noncomputable def cliqueWidth (X : Type) (s : ℕ) : ℕ := 2 * (Nat.card (Vertex X) * (2 * s + 1)) + 1

private theorem cliqueWidth_large (X : Type) (s : ℕ) :
    Nat.card (Vertex X) * (2 * s + 1) < cliqueWidth X s := by
  unfold cliqueWidth
  omega

instance (X : Type) (s : ℕ) : NeZero (cliqueWidth X s) :=
  ⟨(Nat.zero_lt_of_lt (cliqueWidth_large X s)).ne'⟩

abbrev UncoloredVertex (X : Type) (s : ℕ) := EIGColorLift.Vertex (Vertex X) (cliqueWidth X s)

noncomputable def uncolored {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) : SimpleGraph (UncoloredVertex X s) :=
  EIGColorLift.graph (palette index distinct) (cliqueWidth X s)

theorem eig_iff_exchanges {X : Type} (G : SimpleGraph X) : IsEIG G ↔ EIGColorLift.Exchanges G 2 := by
  simpa only [EIGColorLift.Exchanges, pow_two] using EIGBipartite.edge_exchange_iff G

abbrev Pinned {X : Type} (A : Subgroup (Equiv.Perm X)) (u v : X) (m : ℕ) :=
  ∃ g ∈ closure A, g ^ m = 1 ∧ g u = v ∧ g v = u

theorem uncolored_spec {X : Type} [Finite X] [Nonempty X] {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (large : 3 ≤ Nat.card X)
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y) :
    (uncolored index distinct).Connected ∧ IsVertexTransitive (uncolored index distinct) ∧
      (IsEIG (uncolored index distinct) ↔ Pinned A u v 2) ∧
      (Pinned A u v 4 → EIGColorLift.Exchanges (uncolored index distinct) 4) := by
  have baseConnected : (EIGColorLift.baseGraph (palette index distinct)).Connected :=
    (palette_baseGraph index distinct).symm ▸ connected A u v
  refine ⟨EIGColorLift.connected baseConnected, ?_, ?_, ?_⟩
  · apply EIGColorLift.vertexTransitive
    intro x y
    obtain ⟨f, respects, sends⟩ := colored_transitive A u v transitive x y
    exact ⟨f, (palette_colors_iff index distinct f).mpr respects, sends⟩
  · rw [eig_iff_exchanges]
    have liftEquivalence : EIGColorLift.Exchanges (uncolored index distinct) 2 ↔
        EIGColorLift.ColorExchanges (palette index distinct) 2 :=
      ⟨EIGColorLift.project_exchanges (cliqueWidth_large X s) 2, EIGColorLift.lift_exchanges 1⟩
    refine liftEquivalence.trans ((palette_exchanges_iff index distinct 2).trans ?_)
    simpa only [Pinned, pow_two] using colored_eig_iff A u v large distinct transitive
  · intro pinned
    exact EIGColorLift.lift_exchanges 2 ((palette_exchanges_iff index distinct 4).mpr
      (every_colored_edge_exchange A u v transitive 2 pinned))

abbrev OutputVertex (X : Type) (s : ℕ) :=
  EIGBipartite.Vertex (UncoloredVertex X s) (Nat.card (UncoloredVertex X s) + 1)

noncomputable def outputGraph {X : Type} {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) : SimpleGraph (OutputVertex X s) :=
  EIGBipartite.graph (uncolored index distinct) (Nat.card (UncoloredVertex X s) + 1)

/-- The graph part of the EIG reduction, including all promises in Theorem 4.2. -/
theorem output_spec {X : Type} [Finite X] [Nonempty X] {A : Subgroup (Equiv.Perm X)} {s : ℕ}
    (index : Color A ↪ Fin s) {u v : X} (distinct : u ≠ v) (large : 3 ≤ Nat.card X)
    (transitive : ∀ x y : X, ∃ g ∈ A, g x = y) :
    (outputGraph index distinct).Connected ∧ IsVertexTransitive (outputGraph index distinct) ∧
      (outputGraph index distinct).IsBipartite ∧ NoNontrivialModule (outputGraph index distinct) ∧
      (IsEIG (outputGraph index distinct) ↔ Pinned A u v 2) ∧
      (Pinned A u v 4 → EIGColorLift.Exchanges (outputGraph index distinct) 4) := by
  letI : Nontrivial (UncoloredVertex X s) :=
    ⟨⟨(pinnedStart u, 0), (pinnedEnd u v, 0),
      fun h => distinct (congrArg (fun x : UncoloredVertex X s => x.1.1.1.1) h)⟩⟩
  obtain ⟨connected, trans, eig, power⟩ := uncolored_spec index distinct large transitive
  obtain ⟨conn, bipartite, modules, liftsTrans, liftsEig, liftsPower⟩ := EIGBipartite.lift_spec connected
  refine ⟨conn, liftsTrans trans, bipartite, modules, liftsEig.trans eig, ?_⟩
  intro pinned x y edge
  have source (x y : UncoloredVertex X s) (edge : (uncolored index distinct).Adj x y) :
      ∃ f : GraphAut (uncolored index distinct), f.val x = y ∧ f.val y = x ∧ f ^ 4 = 1 := by
    obtain ⟨f, pow, forward, backward⟩ := power pinned x y edge
    exact ⟨f, forward, backward, pow⟩
  obtain ⟨f, forward, backward, pow⟩ := liftsPower source x y edge
  exact ⟨f, pow, forward, backward⟩

end RSGPaper.EIGTransporterGraph

end

-- Solutions.Work_EIGSourceGraph
section

set_option autoImplicit false

namespace RSGPaper.EIGSourceGraph

open RSGRecognition
open EIGAmbientLabel EIGKernel EIGShiftAction EIGSourceLifts EIGSourcePin EIGSourceConstraints
open EIGSyndrome (Corner Position direction mark mark_ne_zero)

variable {k w z d : ℕ} {R : Rule w z} {T : TapLayout k d} {wires : List (Wire k w)}

instance : Finite (Label R d) :=
  Finite.of_injective (fun a : Label R d => (a.bits, a.tap, a.y, a.flags)) (by
    intro a b eq
    exact Label.ext (congrArg Prod.fst eq) (congrArg (fun x => x.2.1) eq)
      (congrArg (fun x => x.2.2.1) eq) (congrArg (fun x => x.2.2.2) eq))

theorem points_large (j : Fin k) : 3 ≤ Nat.card (Points R T wires) := by
  let f (i : Fin 3) : Points R T wires :=
    ((if i.val = 2 then direction j false else 0, if i.val = 1 then 1 else 0), 1)
  have dir_ne : direction j false ≠ 0 := by
    intro eq
    have here := congrFun eq j
    exact mark_ne_zero false (by simpa [direction] using here)
  have inj : Function.Injective f := by
    intro a b same
    have base := congrArg (fun x : Points R T wires => x.1.1) same
    have half := congrArg (fun x : Points R T wires => x.1.2) same
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm dir_ne]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem source_graph_spec (j : Fin k) (values : Corner k → Bit) (pin : Local R T wires) {s : ℕ}
    (colors : EIGTransporterGraph.Color (sourceAction T wires values) ↪ Fin s) :
    let G := EIGTransporterGraph.outputGraph colors (start_ne_finish pin)
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (IsEIG G ↔ PinnedWitness values pin 2) ∧ (PinnedWitness values pin 4 → EIGColorLift.Exchanges G 4) :=
  EIGTransporterGraph.output_spec colors (start_ne_finish pin) (points_large j) (sourceAction_transitive values)

end RSGPaper.EIGSourceGraph

end

-- Solutions.Work_EIGFormulaGraph
section

set_option autoImplicit false

namespace RSGPaper.EIGFormulaGraph

open RSGRecognition EIGFormulaData EIGGridReduction EIGGridLabeling EIGGridWiring EIGGridCircuit
open EIGShiftAction EIGSourceLifts EIGSourceGraph EIGSourcePin EIGTransporterGraph

variable {X : Type}

instance [Finite X] (A : Subgroup (Equiv.Perm X)) : Finite (Color A) := by
  let code : Color A → Fin 3 ⊕ Orbit A
    | .base => .inl 0
    | .reference => .inl 1
    | .designated => .inl 2
    | .orbit r => .inr r
  apply Finite.of_injective code
  intro c d eq
  cases c <;> cases d <;> simp_all [code]

abbrev Source (F : Formula) := Points (gridRule (variableBits F) (rowBits F))
  (tapLayout (variableBits F) (rowBits F)) (wires (variableBits F) (rowBits F))

abbrev group (F : Formula) : Subgroup (Equiv.Perm (Source F)) :=
  sourceAction (tapLayout (variableBits F) (rowBits F)) (wires (variableBits F) (rowBits F)) (values (data F))

theorem graph_spec (F : Formula) {s : ℕ} (colors : Color (group F) ↪ Fin s) :
    let G := outputGraph colors (start_ne_finish (pin (data F)))
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      (IsEIG G ↔ Satisfiable F) ∧ EIGColorLift.Exchanges G 4 := by
  obtain ⟨conn, trans, bip, prime, correctness, power⟩ :=
    source_graph_spec (firstSite (variableBits F) (rowBits F)) (values (data F)) (pin (data F)) colors
  exact ⟨conn, trans, bip, prime, correctness.trans ((pinned_grid_iff (data F)).trans (data_correct F)),
    power (pinned_fourth_grid (data F))⟩

/-- The graph-theoretic and satisfiability claims of the reduction, before word serialization. -/
theorem semantic_reduction (F : Formula) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
      NoNontrivialModule G ∧ (IsEIG G ↔ Satisfiable F) ∧
      (∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) := by
  classical
  letI : Fintype (Color (group F)) := Fintype.ofFinite _
  let colors := (Fintype.equivFin (Color (group F))).toEmbedding
  let G := outputGraph colors (start_ne_finish (pin (data F)))
  obtain ⟨conn, trans, bip, prime, correct, power⟩ := graph_spec F colors
  refine ⟨_, G, inferInstance, conn, trans, bip, prime, correct, ?_⟩
  intro u v h
  obtain ⟨f, ord, fw, bw⟩ := power u v h
  exact ⟨f, fw, bw, ord⟩

end RSGPaper.EIGFormulaGraph

end

open RSGRecognition RSGPaper

theorem solution (F : RSGRecognition.Formula) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
      NoNontrivialModule G ∧ (IsEIG G ↔ RSGRecognition.Satisfiable F) ∧
      (∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) :=
  RSGPaper.EIGFormulaGraph.semantic_reduction F
