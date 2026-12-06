-- Prove2me | solution 1 for PvsNP.native_additive_tag_phase_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:48.952655+00:00
-- url     : https://prove2.me/submissions/3c5c284a-b52c-4f60-851b-4c33146a5951

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

namespace PvsNP.AddressTapeReplay

open Turing.MultiTapeTM.Universal
abbrev TapeAction := Option (Option ℕ) × SignType

/-- The infinite blank-extended contents of the zipper, at a signed absolute address. -/
def cell (t : Tape) (p : ℤ) : Option ℕ :=
  if t.head ≤ p then t.right[(p - t.head).toNat]?.getD none
  else t.left[(t.head - p - 1).toNat]?.getD none

@[simp] theorem cell_right (t : Tape) (i : ℕ) :
    cell t (t.head + i) = t.right[i]?.getD none := by
  have h : t.head ≤ t.head + (i : ℤ) := by omega
  have h' : (t.head + (i : ℤ) - t.head).toNat = i := by omega
  rw [cell, if_pos h, h']

@[simp] theorem cell_left (t : Tape) (i : ℕ) :
    cell t (t.head - (i : ℤ) - 1) = t.left[i]?.getD none := by
  have h : ¬ t.head ≤ t.head - (i : ℤ) - 1 := by omega
  have h' : (t.head - (t.head - (i : ℤ) - 1) - 1).toNat = i := by omega
  rw [cell, if_neg h, h']

theorem read_eq_cell (t : Tape) : t.read = cell t t.head := by
  cases h : t.right <;> simp [cell, Tape.read, h]

private theorem lookup_tail (l : List (Option ℕ)) (i : ℕ) :
    l.tail[i]?.getD none = l[i+1]?.getD none := by
  cases l <;> simp

private theorem lookup_head (l : List (Option ℕ)) :
    l[0]?.getD none = l.headD none := by
  cases l <;> rfl

private theorem coordinates (h p : ℤ) :
    (∃ i : ℕ, p = h + (i : ℤ)) ∨ (∃ i : ℕ, p = h - (i : ℤ) - 1) := by
  by_cases side : h ≤ p
  · exact Or.inl ⟨(p-h).toNat, by omega⟩
  · exact Or.inr ⟨(h-p-1).toNat, by omega⟩

/-- Moving the head changes the zipper representation but preserves the entire
blank-extended tape, including at the newly exposed edges. -/
theorem cell_move (t : Tape) (m : SignType) (p : ℤ) :
    cell (t.move m) p = cell t p := by
  cases m with
  | zero => rfl
  | pos =>
    rcases coordinates (t.head+1) p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have p' : t.head + 1 + (i : ℤ) = t.head + ((i+1 : ℕ) : ℤ) := by omega
      calc
        cell (t.move .pos) (t.head + 1 + i) = t.right.tail[i]?.getD none :=
          cell_right (t.move .pos) i
        _ = t.right[i+1]?.getD none := lookup_tail _ _
        _ = cell t (t.head + 1 + i) := by rw [p',cell_right]
    · cases i with
      | zero =>
        have p' : t.head + 1 - (↑(0 : ℕ) : ℤ) - 1 = t.head := by omega
        calc
          cell (t.move .pos) (t.head + 1 - (↑(0 : ℕ) : ℤ) - 1) = t.read :=
            cell_left (t.move .pos) 0
          _ = cell t (t.head + 1 - (↑(0 : ℕ) : ℤ) - 1) := by rw [p',read_eq_cell]
      | succ i =>
        have p' : t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1 = t.head - i - 1 := by omega
        calc
          cell (t.move .pos) (t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1) =
              t.left[i]?.getD none := cell_left (t.move .pos) (i+1)
          _ = cell t (t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1) := by rw [p',cell_left]
  | neg =>
    rcases coordinates (t.head-1) p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · cases i with
      | zero =>
        have p' : t.head - 1 + (↑(0 : ℕ) : ℤ) = t.head - (↑(0 : ℕ) : ℤ) - 1 := by omega
        calc
          cell (t.move .neg) (t.head - 1 + (↑(0 : ℕ) : ℤ)) = t.left.headD none :=
            cell_right (t.move .neg) 0
          _ = cell t (t.head - 1 + (↑(0 : ℕ) : ℤ)) := by rw [p', cell_left,lookup_head]
      | succ i =>
        have p' : t.head - 1 + (↑(i+1 : ℕ) : ℤ) = t.head + i := by omega
        calc
          cell (t.move .neg) (t.head - 1 + (↑(i+1 : ℕ) : ℤ)) =
              t.right[i]?.getD none := cell_right (t.move .neg) (i+1)
          _ = cell t (t.head - 1 + (↑(i+1 : ℕ) : ℤ)) := by rw [p',cell_right]
    · have p' : t.head - 1 - (i : ℤ) - 1 = t.head - (↑(i+1 : ℕ) : ℤ) - 1 := by omega
      calc
        cell (t.move .neg) (t.head - 1 - (i : ℤ) - 1) = t.left.tail[i]?.getD none :=
          cell_left (t.move .neg) i
        _ = t.left[i+1]?.getD none := lookup_tail _ _
        _ = cell t (t.head - 1 - (i : ℤ) - 1) := by rw [p',cell_left]

theorem cell_write (t : Tape) (v : Option ℕ) (p : ℤ) :
    cell (t.write v) p = if p = t.head then v else cell t p := by
  rcases coordinates t.head p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases i with
    | zero =>
      have h : t.head + (↑(0 : ℕ) : ℤ) = t.head := by omega
      rw [if_pos h]
      exact cell_right (t.write v) 0
    | succ i =>
      have h : t.head + (↑(i+1 : ℕ) : ℤ) ≠ t.head := by omega
      rw [if_neg h, cell_right]
      calc
        cell (t.write v) (t.head + (↑(i+1 : ℕ) : ℤ)) = t.right.tail[i]?.getD none :=
          cell_right (t.write v) (i+1)
        _ = _ := lookup_tail _ _
  · have h : t.head - (i : ℤ) - 1 ≠ t.head := by omega
    rw [if_neg h, cell_left]
    exact cell_left (t.write v) i

theorem cell_apply (t : Tape) (a : TapeAction) (p : ℤ) :
    cell (t.apply a) p = if p = t.head then a.1.getD (cell t p) else cell t p := by
  obtain ⟨wr,m⟩ := a
  rw [Tape.apply, cell_move]
  cases wr with
  | none => simp
  | some v => exact cell_write t v p


end PvsNP.AddressTapeReplay


set_option autoImplicit false

namespace PvsNP.AdditivePhasePatches

open LaurentPolynomial

variable {R : Type*} [CommSemiring R]

def displacement (word : List (ℤ × R)) : ℤ := (word.map Prod.fst).sum

/-- The patch coefficient at an address is the net addition performed there
relative to the head at entry. A record adds first and then moves. -/
noncomputable def patch : List (ℤ × R) → LaurentPolynomial R
  | [] => 0
  | a :: word => C a.2 + T a.1 * patch word

theorem patch_fold (word : List (ℤ × R)) :
    patch word = word.foldr (fun a p => C a.2 + T a.1 * p) 0 := by
  induction word with
  | nil => rfl
  | cons a word ih => simp only [patch, List.foldr_cons, ih]

def tapeStep (s : ℤ × (ℤ → R)) (a : ℤ × R) : ℤ × (ℤ → R) :=
  (s.1 + a.1, fun address => s.2 address + if address = s.1 then a.2 else 0)

theorem coeff_shift (p : LaurentPolynomial R) (shift address : ℤ) :
    (T shift * p).coeff address = p.coeff (address - shift) := by
  unfold T
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (address - shift) (by intro x _; omega),
    one_mul]

omit [CommSemiring R] in
theorem displacement_append (u v : List (ℤ × R)) :
    displacement (u ++ v) = displacement u + displacement v := by
  simp [displacement]

theorem patch_append (u v : List (ℤ × R)) :
    patch (u ++ v) = patch u + T (displacement u) * patch v := by
  induction u with
  | nil => simp [patch, displacement]
  | cons a u ih =>
      simp only [List.cons_append, patch, ih, mul_add, ← mul_assoc, ← T_add,
        displacement, List.map_cons, List.sum_cons, add_assoc]

/-- One coefficient gives the exact net addition at any signed address.
The base store may be arbitrary and need not have finite support. -/
theorem exact_endpoint (word : List (ℤ × R)) (start : ℤ) (store : ℤ → R) :
    word.foldl tapeStep (start, store) =
      (start + displacement word, fun address => store address + (patch word).coeff (address - start)) := by
  induction word generalizing start store with
  | nil => simp [patch, displacement, AddMonoidAlgebra.coeff_zero]
  | cons a word ih =>
      simp only [List.foldl_cons, tapeStep, ih, displacement, List.map_cons, List.sum_cons]
      congr 1
      · omega
      · funext address
        simp only [patch, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, C_apply, coeff_shift, add_assoc]
        congr 1
        have atHead : address - start = 0 ↔ address = start := by omega
        rw [show address - (start + a.1) = address - start - a.1 by omega]
        simp only [atHead]

/-- When two phases start at the same head and store, their full end tapes
agree exactly when both their displacements and their patches agree. -/
theorem equal_endpoints_iff {S : Type*} [CommRing S] (u v : List (ℤ × S))
    (start : ℤ) (store : ℤ → S) :
    u.foldl tapeStep (start, store) = v.foldl tapeStep (start, store) ↔
      displacement u = displacement v ∧ patch u = patch v := by
  rw [exact_endpoint, exact_endpoint]
  constructor
  · intro same
    have head := congrArg Prod.fst same
    have content := congrArg Prod.snd same
    refine ⟨add_left_cancel head, LaurentPolynomial.ext ?_⟩
    intro i
    have atI := congrFun content (i + start)
    change store (i + start) + (patch u).coeff (i + start - start) =
      store (i + start) + (patch v).coeff (i + start - start) at atI
    simpa only [add_sub_cancel_right] using add_left_cancel atI
  · rintro ⟨head, content⟩
    rw [head, content]

theorem fingerprint_append {K : Type*} [CommSemiring K] (f : R →+* K) (point : Kˣ)
    (u v : List (ℤ × R)) :
    eval₂ f point (patch (u ++ v)) =
      eval₂ f point (patch u) + ((point ^ displacement u).val) * eval₂ f point (patch v) := by
  simp only [patch_append, map_add, map_mul, eval₂_T]

/-- A zero-displacement walk can place one unit addition at each indexed
subset sum. Move records of arbitrary size here can be represented by
doubling strings of native unit moves. -/
def subsetWalk : List ℤ → List (ℤ × R)
  | [] => [(0, 1)]
  | w :: rest => subsetWalk rest ++ [(w, 0)] ++ subsetWalk rest ++ [(-w, 0)]

def subsetSums : List ℤ → List ℤ
  | [] => [0]
  | w :: rest => subsetSums rest ++ (subsetSums rest).map (fun s => w + s)

omit [CommSemiring R] in
@[simp] theorem displacement_nil : displacement ([] : List (ℤ × R)) = 0 := rfl

omit [CommSemiring R] in
@[simp] theorem displacement_cons (a : ℤ × R) (l : List (ℤ × R)) :
    displacement (a :: l) = a.1 + displacement l := rfl

omit [CommSemiring R] in
@[simp] theorem displacement_single (a : ℤ × R) : displacement [a] = a.1 := by simp [displacement]

@[simp] theorem patch_single (a : ℤ × R) : patch [a] = C a.2 := by simp [patch]

theorem subset_walk_displacement (weights : List ℤ) :
    displacement (subsetWalk (R := R) weights) = 0 := by
  induction weights with
  | nil => simp [subsetWalk, displacement]
  | cons w rest ih =>
      simp [subsetWalk, displacement_append, ih]

theorem subset_patch_recurrence (w : ℤ) (rest : List ℤ) :
    patch (subsetWalk (R := R) (w :: rest)) =
      patch (subsetWalk (R := R) rest) + T w * patch (subsetWalk (R := R) rest) := by
  simp [subsetWalk, patch, patch_append, subset_walk_displacement]

theorem count_shifted (w a : ℤ) (l : List ℤ) :
    (l.map (fun z => w + z)).count a = l.count (a - w) := by
  induction l with
  | nil => simp
  | cons b l ih =>
      simp only [List.map_cons, List.count_cons, ih]
      have eq : w + b = a ↔ b = a - w := by omega
      simp [eq]

/-- The number of visits with additions is counted with multiplicity, even
when different choices give the same sum. -/
theorem subset_coefficient {S : Type*} [CommSemiring S] (weights : List ℤ) (address : ℤ) :
    (patch (subsetWalk (R := S) weights)).coeff address = ((subsetSums weights).count address : S) := by
  induction weights generalizing address with
  | nil =>
      simp only [subsetWalk, subsetSums, patch_single, C_apply]
      by_cases h : address = 0
      · subst address
        simp
      · have reverse : (0 : ℤ) ≠ address := Ne.symm h
        simp [h, reverse]
  | cons w rest ih =>
      simp only [subset_patch_recurrence, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_shift, ih, subsetSums,
        List.count_append, count_shifted, Nat.cast_add]

/-- Coefficients may be aggregated by a coarser address map. In particular
casting to a finite cyclic group sums each address residue bucket. -/
theorem aggregate_coeff {M : Type*} [AddMonoid M] [DecidableEq M]
    (addressMap : ℤ →+ M) (p : LaurentPolynomial R) (address : ℤ) :
    (AddMonoidAlgebra.mapDomainRingHom R addressMap p).coeff (addressMap address) =
      ∑ a ∈ p.coeff.support with addressMap a = addressMap address, p.coeff a :=
  Finsupp.mapDomain_apply_eq_sum addressMap p.coeff

/-- Fixed-modulus residue sums can instead be evaluated by deterministic
cyclic shifts and vector additions at each concatenation. -/
theorem aggregate_append {M : Type*} [AddMonoid M]
    (addressMap : ℤ →+ M) (u v : List (ℤ × R)) :
    AddMonoidAlgebra.mapDomainRingHom R addressMap (patch (u ++ v)) =
      AddMonoidAlgebra.mapDomainRingHom R addressMap (patch u) +
        AddMonoidAlgebra.single (addressMap (displacement u)) 1 *
          AddMonoidAlgebra.mapDomainRingHom R addressMap (patch v) := by
  rw [patch_append, map_add, map_mul]
  simp only [T, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

end PvsNP.AdditivePhasePatches


set_option autoImplicit false

namespace PvsNP.NativeAdditivePhasePatches

open Turing.MultiTapeTM.Universal
open PvsNP.AddressTapeReplay
open PvsNP.AdditivePhasePatches

variable {R : Type*} [CommSemiring R]

def moveValue : SignType → ℤ
  | .zero => 0
  | .pos => 1
  | .neg => -1

def act (write : R → Option ℕ → Option ℕ) (tape : Tape) (event : SignType × R) : Tape :=
  tape.apply (some (write event.2 tape.read), event.1)

def encode (tag : Option ℕ → R) (tape : Tape) : ℤ × (ℤ → R) :=
  (tape.head, fun address => tag (cell tape address))

def arithEvent (event : SignType × R) : ℤ × R := (moveValue event.1, event.2)

theorem encode_step (tag : Option ℕ → R) (write : R → Option ℕ → Option ℕ)
    (translation : ∀ value old, tag (write value old) = tag old + value)
    (tape : Tape) (event : SignType × R) :
    encode tag (act write tape event) = tapeStep (encode tag tape) (arithEvent event) := by
  obtain ⟨dir, amount⟩ := event
  apply Prod.ext
  · cases dir <;> simp [encode, act, tapeStep, arithEvent, moveValue, Tape.apply, Tape.move, Tape.write, sub_eq_add_neg]
  · funext address
    change tag (cell (tape.apply (some (write amount tape.read), dir)) address) =
      tag (cell tape address) + if address = tape.head then amount else 0
    rw [cell_apply]
    by_cases h : address = tape.head
    · simp [h, translation, read_eq_cell]
    · simp [h]

theorem encode_walk (tag : Option ℕ → R) (write : R → Option ℕ → Option ℕ)
    (translation : ∀ value old, tag (write value old) = tag old + value)
    (tape : Tape) (events : List (SignType × R)) :
    encode tag (events.foldl (act write) tape) =
      (events.map arithEvent).foldl tapeStep (encode tag tape) := by
  induction events generalizing tape with
  | nil => rfl
  | cons e events ih =>
      simp only [List.foldl_cons, List.map_cons, ← encode_step tag write translation, ih]

/-- With an additive fine-tag transfer, the actual blank-extended native
work tape at the phase boundary is restored from the entry tag and patch. -/
theorem exact_native_tag_endpoint (tag : Option ℕ → R) (write : R → Option ℕ → Option ℕ)
    (translation : ∀ value old, tag (write value old) = tag old + value)
    (tape : Tape) (events : List (SignType × R)) :
    encode tag (events.foldl (act write) tape) =
      (tape.head + displacement (events.map arithEvent),
        fun address => tag (cell tape address) +
          (patch (events.map arithEvent)).coeff (address - tape.head)) := by
  exact (encode_walk tag write translation tape events).trans
    (exact_endpoint (events.map arithEvent) tape.head (fun address => tag (cell tape address)))

end PvsNP.NativeAdditivePhasePatches

open Turing.MultiTapeTM.Universal

theorem solution {R : Type} [CommSemiring R] (tag : Option ℕ → R)
    (write : R → Option ℕ → Option ℕ)
    (translation : ∀ value old, tag (write value old) = tag old + value)
    (tape : Tape) (events : List (SignType × R)) :
    let move := fun dir : SignType => match dir with | .zero => (0 : ℤ) | .pos => 1 | .neg => -1
    let readAt := fun (t : Tape) (address : ℤ) =>
      if t.head ≤ address then t.right[(address - t.head).toNat]?.getD none
      else t.left[(t.head - address - 1).toNat]?.getD none
    let result := events.foldl (fun t a => t.apply (some (write a.2 t.read), a.1)) tape
    let delta := (events.map (fun a => move a.1)).sum
    let patch := events.foldr (fun a p => LaurentPolynomial.C a.2 +
      LaurentPolynomial.T (move a.1) * p) 0
    result.head = tape.head + delta ∧
      ∀ address, tag (readAt result address) =
        tag (readAt tape address) + patch.coeff (address - tape.head) := by
  have folded : (events.map PvsNP.NativeAdditivePhasePatches.arithEvent).foldr
      (fun a p => LaurentPolynomial.C a.2 + LaurentPolynomial.T a.1 * p) 0 =
      events.foldr (fun a p => LaurentPolynomial.C a.2 +
        LaurentPolynomial.T (PvsNP.NativeAdditivePhasePatches.moveValue a.1) * p) 0 := by
    induction events with
    | nil => rfl
    | cons a events ih =>
      simp only [List.map_cons, List.foldr_cons, PvsNP.NativeAdditivePhasePatches.arithEvent, ih]
  have eq := PvsNP.NativeAdditivePhasePatches.exact_native_tag_endpoint tag write translation tape events
  rw [PvsNP.AdditivePhasePatches.patch_fold, folded] at eq
  have head := congrArg Prod.fst eq
  simp only [PvsNP.AdditivePhasePatches.displacement, List.map_map, Function.comp_def,
    PvsNP.NativeAdditivePhasePatches.arithEvent] at head
  exact ⟨head, congrFun (congrArg Prod.snd eq)⟩
