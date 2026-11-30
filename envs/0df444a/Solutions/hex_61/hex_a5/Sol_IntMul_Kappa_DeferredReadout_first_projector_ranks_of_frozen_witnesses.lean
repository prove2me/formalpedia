-- Prove2me | solution 1 for IntMul.Kappa.DeferredReadout.first_projector_ranks_of_frozen_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:40:13.474237+00:00
-- url     : https://prove2.me/submissions/b17907ea-ffbf-491e-b1ef-12ee9c8473c1

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Rat.Defs

open Matrix
open scoped Kronecker

namespace Round7Readout

open Matrix
open scoped Kronecker

abbrev Rect (r n : ℕ) := Matrix (Fin r) (Fin n) ℚ
abbrev Square (n : ℕ) := Rect n n

def metric (n : ℕ) : Square n := 1 - Matrix.of (fun _ _ => (1 / 9 : ℚ))

/-- Multiplying a row by `I - J/9` subtracts its coordinate sum divided by nine. -/
def weighted {n r} (B : Rect r n) : Rect r n := fun i j =>
  B i j - (∑ k, B i k) / 9

theorem weighted_eq_mul {n r} (B : Rect r n) : weighted B = B * metric n := by
  unfold metric
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext i j
  simp [weighted, Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]

/-- The inverse-Gram certificate is small even when the projected ambient space is large. -/
structure Frame (n r : ℕ) where
  basis : Rect r n
  inverseGram : Square r
  inverse_ok : inverseGram * (weighted basis * basis.transpose) = 1

namespace Frame

variable {n r s : ℕ}

def dual (f : Frame n r) : Rect r n := f.inverseGram * weighted f.basis

def proj (f : Frame n r) : Square n := f.basis.transpose * f.dual

theorem dual_mul (f : Frame n r) : f.dual * f.basis.transpose = 1 := by
  rw [dual, Matrix.mul_assoc, f.inverse_ok]

theorem fixes_basis (f : Frame n r) : f.proj * f.basis.transpose = f.basis.transpose := by
  rw [proj, Matrix.mul_assoc, f.dual_mul, Matrix.mul_one]

theorem idempotent (f : Frame n r) : f.proj * f.proj = f.proj := by
  change f.proj * (f.basis.transpose * f.dual) = _
  rw [← Matrix.mul_assoc, f.fixes_basis]
  rfl

/-- The coefficient columns express each earlier generator in the later basis. -/
theorem nested (early : Frame n r) (later : Frame n s) (coeff : Rect s r)
    (h : early.basis.transpose = later.basis.transpose * coeff) :
    later.proj * early.proj = early.proj := by
  have fixes : later.proj * early.basis.transpose = early.basis.transpose := by
    rw [h, ← Matrix.mul_assoc, later.fixes_basis]
  change later.proj * (early.basis.transpose * early.dual) = _
  rw [← Matrix.mul_assoc, fixes]
  rfl

theorem trace_proj (f : Frame n r) : f.proj.trace = (r : ℚ) := by
  rw [proj, Matrix.trace_mul_comm, f.dual_mul, Matrix.trace_one, Fintype.card_fin]

end Frame

/-- In chronological order, the complement reverses absorption. -/
private theorem complement_early {R : Type*} [Ring R] {L E : R} (h : L * E = E) :
    (1 - L) * (1 - E) = 1 - L := by
  rw [mul_sub, mul_one, sub_mul, one_mul, h, sub_self, sub_zero]

private theorem complement_late {R : Type*} [Ring R] {L E : R} (h : L * E = L) :
    (1 - L) * (1 - E) = 1 - E := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]

def auxiliary {n : ℕ} (frame target : Square n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℚ := 1 - (1 - frame) ⊗ₖ target

theorem auxiliary_nested {n : ℕ} {E L T : Square n}
    (nested : L * E = E) (target : T * T = T) :
    auxiliary L T * auxiliary E T = auxiliary E T := by
  apply complement_late
  rw [← Matrix.mul_kronecker_mul, complement_early nested, target]

theorem auxiliary_idempotent {n : ℕ} (f : Square n) (t : Square n)
    (hf : f * f = f) (ht : t * t = t) : auxiliary f t * auxiliary f t = auxiliary f t :=
  auxiliary_nested hf ht

theorem trace_eq_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℚ) (h : P * P = P) : P.trace = (P.rank : ℚ) := by
  have idem : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, h]
  rw [← P.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idem).trace]
  rfl

theorem auxiliary_rank {n r : ℕ} (frame : Frame n r) (target : Frame n 1) :
    ((auxiliary frame.proj target.proj).rank : ℚ) = (n : ℚ) * n - (n - (r : ℚ)) := by
  rw [← trace_eq_rank _ (auxiliary_idempotent _ _ frame.idempotent target.idempotent)]
  simp [auxiliary, Matrix.trace_sub, Matrix.trace_kronecker, frame.trace_proj,
    target.trace_proj, Matrix.trace_one, Fintype.card_prod]

end Round7Readout

/-! Target zero of the two frozen round-seven schedules. `check.py` verifies the
actual slot IDs, time order, target triple and generating rows against the files. -/
namespace Round7Readout.Samples

open Matrix

structure Columns where
  a : Fin 23
  b : Fin 23
  c : Fin 23
  pivot : Fin 23

def plain : Columns := ⟨10, 11, 12, 13⟩
def staircase : Columns := ⟨18, 19, 20, 21⟩
def plainSlots : ℕ × ℕ := (11469, 19939)
def staircaseSlots : ℕ × ℕ := (11591, 20148)
def targetTriple : Fin 3 → Fin 23 := ![0, 1, 2]

def diff (i p j : Fin 23) : ℚ := (if j = i then 1 else 0) - (if j = p then 1 else 0)

def earlyRows (x : Columns) : Rect 1 23 := fun _ => diff x.c x.pivot

def lateRows (x : Columns) : Rect 3 23 := fun i => diff (![x.a, x.b, x.c] i) x.pivot

def targetRow : Rect 1 23 := fun _ j => if j ∈ Finset.univ.image targetTriple then 1 else 0

private def gram1 : Square 1 := fun _ _ => 2
private def inverse1 : Square 1 := fun _ _ => 1 / 2
private def gram3 : Square 3 := fun i j => if i = j then 2 else 1
private def inverse3 : Square 3 := fun i j => (if i = j then 1 else 0) - 1 / 4
private def lastColumn : Rect 3 1 := fun i _ => if i = 2 then 1 else 0

private theorem inverse1_ok : inverse1 * gram1 = 1 := by decide +kernel
private theorem inverse3_ok : inverse3 * gram3 = 1 := by decide +kernel

private def shifted {r : ℕ} (B : Rect r 23) (s : ℚ) : Rect r 23 := fun i j => B i j - s / 9

private def withGram {r : ℕ} (B : Rect r 23) (s : ℚ) (g inv : Square r)
    (hs : ∀ i, ∑ j, B i j = s)
    (hg : shifted B s * B.transpose = g)
    (hi : inv * g = 1) : Frame 23 r where
  basis := B
  inverseGram := inv
  inverse_ok := by
    have hw : weighted B = shifted B s := by
      ext i j
      simp only [weighted, shifted, hs]
    rw [hw, hg, hi]

private def target : Frame 23 1 :=
  withGram targetRow 3 gram1 inverse1 (by decide +kernel) (by decide +kernel) inverse1_ok

/-- For the target triple this is precisely the published rank-one line
projector `vecMulVec t ((t - (sum t)/9)/2)` in the unpermuted basis. -/
theorem target_formula : target.proj = vecMulVec (targetRow 0)
    (fun j => (targetRow 0 j - (∑ i, targetRow 0 i) / 9) / 2) := by
  ext i j
  simp [target, withGram, Frame.proj, Frame.dual, inverse1, weighted, Matrix.mul_apply,
    Matrix.vecMulVec, div_eq_mul_inv, mul_comm]

private structure Certified (x : Columns) : Prop where
  earlySum : ∀ i, ∑ j, earlyRows x i j = 0
  earlyGram : shifted (earlyRows x) 0 * (earlyRows x).transpose = gram1
  lateSum : ∀ i, ∑ j, lateRows x i j = 0
  lateGram : shifted (lateRows x) 0 * (lateRows x).transpose = gram3
  factor : (earlyRows x).transpose = (lateRows x).transpose * lastColumn

private theorem plainCert : Certified plain := by constructor <;> decide +kernel
private theorem stairsCert : Certified staircase := by constructor <;> decide +kernel

private def early {x : Columns} (h : Certified x) : Frame 23 1 :=
  withGram (earlyRows x) 0 gram1 inverse1 h.earlySum h.earlyGram inverse1_ok

private def late {x : Columns} (h : Certified x) : Frame 23 3 :=
  withGram (lateRows x) 0 gram3 inverse3 h.lateSum h.lateGram inverse3_ok

/-- Strict nesting of the raw frame projectors and the resulting auxiliary
edges, with the two ranks in the 529-dimensional network coordinate space. -/
structure ReadoutFacts (E L T : Square 23) : Prop where
  nesting : L * E = E
  strict : E ≠ L
  first_idempotent : auxiliary E T * auxiliary E T = auxiliary E T
  second_idempotent : auxiliary L T * auxiliary L T = auxiliary L T
  edge_nesting : auxiliary L T * auxiliary E T = auxiliary E T
  first_rank : (auxiliary E T).rank = 507
  second_rank : (auxiliary L T).rank = 509

private theorem readoutFacts {x : Columns} (h : Certified x) :
    ReadoutFacts (early h).proj (late h).proj target.proj := by
  have nested := Frame.nested (early h) (late h) lastColumn h.factor
  refine ⟨nested, ?_, auxiliary_idempotent _ _ (early h).idempotent target.idempotent,
    auxiliary_idempotent _ _ (late h).idempotent target.idempotent,
    auxiliary_nested nested target.idempotent, ?_, ?_⟩
  · intro heq
    have ht := congrArg Matrix.trace heq
    rw [(early h).trace_proj, (late h).trace_proj] at ht
    exact (by decide : ¬ ((1 : ℕ) : ℚ) = (3 : ℕ)) ht
  · have hr := auxiliary_rank (early h) target
    norm_num at hr
    exact_mod_cast hr
  · have hr := auxiliary_rank (late h) target
    norm_num at hr
    exact_mod_cast hr

def plainReadoutClaim : Prop := ReadoutFacts (early plainCert).proj (late plainCert).proj target.proj

def staircaseReadoutClaim : Prop := ReadoutFacts (early stairsCert).proj (late stairsCert).proj target.proj

theorem plain_readouts : plainReadoutClaim :=
  readoutFacts plainCert

theorem staircase_readouts : staircaseReadoutClaim :=
  readoutFacts stairsCert

#print axioms plain_readouts
#print axioms staircase_readouts
#print axioms target_formula
end Round7Readout.Samples


theorem solution (staircase : Bool) :
    let a : Fin 23 := if staircase then 18 else 10
    let b : Fin 23 := if staircase then 19 else 11
    let c : Fin 23 := if staircase then 20 else 12
    let p : Fin 23 := if staircase then 21 else 13
    let diff (i j : Fin 23) : ℚ := (if j = i then 1 else 0) - (if j = p then 1 else 0)
    let proj {r : ℕ} (basis : Matrix (Fin r) (Fin 23) ℚ)
        (inverse : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin 23) (Fin 23) ℚ :=
      basis.transpose * (inverse * Matrix.of (fun i j => basis i j - (∑ k, basis i k) / 9))
    let E := proj (fun (_ : Fin 1) j => diff c j) (fun _ _ => 1 / 2)
    let L := proj (fun (i : Fin 3) j => diff (![a, b, c] i) j)
      (fun i j => (if i = j then 1 else 0) - 1 / 4)
    let T := proj (fun (_ : Fin 1) j => if j ∈ Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 23)
      then 1 else 0) (fun _ _ => 1 / 2)
    let readout (P : Matrix (Fin 23) (Fin 23) ℚ) :
        Matrix (Fin 23 × Fin 23) (Fin 23 × Fin 23) ℚ :=
      1 - (1 - P) ⊗ₖ T
    L * E = E ∧ E ≠ L ∧
      readout E * readout E = readout E ∧ readout L * readout L = readout L ∧
      readout L * readout E = readout E ∧ (readout E).rank = 507 ∧ (readout L).rank = 509 := by
  cases staircase
  · have h := Round7Readout.Samples.plain_readouts
    exact ⟨h.nesting, h.strict, h.first_idempotent, h.second_idempotent, h.edge_nesting,
      h.first_rank, h.second_rank⟩
  · have h := Round7Readout.Samples.staircase_readouts
    exact ⟨h.nesting, h.strict, h.first_idempotent, h.second_idempotent, h.edge_nesting,
      h.first_rank, h.second_rank⟩
