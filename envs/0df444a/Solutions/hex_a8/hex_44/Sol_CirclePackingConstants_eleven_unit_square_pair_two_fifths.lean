-- Prove2me | solution 1 for CirclePackingConstants.eleven_unit_square_pair_two_fifths
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T06:09:38.183635+00:00
-- url     : https://prove2.me/submissions/e0c2972d-cf6b-4b1d-a867-60423f0f76d5

import Init.Data.BitVec.Lemmas
import Theorems.hex_b0.hex_a0.Thm_CirclePackingConstants_quarter_mesh_six_cell_obstructions
import Theorems.hex_68.hex_c6.Thm_CirclePackingConstants_quarter_mesh_seven_cell_obstructions
import Theorems.hex_0b.hex_a5.Thm_CirclePackingConstants_quarter_mesh_eight_cell_obstructions
import Theorems.hex_df.hex_78.Thm_CirclePackingConstants_quarter_mesh_nine_cell_obstructions
import Theorems.hex_1b.hex_f8.Thm_CirclePackingConstants_quarter_mesh_eleven_cell_obstructions
import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Data.Int.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

namespace CirclePackingTileIntervals

/-- Integer intervals for a mesh projection. -/
structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

def Span.Holds (r : Span) (z : ℤ) : Prop := r.lo ≤ z ∧ z ≤ r.hi

def Span.diameterAcross (a b : Span) : ℤ := max (a.hi - b.lo) (b.hi - a.lo)

theorem Span.abs_sub_le {a b : Span} {x y : ℤ} (hx : a.Holds x) (hy : b.Holds y) :
    |x-y| ≤ a.diameterAcross b := by
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  apply abs_le.mpr
  constructor <;> unfold diameterAcross <;> omega

/-- A separated pair of centered labels admits an outer estimate on the rotated axes. -/
theorem diagonal_separation (dx dy d : ℤ)
    (h : d^2 < (|dx|+1)^2 + (|dy|+1)^2) :
    2*d^2 < (|dx+dy|+2)^2 + (|dx-dy|+2)^2 := by
  have hx : |2*dx| ≤ |dx+dy| + |dx-dy| := by
    convert abs_add_le (dx+dy) (dx-dy) using 1 <;> congr 1 <;> ring
  have hy : |2*dy| ≤ |dx+dy| + |dx-dy| := by
    simpa only [show 2*dy = (dx+dy)-(dx-dy) by ring] using
      (abs_sub (dx+dy) (dx-dy))
  have hsum : |dx| + |dy| ≤ |dx+dy| + |dx-dy| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)] at hx hy
    linarith
  nlinarith only [h, hsum, sq_abs dx, sq_abs dy, sq_abs (dx+dy), sq_abs (dx-dy)]

/-- A candidate lower bound for separation on one axis is certified by one squared inequality. -/
theorem projection_gap {u v e p D k : ℤ}
    (he : 0 ≤ e) (hp : |v| ≤ p) (h : D < (|u|+e)^2 + (|v|+e)^2)
    (hk : 0 < k) (hcheck : (k-1+e)^2 + (p+e)^2 ≤ D) : k ≤ |u| := by
  by_contra! hbad
  have hu : |u|+e ≤ k-1+e := by omega
  have hv : |v|+e ≤ p+e := by omega
  have hu2 : (|u|+e)^2 ≤ (k-1+e)^2 := by
    gcongr
  have hv2 : (|v|+e)^2 ≤ (p+e)^2 := by
    gcongr
  omega

/-- A failed orientation leaves a forced bound on both labels. -/
theorem oriented_gap {a b : Span} {x y k : ℤ} (hx : a.Holds x) (hy : b.Holds y)
    (hgap : k ≤ |x-y|) (hwrong : a.hi-b.lo < k) :
    x ≤ b.hi-k ∧ a.lo+k ≤ y := by
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  rcases le_total 0 (x-y) with h | h
  · rw [abs_of_nonneg h] at hgap
    omega
  · rw [abs_of_nonpos h] at hgap
    omega

end CirclePackingTileIntervals

set_option autoImplicit false

namespace CirclePackingTileOctagons
open CirclePackingTileIntervals

abbrev Point := ℤ × ℤ

inductive Axis | x | y | sum | diff deriving DecidableEq, Repr
inductive Direction | pos (axis : Axis) | neg (axis : Axis) deriving DecidableEq, Repr

def Axis.atPoint : Axis → Point → ℤ
  | .x, p => p.1
  | .y, p => p.2
  | .sum, p => p.1+p.2
  | .diff, p => p.1-p.2

def Axis.other : Axis → Axis
  | .x => .y
  | .y => .x
  | .sum => .diff
  | .diff => .sum

def Axis.slack : Axis → ℤ
  | .x | .y => 1
  | .sum | .diff => 2

def Direction.atPoint : Direction → Point → ℤ
  | .pos a, p => a.atPoint p
  | .neg a, p => -a.atPoint p

def Direction.coeff (u : Direction) : Point := (u.atPoint (1,0), u.atPoint (0,1))

theorem Direction.linear (u : Direction) (p : Point) :
    u.atPoint p = u.coeff.1 * p.1 + u.coeff.2 * p.2 := by
  rcases u with a | a <;> cases a <;> simp [coeff,atPoint,Axis.atPoint] <;> ring

structure Box where
  x : Span
  y : Span
  sum : Span
  diff : Span
  deriving DecidableEq, Inhabited, Repr

def Box.span (b : Box) : Axis → Span
  | .x => b.x
  | .y => b.y
  | .sum => b.sum
  | .diff => b.diff

def Box.upper (b : Box) : Direction → ℤ
  | .pos a => (b.span a).hi
  | .neg a => -(b.span a).lo

def Box.holds (b : Box) (p : Point) := ∀ u : Direction, u.atPoint p ≤ b.upper u

theorem Box.holds_span {b : Box} {p : Point} (h : b.holds p) (a : Axis) :
    (b.span a).Holds (a.atPoint p) := by
  have hl := h (.neg a)
  have hr := h (.pos a)
  simp only [Direction.atPoint,Box.upper] at hl hr
  exact ⟨by omega,hr⟩

def Box.change (b : Box) (a : Axis) (r : Span) : Box :=
  match a with
  | .x => {b with x:=r}
  | .y => {b with y:=r}
  | .sum => {b with sum:=r}
  | .diff => {b with diff:=r}

def Box.limit (b : Box) (v : Direction) (t : ℤ) : Box :=
  match v with
  | .pos a => b.change a {(b.span a) with hi:=min (b.span a).hi t}
  | .neg a => b.change a {(b.span a) with lo:=max (b.span a).lo (-t)}

theorem Box.limit_sound {b : Box} {p : Point} {v : Direction} {t : ℤ}
    (hb : b.holds p) (h : v.atPoint p ≤ t) : (b.limit v t).holds p := by
  intro u
  have hbase := hb u
  rcases u with a | a <;> rcases v with c | c <;> cases a <;> cases c <;>
    simp_all [limit,change,upper,span,Direction.atPoint] <;> omega

/-- All within-point projections used by the interval engine are obtained by
adding two signed linear bounds and outward division by one or two. -/
def linearEdit (b : Box) (target left right : Direction) (k t : ℤ) : Box :=
  if 0 < k ∧ k*target.coeff.1 = left.coeff.1+right.coeff.1 ∧
      k*target.coeff.2 = left.coeff.2+right.coeff.2 ∧
      b.upper left+b.upper right < k*(t+1) then b.limit target t else b

theorem linearEdit_sound {b : Box} {p : Point} (hb : b.holds p)
    (target left right : Direction) (k t : ℤ) : (linearEdit b target left right k t).holds p := by
  unfold linearEdit
  split
  next h =>
    obtain ⟨hk,hx,hy,hnum⟩ := h
    apply Box.limit_sound hb
    have he : k * target.atPoint p = left.atPoint p + right.atPoint p := by
      rw [Direction.linear target,Direction.linear left,Direction.linear right]
      linear_combination p.1*hx + p.2*hy
    by_contra! hn
    have hmul : k*(t+1) ≤ k*target.atPoint p :=
      mul_le_mul_of_nonneg_left (by omega) hk.le
    have hleft := hb left
    have hright := hb right
    omega
  next => exact hb

def separated (d : ℤ) (p q : Point) :=
  d^2 < (|p.1-q.1|+1)^2 + (|p.2-q.2|+1)^2

theorem separated_projection {d : ℤ} {p q : Point} (h : separated d p q) (a : Axis) :
    a.slack*d^2 < (|a.atPoint p-a.atPoint q|+a.slack)^2 +
      (|a.other.atPoint p-a.other.atPoint q|+a.slack)^2 := by
  have hd := diagonal_separation (p.1-q.1) (p.2-q.2) d h
  have s : p.1-q.1+(p.2-q.2) = p.1+p.2-(q.1+q.2) := by ring
  have t : p.1-q.1-(p.2-q.2) = p.1-p.2-(q.1-q.2) := by ring
  rw [s,t] at hd
  cases a <;> simp only [Axis.slack,Axis.atPoint,Axis.other,one_mul]
  · exact h
  · simpa only [separated,add_comm] using h
  · exact hd
  · simpa only [add_comm] using hd

/-- A directional cut moves the upper face of the first box and the lower
face of the second when strict separation rules out the opposite ordering. -/
def pairEdit (d : ℤ) (a : Axis) (b c : Box) (g : ℤ) : Box × Box :=
  let e := a.slack
  let p := (b.span a.other).diameterAcross (c.span a.other)
  if 0 < g ∧ (g-1+e)^2 + (p+e)^2 ≤ e*d^2 ∧ (b.span a).hi-(c.span a).lo < g then
    (b.limit (.pos a) ((c.span a).hi-g), c.limit (.neg a) (-((b.span a).lo+g)))
  else (b,c)

theorem pairEdit_sound {d : ℤ} {p q : Point} {b c : Box} (hb : b.holds p) (hc : c.holds q)
    (hs : separated d p q) (a : Axis) (g : ℤ) :
    (pairEdit d a b c g).1.holds p ∧ (pairEdit d a b c g).2.holds q := by
  unfold pairEdit
  dsimp only
  split
  next h =>
    obtain ⟨hg,hnum,hwrong⟩ := h
    have hother := Span.abs_sub_le (Box.holds_span hb a.other) (Box.holds_span hc a.other)
    have he : 0 ≤ a.slack := by cases a <;> decide
    have hd := projection_gap he hother (separated_projection hs a) hg hnum
    obtain ⟨hl,hr⟩ := oriented_gap (Box.holds_span hb a) (Box.holds_span hc a) hd hwrong
    exact ⟨Box.limit_sound hb hl,Box.limit_sound hc (by change -a.atPoint q ≤ -(_+_); omega)⟩
  next => exact ⟨hb,hc⟩

inductive Edit (n : ℕ) where
  | linear (i : Fin n) (target left right : Direction) (k bound : ℤ)
  | pair (i j : Fin n) (axis : Axis) (gap : ℤ)
  deriving Repr

def perform {n : ℕ} (d : ℤ) (s : Vector Box n) : Edit n → Vector Box n
  | .linear i t l r k b => s.set i.val (linearEdit s[i.val] t l r k b) i.isLt
  | .pair i j axis g =>
    if i=j then s else
    let (left,right) := pairEdit d axis s[i.val] s[j.val] g
    (s.set i.val left i.isLt).set j.val right j.isLt

def fits {n : ℕ} (s : Vector Box n) (p : Fin n → Point) :=
  ∀ i : Fin n, (s[i.val]).holds (p i)

def mutuallySeparated {n : ℕ} (d : ℤ) (p : Fin n → Point) :=
  ∀ i j, i ≠ j → separated d (p i) (p j)

theorem perform_sound {n : ℕ} {d : ℤ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (hd : mutuallySeparated d p) (e : Edit n) : fits (perform d s e) p := by
  cases e with
  | linear i t l r k b =>
    intro a
    by_cases he : i=a
    · subst a
      simpa [perform] using linearEdit_sound (hs i) t l r k b
    · have hval : i.val ≠ a.val := fun h => he (Fin.ext h)
      simpa [perform,Vector.getElem_set_ne _ _ hval] using hs a
  | pair i j axis gap =>
    by_cases he : i=j
    · simpa [perform,he] using hs
    · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
      have hpair := pairEdit_sound (hs i) (hs j) (hd _ _ he) axis gap
      intro a
      by_cases hi : i=a
      · subst a
        simpa [perform,he,Vector.getElem_set_ne _ _ hij.symm] using hpair.1
      · by_cases hj : j=a
        · subst a
          simpa [perform,he] using hpair.2
        · have hivi : i.val ≠ a.val := fun h => hi (Fin.ext h)
          have hivj : j.val ≠ a.val := fun h => hj (Fin.ext h)
          simpa [perform,he,Vector.getElem_set_ne _ _ hivi,Vector.getElem_set_ne _ _ hivj] using hs a

theorem edits_sound {n : ℕ} {d : ℤ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (hd : mutuallySeparated d p) (edits : List (Edit n)) :
    fits (edits.foldl (perform d) s) p := by
  induction edits generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (perform_sound hs hd e)

def lowerBranch {n : ℕ} (s : Vector Box n) (i : Fin n) (a : Axis) (cut : ℤ) :=
  s.set i.val ((s[i.val]).limit (.pos a) cut) i.isLt

def upperBranch {n : ℕ} (s : Vector Box n) (i : Fin n) (a : Axis) (cut : ℤ) :=
  s.set i.val ((s[i.val]).limit (.neg a) (-(cut+1))) i.isLt

theorem branch_choice {n : ℕ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (i : Fin n) (a : Axis) (cut : ℤ) :
    fits (lowerBranch s i a cut) p ∨ fits (upperBranch s i a cut) p := by
  by_cases h : a.atPoint (p i) ≤ cut
  · left
    intro j
    by_cases hj : i=j
    · subst j
      simpa [lowerBranch] using Box.limit_sound (hs i) (v:=.pos a) h
    · have hv : i.val ≠ j.val := fun e => hj (Fin.ext e)
      simpa [lowerBranch,Vector.getElem_set_ne _ _ hv] using hs j
  · right
    intro j
    by_cases hj : i=j
    · subst j
      have hneg : (Direction.neg a).atPoint (p i) ≤ -(cut+1) := by
        change -a.atPoint (p i) ≤ -(cut+1)
        omega
      simpa [upperBranch] using Box.limit_sound (hs i) hneg
    · have hv : i.val ≠ j.val := fun e => hj (Fin.ext e)
      simpa [upperBranch,Vector.getElem_set_ne _ _ hv] using hs j

inductive Trace (n : ℕ) where
  | close (steps : List (Edit n)) (i : Fin n) (a : Axis)
  | branch (steps : List (Edit n)) (i : Fin n) (a : Axis) (cut : ℤ) (left right : Trace n)

def Trace.check {n : ℕ} (d : ℤ) (s : Vector Box n) : Trace n → Bool
  | .close es i a =>
    let b := ((es.foldl (perform d) s)[i.val]).span a
    decide (b.hi < b.lo)
  | .branch es i a cut l r =>
    let t := es.foldl (perform d) s
    l.check d (lowerBranch t i a cut) && r.check d (upperBranch t i a cut)

theorem Trace.sound {n : ℕ} {d : ℤ} {s : Vector Box n} (t : Trace n) (hc : t.check d s = true) :
    ¬ ∃ p : Fin n → Point, fits s p ∧ mutuallySeparated d p := by
  induction t generalizing s with
  | close es i a =>
    rintro ⟨p,hs,hd⟩
    have h := Box.holds_span ((edits_sound hs hd es) i) a
    simp only [check,decide_eq_true_eq] at hc
    obtain ⟨hl,hh⟩ := h
    omega
  | branch es i a cut l r ihl ihr =>
    rintro ⟨p,hs,hd⟩
    simp only [check,Bool.and_eq_true] at hc
    rcases branch_choice (edits_sound hs hd es) i a cut with h | h
    · exact ihl hc.1 ⟨p,h,hd⟩
    · exact ihr hc.2 ⟨p,h,hd⟩

def initialBox (tile : ℤ) (x y : ℤ) : Box :=
  ⟨⟨x,x+tile⟩,⟨y,y+tile⟩,⟨x+y,x+y+2*tile⟩,⟨x-y-tile,x-y+tile⟩⟩

theorem initial_holds {tile x y : ℤ} {p : Point}
    (hx : x ≤ p.1 ∧ p.1 ≤ x+tile) (hy : y ≤ p.2 ∧ p.2 ≤ y+tile) :
    (initialBox tile x y).holds p := by
  intro dir
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  rcases dir with a | a <;> cases a <;>
    simp only [Direction.atPoint,Axis.atPoint,initialBox,Box.upper,Box.span] <;> omega

end CirclePackingTileOctagons

set_option autoImplicit false
namespace CirclePackingQuarterTransport
open CirclePackingTileOctagons

def inTile (t p : Point) : Prop :=
  960*t.1 ≤ p.1 ∧ p.1 ≤ 960*(t.1+1) ∧ 960*t.2 ≤ p.2 ∧ p.2 ≤ 960*(t.2+1)

def gridBox (t : Point) : Box :=
  ⟨⟨960*t.1,960*(t.1+1)⟩,⟨960*t.2,960*(t.2+1)⟩,
   ⟨960*(t.1+t.2),960*(t.1+t.2+2)⟩,⟨960*(t.1-t.2-1),960*(t.1-t.2+1)⟩⟩

theorem gridBox_holds {t p : Point} (h : inTile t p) : (gridBox t).holds p := by
  obtain ⟨hx,hX,hy,hY⟩ := h
  rintro (a|a) <;> cases a <;> simp [gridBox, Box.upper, Box.span,
    Direction.atPoint, Axis.atPoint] <;> omega

structure Motion where
  swap : Bool
  flipX : Bool
  flipY : Bool
  dx : ℤ
  dy : ℤ

def unswap (s : Bool) (x y : ℤ) : Point := if s then (y,x) else (x,y)
def undoTile (s : Bool) (u x : ℤ) := if s then u-x else x-u
def undoCoord (s : Bool) (u x : ℤ) := if s then 960*(u+1)-x else x-960*u
def Motion.tile (m : Motion) (t : Point) :=
  unswap m.swap (undoTile m.flipX m.dx t.1) (undoTile m.flipY m.dy t.2)
def Motion.point (m : Motion) (p : Point) :=
  unswap m.swap (undoCoord m.flipX m.dx p.1) (undoCoord m.flipY m.dy p.2)

theorem Motion.tile_sound (m : Motion) {t p : Point} (h : inTile t p) :
    inTile (m.tile t) (m.point p) := by
  obtain ⟨s,rx,ry,u,v⟩ := m
  obtain ⟨hx,hX,hy,hY⟩ := h
  cases s <;> cases rx <;> cases ry <;>
    simp [inTile,Motion.tile,Motion.point,unswap,undoTile,undoCoord] <;> omega

theorem undo_abs (s : Bool) (u x y : ℤ) :
    |undoCoord s u x - undoCoord s u y| = |x-y| := by
  cases s
  · simp [undoCoord]
  · simp only [undoCoord,if_true]
    rw [show 960*(u+1)-x-(960*(u+1)-y) = -(x-y) by ring, abs_neg]

theorem Motion.separation (m : Motion) {p q : Point} {d : ℤ} (h : separated d p q) :
    separated d (m.point p) (m.point q) := by
  obtain ⟨s,rx,ry,u,v⟩ := m
  cases s <;> simp only [separated,Motion.point,unswap,Bool.false_eq_true,
    if_false,if_true,undo_abs] at * <;> omega

def site (i : Fin 16) : Point := (i.val % 4,i.val / 4)

def Realizes (b : BitVec 16) : Prop :=
  ∃ q : Fin 16 → Point, (∀ i, b.getLsbD i.val = true → inTile (site i) (q i)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      separated 1536 (q i) (q j)

theorem forbids_transformed {b mask : BitVec 16} {n : ℕ} {initial : Vector Box n}
    (m : Motion) (indices : Vector (Fin 16) n)
    (distinct : Function.Injective indices.get)
    (marked : ∀ i : Fin n, mask.getLsbD (indices.get i).val = true)
    (boxes : ∀ i : Fin n, initial[i.val] = gridBox (m.tile (site (indices.get i))))
    (exclusion : ¬ ∃ p : Fin n → Point, fits initial p ∧ mutuallySeparated 1536 p)
    (real : Realizes b) : (b &&& mask) ≠ mask := by
  obtain ⟨q,hq,hd⟩ := real
  intro eq
  have hb (i : Fin n) : b.getLsbD (indices.get i).val = true := by
    have hh := congrArg (fun v : BitVec 16 => v.getLsbD (indices.get i).val) eq
    simpa [BitVec.getLsbD_and,marked i] using hh
  apply exclusion
  refine ⟨fun i => m.point (q (indices.get i)), ?_, ?_⟩
  · intro i
    rw [boxes i]
    exact gridBox_holds (m.tile_sound (hq _ (hb i)))
  · intro i j hij
    exact m.separation (hd _ _ (hb i) (hb j) (fun he => hij (distinct he)))

theorem popcount_sum {w : ℕ} (b : BitVec w) :
    b.cpop.toNat = ∑ i : Fin w, (b.getLsbD i.val).toNat := by
  have loop (n : ℕ) : b.cpopNatRec n 0 = ∑ i : Fin n, (b.getLsbD i.val).toNat := by
    induction n with
    | zero => simp [BitVec.cpopNatRec]
    | succ n ih =>
      rw [BitVec.cpopNatRec_succ, Fin.sum_univ_castSucc,
        BitVec.cpopNatRec_eq (acc := 0 + (b.getLsbD n).toNat), ih]
      simp
  rw [BitVec.toNat_cpop,loop]

end CirclePackingQuarterTransport

set_option autoImplicit false
namespace CirclePackingQuarterTransport
open CirclePackingTileOctagons

def bitset (s : Finset (Fin 16)) : BitVec 16 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 16 => decide (i ∈ s)))).cast (by simp)

@[simp] theorem bitset_bit (s : Finset (Fin 16)) (i : Fin 16) :
    (bitset s).getLsbD i.val = decide (i ∈ s) := by
  simp only [bitset, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_ofFn]

theorem bitset_count (s : Finset (Fin 16)) : (bitset s).cpop.toNat = s.card := by
  rw [popcount_sum]
  calc
    _ = ∑ i : Fin 16, if i ∈ s then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [bitset_bit]
      by_cases hi : i ∈ s <;> simp [hi]
    _ = s.card := by simp

/-- Points assigned to distinct quarter tiles define a realizable Boolean occupancy. -/
theorem cardinal_from_occupancy {n : ℕ} (indices : Fin n ↪ Fin 16) (p : Fin n → Point)
    (inside : ∀ i, inTile (site (indices i)) (p i)) (hd : mutuallySeparated 1536 p)
    (limit : ∀ b : BitVec 16, Realizes b → b.cpop ≤ 10) : n ≤ 10 := by
  classical
  let s := Finset.univ.map indices
  let q (j : Fin 16) := if h : ∃ i, indices i = j then p (Classical.choose h) else (0,0)
  have hqi (i : Fin n) : q (indices i) = p i := by
    have h : ∃ j, indices j = indices i := ⟨i,rfl⟩
    simp only [q,dif_pos h]
    exact congrArg p (indices.injective (Classical.choose_spec h))
  have selected {j : Fin 16} (hj : (bitset s).getLsbD j.val = true) : ∃ i, indices i = j := by
    rw [bitset_bit,decide_eq_true_eq] at hj
    simpa [s] using hj
  have real : Realizes (bitset s) := by
    refine ⟨q,?_,?_⟩
    · intro j hj
      obtain ⟨i,rfl⟩ := selected hj
      simpa only [hqi] using inside i
    · intro j k hj hk hne
      obtain ⟨a,rfl⟩ := selected hj
      obtain ⟨b,rfl⟩ := selected hk
      rw [hqi,hqi]
      exact hd a b (fun eq => hne (congrArg indices eq))
  have h := limit _ real
  change (bitset s).cpop.toNat ≤ (10 : BitVec 16).toNat at h
  rw [bitset_count] at h
  simpa [s] using h

def quarterBin (x : ℤ) : Fin 4 := ⟨min (x.toNat / 960) 3,by omega⟩
def quarterIndex (p : Point) : Fin 16 :=
  ⟨(quarterBin p.1).val+4*(quarterBin p.2).val,by
    have hx := (quarterBin p.1).isLt
    have hy := (quarterBin p.2).isLt
    omega⟩

theorem quarterBin_bounds {x : ℤ} (h : 0 ≤ x ∧ x ≤ 3840) :
    960*((quarterBin x).val:ℤ) ≤ x ∧ x ≤ 960*((quarterBin x).val+1:ℤ) := by
  simp only [quarterBin]
  omega

theorem quarterIndex_tile {p : Point} (hx : 0≤ p.1 ∧ p.1≤3840) (hy : 0≤ p.2 ∧ p.2≤3840) :
    inTile (site (quarterIndex p)) p := by
  have h1 := (quarterBin p.1).isLt
  have h2 := (quarterBin p.2).isLt
  have tx := quarterBin_bounds hx
  have ty := quarterBin_bounds hy
  unfold inTile site quarterIndex
  push_cast
  omega

theorem separated_not_same_tile {p q t : Point} (hp : inTile t p) (hq : inTile t q)
    (hd : separated 1536 p q) : False := by
  obtain ⟨lx,ux,ly,uy⟩ := hp
  obtain ⟨lX,uX,lY,uY⟩ := hq
  have hx : |p.1-q.1|≤960 := abs_le.mpr ⟨by omega,by omega⟩
  have hy : |p.2-q.2|≤960 := abs_le.mpr ⟨by omega,by omega⟩
  have hX : (|p.1-q.1|+1)^2 ≤ (961:ℤ)^2 := pow_le_pow_left₀ (by positivity) (by omega) _
  have hY : (|p.2-q.2|+1)^2 ≤ (961:ℤ)^2 := pow_le_pow_left₀ (by positivity) (by omega) _
  unfold separated at hd
  omega

/-- Translation to the first quarter preserves separation, even on a shared boundary. -/
theorem translated_quarter_bound {n : ℕ} (p : Fin n → Point) (u v : ℤ)
    (hx : ∀ i, u ≤ (p i).1 ∧ (p i).1 ≤ u+3840)
    (hy : ∀ i, v ≤ (p i).2 ∧ (p i).2 ≤ v+3840) (hd : mutuallySeparated 1536 p)
    (limit : ∀ b : BitVec 16, Realizes b → b.cpop ≤ 10) : n ≤ 10 := by
  let q (i : Fin n) : Point := ((p i).1-u,(p i).2-v)
  have inside (i : Fin n) : inTile (site (quarterIndex (q i))) (q i) := by
    have xx := hx i
    have yy := hy i
    apply quarterIndex_tile <;> simp only [q] <;> omega
  have sep : mutuallySeparated 1536 q := by
    intro i j hn
    simpa [q,separated] using hd i j hn
  have inject : Function.Injective (fun i => quarterIndex (q i)) := by
    intro i j eq
    change quarterIndex (q i) = quarterIndex (q j) at eq
    by_contra hn
    apply separated_not_same_tile (inside i) _ (sep i j hn)
    rw [eq]
    exact inside j
  exact cardinal_from_occupancy ⟨_,inject⟩ q inside sep limit

end CirclePackingQuarterTransport

set_option autoImplicit false
namespace CirclePackingQuarterTransport

private theorem strict_floor_gap (a b : ℝ) : |a-b| < |(⌊a⌋:ℝ)-(⌊b⌋:ℝ)|+1 := by
  have ha := Int.floor_le a
  have hA := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hB := Int.lt_floor_add_one b
  apply abs_lt.mpr
  constructor
  · linarith [neg_le_abs ((⌊a⌋:ℝ)-(⌊b⌋:ℝ))]
  · linarith [le_abs_self ((⌊a⌋:ℝ)-(⌊b⌋:ℝ))]

theorem eleven_close_from_quarter_capacity
    (limit : ∀ b : BitVec 16, Realizes b → b.cpop ≤ 10)
    (p : Fin 11 → CirclePackingConstants.Point)
    (box : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ CirclePackingConstants.sqDist (p i) (p j) ≤ 4/25 := by
  by_contra! hn
  let q (i : Fin 11) : CirclePackingTileOctagons.Point :=
    (⌊3840*(p i).1⌋,⌊3840*(p i).2⌋)
  have bounds {x : ℝ} (lo : 0≤ x) (hi : x≤1) :
      (0:ℤ) ≤ ⌊3840*x⌋ ∧ ⌊3840*x⌋ ≤ 0+3840 := by
    constructor
    · apply Int.floor_nonneg.mpr
      positivity
    · apply Int.floor_le_iff.mpr
      push_cast
      linarith
  have separate : CirclePackingTileOctagons.mutuallySeparated 1536 q := by
    intro i j ne
    have dist := hn i j ne
    unfold CirclePackingConstants.sqDist at dist
    have hx := strict_floor_gap (3840*(p i).1) (3840*(p j).1)
    have hy := strict_floor_gap (3840*(p i).2) (3840*(p j).2)
    have x2 := pow_le_pow_left₀ (abs_nonneg _) hx.le 2
    have y2 := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
    rw [sq_abs] at x2 y2
    have hh : (1536:ℝ)^2 <
        (|(⌊3840*(p i).1⌋:ℝ)-(⌊3840*(p j).1⌋:ℝ)|+1)^2 +
        (|(⌊3840*(p i).2⌋:ℝ)-(⌊3840*(p j).2⌋:ℝ)|+1)^2 := by
      nlinarith only [dist,x2,y2]
    unfold CirclePackingTileOctagons.separated
    dsimp only [q]
    exact_mod_cast hh
  have impossible := translated_quarter_bound q 0 0
    (fun i => bounds (box i).1 (box i).2.1)
    (fun i => bounds (box i).2.2.1 (box i).2.2.2) separate limit
  omega

end CirclePackingQuarterTransport

namespace CirclePackingMaskTables

/-- The low and high truth tables correspond to the two values of a new bit. -/
def join (width lo hi : Nat) := (lo % 2^width) ||| (hi <<< width)

theorem bit_low {x w : Nat} (h : x < w) (lo hi : Nat) :
    (join w lo hi).testBit x = lo.testBit x := by
  simp [join,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,h,Nat.not_le.mpr h]

theorem bit_high (x w lo hi : Nat) :
    (join w lo hi).testBit (w+x) = hi.testBit x := by
  simp [join,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,show ¬ w+x< w by omega]

def supers : (n : Nat) → BitVec n → Nat
  | 0, _ => 1
  | n+1,m =>
      let t := supers n (m.setWidth n)
      join (2^n) (if m.msb then 0 else t) t

def heavy : (n : Nat) → Nat → Nat
  | 0,k => if k=0 then 1 else 0
  | n+1,k => join (2^n) (heavy n k) (heavy n (k-1))

private theorem cons_eq {a b : Bool} {n : Nat} {x y : BitVec n} :
    BitVec.cons a x = BitVec.cons b y ↔ a=b ∧ x=y := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg BitVec.msb h,by simpa using congrArg (BitVec.setWidth n) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem split_vec {n : Nat} (b : BitVec (n+1)) : ∃ x : BitVec n, ∃ a, b = BitVec.cons a x :=
  ⟨b.setWidth n,b.msb,(BitVec.cons_msb_setWidth b).symm⟩

theorem supers_correct {n : Nat} (m b : BitVec n) :
    (supers n m).testBit b.toNat = decide ((b &&& m) = m) := by
  induction n with
  | zero =>
    have h : b=0 := Subsingleton.elim _ _
    have k : m=0 := Subsingleton.elim _ _
    subst b; subst m; decide
  | succ n ih =>
    obtain ⟨u,a,rfl⟩ := split_vec b
    obtain ⟨v,c,rfl⟩ := split_vec m
    cases a <;> cases c <;>
      simp only [supers,BitVec.setWidth_cons,BitVec.msb_cons,BitVec.toNat_cons',
        Bool.toNat_false,Bool.toNat_true,Nat.zero_shiftLeft,Nat.zero_add,
        Nat.one_shiftLeft,ite_true,ite_false,Bool.false_eq_true,BitVec.cons_and_cons,
        Bool.false_and,Bool.true_and,cons_eq] <;>
      simp [bit_low u.isLt,bit_high,ih]

theorem heavy_correct {n : Nat} (k : Nat) (b : BitVec n) :
    (heavy n k).testBit b.toNat = decide (k ≤ b.cpop.toNat) := by
  induction n generalizing k with
  | zero =>
    have hb : b=0 := Subsingleton.elim _ _
    subst b
    cases k <;> simp [heavy]
  | succ n ih =>
    obtain ⟨u,a,rfl⟩ := split_vec b
    cases a
    · simp [heavy,BitVec.toNat_cons',BitVec.toNat_cpop_cons,bit_low u.isLt,ih]
    · simp only [heavy,BitVec.toNat_cons',BitVec.toNat_cpop_cons,Bool.toNat_true,Nat.one_shiftLeft,bit_high,ih]
      have eqv : k-1 ≤ u.cpop.toNat ↔ k ≤ 1+u.cpop.toNat := by omega
      simp only [eqv]

inductive Pattern (n : Nat)
  | atom (m : BitVec n)
  | pair (l r : Pattern n)

def Pattern.misses {n : Nat} : Pattern n → BitVec n → Bool
  | .atom m,b => (b &&& m) != m
  | .pair l r,b => l.misses b && r.misses b

def Pattern.table {n : Nat} : Pattern n → Nat
  | .atom m => supers n m
  | .pair l r => l.table ||| r.table

theorem Pattern.correct {n : Nat} (p : Pattern n) (b : BitVec n) :
    p.table.testBit b.toNat = !(p.misses b) := by
  induction p with
  | atom m => simp [Pattern.table,Pattern.misses,supers_correct,bne,BEq.beq]
  | pair l r hl hr => simp [Pattern.table,Pattern.misses,Nat.testBit_or,hl,hr]

theorem cap_of_tables {n k : Nat} (p : Pattern n) (b : BitVec n) (h : p.misses b = true)
    (test : heavy n k &&& p.table = heavy n k) : b.cpop.toNat < k := by
  have eq := congrArg (fun z : Nat => z.testBit b.toNat) test
  simp only [Nat.testBit_and,Pattern.correct,h,Bool.not_true,Bool.and_false,heavy_correct] at eq
  by_contra failed
  have bad : k ≤ b.cpop.toNat := Nat.le_of_not_gt failed
  simp [bad] at eq

end CirclePackingMaskTables

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace CirclePackingQuarterSmall
def m0 (b : BitVec 16) : Bool := ((((((b &&& 63) != 63) && (((b &&& 111) != 111) && ((b &&& 126) != 126))) && (((b &&& 207) != 207) && (((b &&& 231) != 231) && ((b &&& 243) != 243)))) && ((((b &&& 246) != 246) && (((b &&& 252) != 252) && ((b &&& 478) != 478))) && (((b &&& 855) != 855) && (((b &&& 1005) != 1005) && ((b &&& 1008) != 1008))))) && (((((b &&& 1397) != 1397) && (((b &&& 1623) != 1623) && ((b &&& 1695) != 1695))) && (((b &&& 1710) != 1710) && (((b &&& 1776) != 1776) && ((b &&& 1831) != 1831)))) && ((((b &&& 1875) != 1875) && (((b &&& 1878) != 1878) && ((b &&& 1976) != 1976))) && (((b &&& 2016) != 2016) && (((b &&& 2231) != 2231) && ((b &&& 2794) != 2794))))))
def m1 (b : BitVec 16) : Bool := ((((((b &&& 2940) != 2940) && (((b &&& 3195) != 3195) && ((b &&& 3246) != 3246))) && (((b &&& 3312) != 3312) && (((b &&& 3555) != 3555) && ((b &&& 3662) != 3662)))) && ((((b &&& 3696) != 3696) && (((b &&& 3750) != 3750) && ((b &&& 3756) != 3756))) && (((b &&& 3793) != 3793) && (((b &&& 3888) != 3888) && ((b &&& 3936) != 3936))))) && (((((b &&& 3990) != 3990) && (((b &&& 4032) != 4032) && ((b &&& 4383) != 4383))) && (((b &&& 4403) != 4403) && (((b &&& 4593) != 4593) && ((b &&& 4913) != 4913)))) && ((((b &&& 4914) != 4914) && (((b &&& 4958) != 4958) && ((b &&& 5348) != 5348))) && (((b &&& 5565) != 5565) && (((b &&& 6033) != 6033) && ((b &&& 6513) != 6513))))))
def m2 (b : BitVec 16) : Bool := ((((((b &&& 6551) != 6551) && (((b &&& 7648) != 7648) && ((b &&& 7953) != 7953))) && (((b &&& 8751) != 8751) && (((b &&& 8755) != 8755) && ((b &&& 8806) != 8806)))) && ((((b &&& 8926) != 8926) && (((b &&& 9009) != 9009) && ((b &&& 9010) != 9010))) && (((b &&& 9156) != 9156) && (((b &&& 9295) != 9295) && ((b &&& 9826) != 9826))))) && (((((b &&& 9828) != 9828) && (((b &&& 9916) != 9916) && ((b &&& 10024) != 10024))) && (((b &&& 11219) != 11219) && (((b &&& 11571) != 11571) && ((b &&& 11859) != 11859)))) && ((((b &&& 11869) != 11869) && (((b &&& 12763) != 12763) && ((b &&& 12959) != 12959))) && (((b &&& 13073) != 13073) && (((b &&& 13078) != 13078) && ((b &&& 13090) != 13090))))))
def m3 (b : BitVec 16) : Bool := ((((((b &&& 13157) != 13157) && (((b &&& 13266) != 13266) && ((b &&& 13414) != 13414))) && (((b &&& 13615) != 13615) && (((b &&& 13651) != 13651) && ((b &&& 13680) != 13680)))) && ((((b &&& 13794) != 13794) && (((b &&& 15036) != 15036) && ((b &&& 15477) != 15477))) && (((b &&& 15708) != 15708) && (((b &&& 15716) != 15716) && ((b &&& 15794) != 15794))))) && (((((b &&& 16080) != 16080) && (((b &&& 16128) != 16128) && ((b &&& 16943) != 16943))) && (((b &&& 17487) != 17487) && (((b &&& 17510) != 17510) && ((b &&& 17591) != 17591)))) && ((((b &&& 17612) != 17612) && (((b &&& 18018) != 18018) && ((b &&& 18020) != 18020))) && (((b &&& 18131) != 18131) && (((b &&& 18347) != 18347) && ((b &&& 18348) != 18348))))))
def m4 (b : BitVec 16) : Bool := ((((((b &&& 19404) != 19404) && (((b &&& 19506) != 19506) && ((b &&& 19652) != 19652))) && (((b &&& 19656) != 19656) && (((b &&& 19900) != 19900) && ((b &&& 20033) != 20033)))) && ((((b &&& 21350) != 21350) && (((b &&& 22067) != 22067) && ((b &&& 22352) != 22352))) && (((b &&& 22414) != 22414) && (((b &&& 22467) != 22467) && ((b &&& 23515) != 23515))))) && (((((b &&& 24863) != 24863) && (((b &&& 24883) != 24883) && ((b &&& 25303) != 25303))) && (((b &&& 25790) != 25790) && (((b &&& 25942) != 25942) && ((b &&& 25968) != 25968)))) && ((((b &&& 26146) != 26146) && (((b &&& 26156) != 26156) && ((b &&& 26165) != 26165))) && (((b &&& 26179) != 26179) && (((b &&& 26180) != 26180) && ((b &&& 26314) != 26314))))))
def m5 (b : BitVec 16) : Bool := ((((((b &&& 26767) != 26767) && (((b &&& 26828) != 26828) && ((b &&& 27031) != 27031))) && (((b &&& 27038) != 27038) && (((b &&& 27120) != 27120) && ((b &&& 27302) != 27302)))) && ((((b &&& 27360) != 27360) && (((b &&& 28416) != 28416) && ((b &&& 29162) != 29162))) && (((b &&& 29296) != 29296) && (((b &&& 30000) != 30000) && ((b &&& 30048) != 30048))))) && (((((b &&& 31121) != 31121) && (((b &&& 31126) != 31126) && ((b &&& 31327) != 31327))) && (((b &&& 31432) != 31432) && (((b &&& 31556) != 31556) && ((b &&& 31616) != 31616)))) && ((((b &&& 31933) != 31933) && (((b &&& 32038) != 32038) && ((b &&& 32171) != 32171))) && (((b &&& 32173) != 32173) && (((b &&& 32256) != 32256) && ((b &&& 33394) != 33394))))))
def m6 (b : BitVec 16) : Bool := ((((((b &&& 34959) != 34959) && (((b &&& 35020) != 35020) && ((b &&& 35064) != 35064))) && (((b &&& 35230) != 35230) && (((b &&& 35304) != 35304) && ((b &&& 35547) != 35547)))) && ((((b &&& 35696) != 35696) && (((b &&& 36007) != 36007) && ((b &&& 36036) != 36036))) && (((b &&& 36040) != 36040) && (((b &&& 36504) != 36504) && ((b &&& 36744) != 36744))))) && (((((b &&& 42700) != 42700) && (((b &&& 44134) != 44134) && ((b &&& 44477) != 44477))) && (((b &&& 44567) != 44567) && (((b &&& 44604) != 44604) && ((b &&& 44704) != 44704)))) && ((((b &&& 46526) != 46526) && (((b &&& 46557) != 46557) && ((b &&& 46811) != 46811))) && (((b &&& 46991) != 46991) && (((b &&& 47040) != 47040) && ((b &&& 47549) != 47549))))))
def m7 (b : BitVec 16) : Bool := ((((((b &&& 47711) != 47711) && (((b &&& 47732) != 47732) && ((b &&& 47831) != 47831))) && (((b &&& 47951) != 47951) && (((b &&& 48045) != 48045) && ((b &&& 48075) != 48075)))) && ((((b &&& 48315) != 48315) && (((b &&& 48317) != 48317) && ((b &&& 48403) != 48403))) && (((b &&& 48445) != 48445) && (((b &&& 48446) != 48446) && ((b &&& 48491) != 48491))))) && (((((b &&& 48541) != 48541) && (((b &&& 48552) != 48552) && ((b &&& 48565) != 48565))) && (((b &&& 49766) != 49766) && (((b &&& 50154) != 50154) && ((b &&& 50335) != 50335)))) && ((((b &&& 50643) != 50643) && (((b &&& 51120) != 51120) && ((b &&& 51389) != 51389))) && (((b &&& 51791) != 51791) && (((b &&& 51828) != 51828) && ((b &&& 51884) != 51884))))))
def m8 (b : BitVec 16) : Bool := ((((((b &&& 51936) != 51936) && (((b &&& 52066) != 52066) && ((b &&& 52131) != 52131))) && (((b &&& 52180) != 52180) && (((b &&& 52292) != 52292) && ((b &&& 52330) != 52330)))) && ((((b &&& 52358) != 52358) && (((b &&& 52360) != 52360) && ((b &&& 52404) != 52404))) && (((b &&& 52992) != 52992) && (((b &&& 54235) != 54235) && ((b &&& 54237) != 54237))))) && (((((b &&& 54703) != 54703) && (((b &&& 54718) != 54718) && ((b &&& 54754) != 54754))) && (((b &&& 54973) != 54973) && (((b &&& 55771) != 55771) && ((b &&& 55995) != 55995)))) && ((((b &&& 56023) != 56023) && (((b &&& 56145) != 56145) && ((b &&& 56173) != 56173))) && (((b &&& 56204) != 56204) && (((b &&& 56219) != 56219) && ((b &&& 56263) != 56263))))))
def m9 (b : BitVec 16) : Bool := ((((((b &&& 56267) != 56267) && (((b &&& 56282) != 56282) && ((b &&& 56623) != 56623))) && (((b &&& 56637) != 56637) && (((b &&& 56667) != 56667) && ((b &&& 56863) != 56863)))) && ((((b &&& 56880) != 56880) && (((b &&& 58331) != 58331) && ((b &&& 58592) != 58592))) && (((b &&& 58673) != 58673) && (((b &&& 58799) != 58799) && ((b &&& 59136) != 59136))))) && (((((b &&& 59509) != 59509) && (((b &&& 59798) != 59798) && ((b &&& 59800) != 59800))) && (((b &&& 60000) != 60000) && (((b &&& 60096) != 60096) && ((b &&& 60230) != 60230)))) && ((((b &&& 60251) != 60251) && (((b &&& 60253) != 60253) && ((b &&& 60688) != 60688))) && (((b &&& 60706) != 60706) && (((b &&& 61713) != 61713) && ((b &&& 61718) != 61718))))))
def m10 (b : BitVec 16) : Bool := ((((((b &&& 61871) != 61871) && (((b &&& 61933) != 61933) && ((b &&& 61986) != 61986))) && (((b &&& 61988) != 61988) && (((b &&& 62035) != 62035) && ((b &&& 62173) != 62173)))) && ((((b &&& 62208) != 62208) && (((b &&& 62530) != 62530) && ((b &&& 62532) != 62532))) && (((b &&& 62636) != 62636) && (((b &&& 62651) != 62651) && ((b &&& 62863) != 62863))))) && (((((b &&& 62887) != 62887) && (((b &&& 62891) != 62891) && ((b &&& 62976) != 62976))) && (((b &&& 63583) != 63583) && (((b &&& 63611) != 63611) && ((b &&& 63622) != 63622)))) && ((((b &&& 63624) != 63624) && (((b &&& 63779) != 63779) && ((b &&& 63820) != 63820))) && (((b &&& 63840) != 63840) && (((b &&& 64031) != 64031) && ((b &&& 64093) != 64093))))))
def m11 (b : BitVec 16) : Bool := (((b &&& 64094) != 64094) && ((b &&& 64512) != 64512))
def misses (b : BitVec 16) : Bool := (((m0 b && (m1 b && m2 b)) && (m3 b && (m4 b && m5 b))) && ((m6 b && (m7 b && m8 b)) && (m9 b && (m10 b && m11 b))))
private def p0 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 63) (.pair (.atom 111) (.atom 126))) (.pair (.atom 207) (.pair (.atom 231) (.atom 243)))) (.pair (.pair (.atom 246) (.pair (.atom 252) (.atom 478))) (.pair (.atom 855) (.pair (.atom 1005) (.atom 1008))))) (.pair (.pair (.pair (.atom 1397) (.pair (.atom 1623) (.atom 1695))) (.pair (.atom 1710) (.pair (.atom 1776) (.atom 1831)))) (.pair (.pair (.atom 1875) (.pair (.atom 1878) (.atom 1976))) (.pair (.atom 2016) (.pair (.atom 2231) (.atom 2794))))))
private def p1 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 2940) (.pair (.atom 3195) (.atom 3246))) (.pair (.atom 3312) (.pair (.atom 3555) (.atom 3662)))) (.pair (.pair (.atom 3696) (.pair (.atom 3750) (.atom 3756))) (.pair (.atom 3793) (.pair (.atom 3888) (.atom 3936))))) (.pair (.pair (.pair (.atom 3990) (.pair (.atom 4032) (.atom 4383))) (.pair (.atom 4403) (.pair (.atom 4593) (.atom 4913)))) (.pair (.pair (.atom 4914) (.pair (.atom 4958) (.atom 5348))) (.pair (.atom 5565) (.pair (.atom 6033) (.atom 6513))))))
private def p2 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 6551) (.pair (.atom 7648) (.atom 7953))) (.pair (.atom 8751) (.pair (.atom 8755) (.atom 8806)))) (.pair (.pair (.atom 8926) (.pair (.atom 9009) (.atom 9010))) (.pair (.atom 9156) (.pair (.atom 9295) (.atom 9826))))) (.pair (.pair (.pair (.atom 9828) (.pair (.atom 9916) (.atom 10024))) (.pair (.atom 11219) (.pair (.atom 11571) (.atom 11859)))) (.pair (.pair (.atom 11869) (.pair (.atom 12763) (.atom 12959))) (.pair (.atom 13073) (.pair (.atom 13078) (.atom 13090))))))
private def p3 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 13157) (.pair (.atom 13266) (.atom 13414))) (.pair (.atom 13615) (.pair (.atom 13651) (.atom 13680)))) (.pair (.pair (.atom 13794) (.pair (.atom 15036) (.atom 15477))) (.pair (.atom 15708) (.pair (.atom 15716) (.atom 15794))))) (.pair (.pair (.pair (.atom 16080) (.pair (.atom 16128) (.atom 16943))) (.pair (.atom 17487) (.pair (.atom 17510) (.atom 17591)))) (.pair (.pair (.atom 17612) (.pair (.atom 18018) (.atom 18020))) (.pair (.atom 18131) (.pair (.atom 18347) (.atom 18348))))))
private def p4 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 19404) (.pair (.atom 19506) (.atom 19652))) (.pair (.atom 19656) (.pair (.atom 19900) (.atom 20033)))) (.pair (.pair (.atom 21350) (.pair (.atom 22067) (.atom 22352))) (.pair (.atom 22414) (.pair (.atom 22467) (.atom 23515))))) (.pair (.pair (.pair (.atom 24863) (.pair (.atom 24883) (.atom 25303))) (.pair (.atom 25790) (.pair (.atom 25942) (.atom 25968)))) (.pair (.pair (.atom 26146) (.pair (.atom 26156) (.atom 26165))) (.pair (.atom 26179) (.pair (.atom 26180) (.atom 26314))))))
private def p5 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 26767) (.pair (.atom 26828) (.atom 27031))) (.pair (.atom 27038) (.pair (.atom 27120) (.atom 27302)))) (.pair (.pair (.atom 27360) (.pair (.atom 28416) (.atom 29162))) (.pair (.atom 29296) (.pair (.atom 30000) (.atom 30048))))) (.pair (.pair (.pair (.atom 31121) (.pair (.atom 31126) (.atom 31327))) (.pair (.atom 31432) (.pair (.atom 31556) (.atom 31616)))) (.pair (.pair (.atom 31933) (.pair (.atom 32038) (.atom 32171))) (.pair (.atom 32173) (.pair (.atom 32256) (.atom 33394))))))
private def p6 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 34959) (.pair (.atom 35020) (.atom 35064))) (.pair (.atom 35230) (.pair (.atom 35304) (.atom 35547)))) (.pair (.pair (.atom 35696) (.pair (.atom 36007) (.atom 36036))) (.pair (.atom 36040) (.pair (.atom 36504) (.atom 36744))))) (.pair (.pair (.pair (.atom 42700) (.pair (.atom 44134) (.atom 44477))) (.pair (.atom 44567) (.pair (.atom 44604) (.atom 44704)))) (.pair (.pair (.atom 46526) (.pair (.atom 46557) (.atom 46811))) (.pair (.atom 46991) (.pair (.atom 47040) (.atom 47549))))))
private def p7 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 47711) (.pair (.atom 47732) (.atom 47831))) (.pair (.atom 47951) (.pair (.atom 48045) (.atom 48075)))) (.pair (.pair (.atom 48315) (.pair (.atom 48317) (.atom 48403))) (.pair (.atom 48445) (.pair (.atom 48446) (.atom 48491))))) (.pair (.pair (.pair (.atom 48541) (.pair (.atom 48552) (.atom 48565))) (.pair (.atom 49766) (.pair (.atom 50154) (.atom 50335)))) (.pair (.pair (.atom 50643) (.pair (.atom 51120) (.atom 51389))) (.pair (.atom 51791) (.pair (.atom 51828) (.atom 51884))))))
private def p8 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 51936) (.pair (.atom 52066) (.atom 52131))) (.pair (.atom 52180) (.pair (.atom 52292) (.atom 52330)))) (.pair (.pair (.atom 52358) (.pair (.atom 52360) (.atom 52404))) (.pair (.atom 52992) (.pair (.atom 54235) (.atom 54237))))) (.pair (.pair (.pair (.atom 54703) (.pair (.atom 54718) (.atom 54754))) (.pair (.atom 54973) (.pair (.atom 55771) (.atom 55995)))) (.pair (.pair (.atom 56023) (.pair (.atom 56145) (.atom 56173))) (.pair (.atom 56204) (.pair (.atom 56219) (.atom 56263))))))
private def p9 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 56267) (.pair (.atom 56282) (.atom 56623))) (.pair (.atom 56637) (.pair (.atom 56667) (.atom 56863)))) (.pair (.pair (.atom 56880) (.pair (.atom 58331) (.atom 58592))) (.pair (.atom 58673) (.pair (.atom 58799) (.atom 59136))))) (.pair (.pair (.pair (.atom 59509) (.pair (.atom 59798) (.atom 59800))) (.pair (.atom 60000) (.pair (.atom 60096) (.atom 60230)))) (.pair (.pair (.atom 60251) (.pair (.atom 60253) (.atom 60688))) (.pair (.atom 60706) (.pair (.atom 61713) (.atom 61718))))))
private def p10 : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair (.pair (.atom 61871) (.pair (.atom 61933) (.atom 61986))) (.pair (.atom 61988) (.pair (.atom 62035) (.atom 62173)))) (.pair (.pair (.atom 62208) (.pair (.atom 62530) (.atom 62532))) (.pair (.atom 62636) (.pair (.atom 62651) (.atom 62863))))) (.pair (.pair (.pair (.atom 62887) (.pair (.atom 62891) (.atom 62976))) (.pair (.atom 63583) (.pair (.atom 63611) (.atom 63622)))) (.pair (.pair (.atom 63624) (.pair (.atom 63779) (.atom 63820))) (.pair (.atom 63840) (.pair (.atom 64031) (.atom 64093))))))
private def p11 : CirclePackingMaskTables.Pattern 16 := (.pair (.atom 64094) (.atom 64512))
private def exclusions : CirclePackingMaskTables.Pattern 16 := (.pair (.pair (.pair p0 (.pair p1 p2)) (.pair p3 (.pair p4 p5))) (.pair (.pair p6 (.pair p7 p8)) (.pair p9 (.pair p10 p11))))
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem complete :
    CirclePackingMaskTables.heavy 16 11 &&& exclusions.table = CirclePackingMaskTables.heavy 16 11 := by
  decide +kernel

theorem count_bound (b : BitVec 16) (h : misses b = true) : b.cpop ≤ 10 := by
  have miss : exclusions.misses b = true := h
  have cap := CirclePackingMaskTables.cap_of_tables exclusions b miss complete
  change b.cpop.toNat ≤ 10
  omega
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace CirclePackingQuarterSmall
private theorem aggregate (b : BitVec 16) (h : Realizes b) : b.cpop ≤ 10 := by
  obtain ⟨⟨⟨⟨⟨h63,⟨h111,h126⟩⟩,⟨h207,⟨h231,h243⟩⟩⟩,⟨⟨h246,⟨h252,h1008⟩⟩,⟨⟨h1776,h2016⟩,⟨h3312,h3696⟩⟩⟩⟩,⟨⟨⟨h3888,⟨h3936,h4032⟩⟩,⟨⟨h4403,h4913⟩,⟨h4914,h5348⟩⟩⟩,⟨⟨h8755,⟨h8806,h9009⟩⟩,⟨⟨h9010,h9156⟩,⟨h9826,h9828⟩⟩⟩⟩⟩,⟨⟨⟨⟨h10024,⟨h13073,h13090⟩⟩,⟨h16128,⟨h17510,h17612⟩⟩⟩,⟨⟨h18018,⟨h18020,h19506⟩⟩,⟨⟨h19652,h19656⟩,⟨h20033,h26146⟩⟩⟩⟩,⟨⟨⟨h26180,⟨h28416,h32256⟩⟩,⟨⟨h33394,h35020⟩,⟨h36036,h36040⟩⟩⟩,⟨⟨h52292,⟨h52360,h52992⟩⟩,⟨⟨h59136,h62208⟩,⟨h62976,h64512⟩⟩⟩⟩⟩⟩ := CirclePackingConstants.quarter_mesh_six_cell_obstructions b h
  obtain ⟨⟨⟨⟨⟨h478,⟨h855,h1397⟩⟩,⟨⟨h1623,h1710⟩,⟨h1831,h1875⟩⟩⟩,⟨⟨⟨h1878,h1976⟩,⟨h2231,h2794⟩⟩,⟨⟨h3246,h3662⟩,⟨h3750,h3756⟩⟩⟩⟩,⟨⟨⟨h3793,⟨h4383,h4593⟩⟩,⟨⟨h6033,h6513⟩,⟨h7648,h7953⟩⟩⟩,⟨⟨⟨h8751,h9295⟩,⟨h13078,h13414⟩⟩,⟨⟨h13680,h16943⟩,⟨h17487,h22352⟩⟩⟩⟩⟩,⟨⟨⟨⟨h24883,⟨h25968,h26156⟩⟩,⟨⟨h26179,h26828⟩,⟨h27360,h29296⟩⟩⟩,⟨⟨⟨h30000,h30048⟩,⟨h31616,h34959⟩⟩,⟨⟨h35064,h35304⟩,⟨h35696,h36504⟩⟩⟩⟩,⟨⟨⟨h36744,⟨h44704,h49766⟩⟩,⟨⟨h51936,h52358⟩,⟨h58592,h60000⟩⟩⟩,⟨⟨⟨h60096,h60688⟩,⟨h61713,h61986⟩⟩,⟨⟨h61988,h62530⟩,⟨h62532,h63624⟩⟩⟩⟩⟩⟩ := CirclePackingConstants.quarter_mesh_seven_cell_obstructions b h
  obtain ⟨⟨⟨⟨⟨h1005,⟨h1695,h2940⟩⟩,⟨h3195,⟨h3555,h3990⟩⟩⟩,⟨⟨h4958,⟨h6551,h8926⟩⟩,⟨⟨h9916,h11571⟩,⟨h11859,h13157⟩⟩⟩⟩,⟨⟨⟨h13266,⟨h13651,h13794⟩⟩,⟨h15716,⟨h16080,h17591⟩⟩⟩,⟨⟨h18131,⟨h18348,h19404⟩⟩,⟨⟨h21350,h22067⟩,⟨h24863,h25942⟩⟩⟩⟩⟩,⟨⟨⟨⟨h26165,⟨h26314,h26767⟩⟩,⟨h27120,⟨h27302,h31121⟩⟩⟩,⟨⟨h31432,⟨h31556,h35230⟩⟩,⟨⟨h36007,h42700⟩,⟨h44134,h47040⟩⟩⟩⟩,⟨⟨⟨h51120,⟨h51828,h51884⟩⟩,⟨h52066,⟨h52330,h52404⟩⟩⟩,⟨⟨h56880,⟨h58673,h59800⟩⟩,⟨⟨h60706,h61718⟩,⟨h63622,h63840⟩⟩⟩⟩⟩⟩ := CirclePackingConstants.quarter_mesh_eight_cell_obstructions b h
  obtain ⟨⟨⟨⟨⟨h5565,h11219⟩,⟨h11869,⟨h12763,h12959⟩⟩⟩,⟨⟨h13615,⟨h15036,h15477⟩⟩,⟨h15708,⟨h15794,h18347⟩⟩⟩⟩,⟨⟨⟨h19900,h22414⟩,⟨h22467,⟨h25303,h25790⟩⟩⟩,⟨⟨h27031,⟨h27038,h29162⟩⟩,⟨h31126,⟨h32038,h35547⟩⟩⟩⟩⟩,⟨⟨⟨⟨h44567,h44604⟩,⟨h47732,⟨h48403,h48552⟩⟩⟩,⟨⟨h50154,⟨h50335,h50643⟩⟩,⟨h51389,⟨h51791,h52131⟩⟩⟩⟩,⟨⟨⟨h52180,h54754⟩,⟨h56145,⟨h56204,h59509⟩⟩⟩,⟨⟨h59798,⟨h60230,h62035⟩⟩,⟨h62636,⟨h63779,h63820⟩⟩⟩⟩⟩⟩ := CirclePackingConstants.quarter_mesh_nine_cell_obstructions b h
  obtain ⟨⟨⟨⟨⟨h23515,⟨h31327,h31933⟩⟩,⟨⟨h32171,h32173⟩,⟨h44477,h46526⟩⟩⟩,⟨⟨h46557,⟨h46811,h46991⟩⟩,⟨⟨h47549,h47711⟩,⟨h47831,h47951⟩⟩⟩⟩,⟨⟨⟨h48045,⟨h48075,h48315⟩⟩,⟨⟨h48317,h48445⟩,⟨h48446,h48491⟩⟩⟩,⟨⟨h48541,⟨h48565,h54235⟩⟩,⟨⟨h54237,h54703⟩,⟨h54718,h54973⟩⟩⟩⟩⟩,⟨⟨⟨⟨h55771,⟨h55995,h56023⟩⟩,⟨⟨h56173,h56219⟩,⟨h56263,h56267⟩⟩⟩,⟨⟨h56282,⟨h56623,h56637⟩⟩,⟨⟨h56667,h56863⟩,⟨h58331,h58799⟩⟩⟩⟩,⟨⟨⟨h60251,⟨h60253,h61871⟩⟩,⟨⟨h61933,h62173⟩,⟨h62651,h62863⟩⟩⟩,⟨⟨h62887,⟨h62891,h63583⟩⟩,⟨⟨h63611,h64031⟩,⟨h64093,h64094⟩⟩⟩⟩⟩⟩ := CirclePackingConstants.quarter_mesh_eleven_cell_obstructions b h
  have good0 : m0 b = true := by
    simp [m0]
    exact ⟨⟨⟨⟨h63,⟨h111,h126⟩⟩,⟨h207,⟨h231,h243⟩⟩⟩,⟨⟨h246,⟨h252,h478⟩⟩,⟨h855,⟨h1005,h1008⟩⟩⟩⟩,⟨⟨⟨h1397,⟨h1623,h1695⟩⟩,⟨h1710,⟨h1776,h1831⟩⟩⟩,⟨⟨h1875,⟨h1878,h1976⟩⟩,⟨h2016,⟨h2231,h2794⟩⟩⟩⟩⟩
  have good1 : m1 b = true := by
    simp [m1]
    exact ⟨⟨⟨⟨h2940,⟨h3195,h3246⟩⟩,⟨h3312,⟨h3555,h3662⟩⟩⟩,⟨⟨h3696,⟨h3750,h3756⟩⟩,⟨h3793,⟨h3888,h3936⟩⟩⟩⟩,⟨⟨⟨h3990,⟨h4032,h4383⟩⟩,⟨h4403,⟨h4593,h4913⟩⟩⟩,⟨⟨h4914,⟨h4958,h5348⟩⟩,⟨h5565,⟨h6033,h6513⟩⟩⟩⟩⟩
  have good2 : m2 b = true := by
    simp [m2]
    exact ⟨⟨⟨⟨h6551,⟨h7648,h7953⟩⟩,⟨h8751,⟨h8755,h8806⟩⟩⟩,⟨⟨h8926,⟨h9009,h9010⟩⟩,⟨h9156,⟨h9295,h9826⟩⟩⟩⟩,⟨⟨⟨h9828,⟨h9916,h10024⟩⟩,⟨h11219,⟨h11571,h11859⟩⟩⟩,⟨⟨h11869,⟨h12763,h12959⟩⟩,⟨h13073,⟨h13078,h13090⟩⟩⟩⟩⟩
  have good3 : m3 b = true := by
    simp [m3]
    exact ⟨⟨⟨⟨h13157,⟨h13266,h13414⟩⟩,⟨h13615,⟨h13651,h13680⟩⟩⟩,⟨⟨h13794,⟨h15036,h15477⟩⟩,⟨h15708,⟨h15716,h15794⟩⟩⟩⟩,⟨⟨⟨h16080,⟨h16128,h16943⟩⟩,⟨h17487,⟨h17510,h17591⟩⟩⟩,⟨⟨h17612,⟨h18018,h18020⟩⟩,⟨h18131,⟨h18347,h18348⟩⟩⟩⟩⟩
  have good4 : m4 b = true := by
    simp [m4]
    exact ⟨⟨⟨⟨h19404,⟨h19506,h19652⟩⟩,⟨h19656,⟨h19900,h20033⟩⟩⟩,⟨⟨h21350,⟨h22067,h22352⟩⟩,⟨h22414,⟨h22467,h23515⟩⟩⟩⟩,⟨⟨⟨h24863,⟨h24883,h25303⟩⟩,⟨h25790,⟨h25942,h25968⟩⟩⟩,⟨⟨h26146,⟨h26156,h26165⟩⟩,⟨h26179,⟨h26180,h26314⟩⟩⟩⟩⟩
  have good5 : m5 b = true := by
    simp [m5]
    exact ⟨⟨⟨⟨h26767,⟨h26828,h27031⟩⟩,⟨h27038,⟨h27120,h27302⟩⟩⟩,⟨⟨h27360,⟨h28416,h29162⟩⟩,⟨h29296,⟨h30000,h30048⟩⟩⟩⟩,⟨⟨⟨h31121,⟨h31126,h31327⟩⟩,⟨h31432,⟨h31556,h31616⟩⟩⟩,⟨⟨h31933,⟨h32038,h32171⟩⟩,⟨h32173,⟨h32256,h33394⟩⟩⟩⟩⟩
  have good6 : m6 b = true := by
    simp [m6]
    exact ⟨⟨⟨⟨h34959,⟨h35020,h35064⟩⟩,⟨h35230,⟨h35304,h35547⟩⟩⟩,⟨⟨h35696,⟨h36007,h36036⟩⟩,⟨h36040,⟨h36504,h36744⟩⟩⟩⟩,⟨⟨⟨h42700,⟨h44134,h44477⟩⟩,⟨h44567,⟨h44604,h44704⟩⟩⟩,⟨⟨h46526,⟨h46557,h46811⟩⟩,⟨h46991,⟨h47040,h47549⟩⟩⟩⟩⟩
  have good7 : m7 b = true := by
    simp [m7]
    exact ⟨⟨⟨⟨h47711,⟨h47732,h47831⟩⟩,⟨h47951,⟨h48045,h48075⟩⟩⟩,⟨⟨h48315,⟨h48317,h48403⟩⟩,⟨h48445,⟨h48446,h48491⟩⟩⟩⟩,⟨⟨⟨h48541,⟨h48552,h48565⟩⟩,⟨h49766,⟨h50154,h50335⟩⟩⟩,⟨⟨h50643,⟨h51120,h51389⟩⟩,⟨h51791,⟨h51828,h51884⟩⟩⟩⟩⟩
  have good8 : m8 b = true := by
    simp [m8]
    exact ⟨⟨⟨⟨h51936,⟨h52066,h52131⟩⟩,⟨h52180,⟨h52292,h52330⟩⟩⟩,⟨⟨h52358,⟨h52360,h52404⟩⟩,⟨h52992,⟨h54235,h54237⟩⟩⟩⟩,⟨⟨⟨h54703,⟨h54718,h54754⟩⟩,⟨h54973,⟨h55771,h55995⟩⟩⟩,⟨⟨h56023,⟨h56145,h56173⟩⟩,⟨h56204,⟨h56219,h56263⟩⟩⟩⟩⟩
  have good9 : m9 b = true := by
    simp [m9]
    exact ⟨⟨⟨⟨h56267,⟨h56282,h56623⟩⟩,⟨h56637,⟨h56667,h56863⟩⟩⟩,⟨⟨h56880,⟨h58331,h58592⟩⟩,⟨h58673,⟨h58799,h59136⟩⟩⟩⟩,⟨⟨⟨h59509,⟨h59798,h59800⟩⟩,⟨h60000,⟨h60096,h60230⟩⟩⟩,⟨⟨h60251,⟨h60253,h60688⟩⟩,⟨h60706,⟨h61713,h61718⟩⟩⟩⟩⟩
  have good10 : m10 b = true := by
    simp [m10]
    exact ⟨⟨⟨⟨h61871,⟨h61933,h61986⟩⟩,⟨h61988,⟨h62035,h62173⟩⟩⟩,⟨⟨h62208,⟨h62530,h62532⟩⟩,⟨h62636,⟨h62651,h62863⟩⟩⟩⟩,⟨⟨⟨h62887,⟨h62891,h62976⟩⟩,⟨h63583,⟨h63611,h63622⟩⟩⟩,⟨⟨h63624,⟨h63779,h63820⟩⟩,⟨h63840,⟨h64031,h64093⟩⟩⟩⟩⟩
  have good11 : m11 b = true := by
    simp [m11]
    exact ⟨h64094,h64512⟩
  apply count_bound
  simp only [misses, Bool.and_eq_true]
  exact ⟨⟨⟨good0,⟨good1,good2⟩⟩,⟨good3,⟨good4,good5⟩⟩⟩,⟨⟨good6,⟨good7,good8⟩⟩,⟨good9,⟨good10,good11⟩⟩⟩⟩
end CirclePackingQuarterSmall
theorem solution (p : Fin 11 → CirclePackingConstants.Point)
    (box : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ CirclePackingConstants.sqDist (p i) (p j) ≤ 4/25 :=
  eleven_close_from_quarter_capacity CirclePackingQuarterSmall.aggregate p box


