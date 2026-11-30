-- Prove2me | solution 1 for CirclePackingConstants.quarter_mesh_six_cell_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:07:18.722125+00:00
-- url     : https://prove2.me/submissions/e476f198-d2a3-4712-a903-2133a727e3d5

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Data.Int.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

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
namespace CirclePackingSignedBounds
open CirclePackingTileOctagons CirclePackingTileIntervals

def Upper (p : Point) (u : Direction) (b : ℤ) := u.atPoint p ≤ b

theorem combine {p : Point} {u v : Direction} {l r : ℤ} (t : Direction) (k z : ℤ)
    (left : Upper p u l) (right : Upper p v r)
    (valid : 0< k ∧ k*t.coeff.1=u.coeff.1+v.coeff.1 ∧
      k*t.coeff.2=u.coeff.2+v.coeff.2 ∧ l+r< k*(z+1)) : Upper p t z := by
  obtain ⟨positive,hx,hy,hbound⟩ := valid
  have he : k*t.atPoint p=u.atPoint p+v.atPoint p := by
    rw [Direction.linear t,Direction.linear u,Direction.linear v]
    linear_combination p.1*hx + p.2*hy
  unfold Upper at *
  by_contra! hn
  have hmul : k*(z+1)≤ k*t.atPoint p := mul_le_mul_of_nonneg_left (by omega) positive.le
  omega

theorem order {p q : Point} (a : Axis) (g : ℤ) {u v pl pu ql qu : ℤ}
    (hd : separated 1536 p q)
    (wrongP : Upper p (.pos a) u) (wrongQ : Upper q (.neg a) v)
    (pupp : Upper p (.pos a.other) pu) (plow : Upper p (.neg a.other) pl)
    (qupp : Upper q (.pos a.other) qu) (qlow : Upper q (.neg a.other) ql)
    (valid : 0< g ∧ u+v< g ∧ (g-1+a.slack)^2+(max (pu+ql) (qu+pl)+a.slack)^2 ≤ a.slack*1536^2) :
    g ≤ a.atPoint q-a.atPoint p := by
  obtain ⟨hg,hwrong,hsq⟩ := valid
  simp only [Upper,Direction.atPoint] at wrongP wrongQ pupp plow qupp qlow
  have habs : |a.other.atPoint p-a.other.atPoint q|≤ max (pu+ql) (qu+pl) := by
    apply abs_le.mpr
    omega
  have he : 0≤ a.slack := by cases a <;> decide
  have cut := projection_gap he habs (separated_projection hd a) hg hsq
  rcases le_total (a.atPoint p) (a.atPoint q) with h | h
  · rw [abs_of_nonpos (by omega)] at cut
    omega
  · rw [abs_of_nonneg (by omega)] at cut
    omega

theorem left_bound {p q : Point} {a : Axis} {g b : ℤ} (h : g≤ a.atPoint q-a.atPoint p)
    (hq : Upper q (.pos a) b) : Upper p (.pos a) (b-g) := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem right_bound {p q : Point} {a : Axis} {g b : ℤ} (h : g≤ a.atPoint q-a.atPoint p)
    (hp : Upper p (.neg a) b) : Upper q (.neg a) (b-g) := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem contradiction {p : Point} {a : Axis} {l u : ℤ}
    (hi : Upper p (.pos a) u) (lo : Upper p (.neg a) l) (bad : u+l<0) : False := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem alternatives (p : Point) (a : Axis) (t : ℤ) :
    Upper p (.pos a) t ∨ Upper p (.neg a) (-(t+1)) := by
  simp only [Upper,Direction.atPoint]
  omega

end CirclePackingSignedBounds

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingSignedBounds CirclePackingTileOctagons

inductive Fact (n : ℕ) where
  | bound (i : Fin n) (u : Direction) (z : ℤ)
  | gap (i j : Fin n) (a : Axis) (g : ℤ)
  | impossible
  deriving DecidableEq, Inhabited

def Fact.Holds {n : ℕ} (p : Fin n → Point) : Fact n → Prop
  | .bound i u z => Upper (p i) u z
  | .gap i j a g => g ≤ a.atPoint (p j)-a.atPoint (p i)
  | .impossible => False

inductive Rule (n : ℕ) where
  | base (i : Fin n) (u : Direction)
  | given (f : Fact n)
  | linear (i : Fin n) (t l r : Direction) (k z L R : ℤ)
  | sep (i j : Fin n) (a : Axis) (g u v pu pl qu ql : ℤ)
  | upper (i j : Fin n) (a : Axis) (g b : ℤ)
  | lower (i j : Fin n) (a : Axis) (g b : ℤ)
  | close (i : Fin n) (a : Axis) (u l : ℤ)

def Rule.conclusion {n : ℕ} (s : Vector Box n) : Rule n → Fact n
  | .base i u => .bound i u (s[i.val].upper u)
  | .given f => f
  | .linear i t _ _ _ z _ _ => .bound i t z
  | .sep i j a g .. => .gap i j a g
  | .upper i _ a g b => .bound i (.pos a) (b-g)
  | .lower _ j a g b => .bound j (.neg a) (b-g)
  | .close .. => .impossible

def Rule.premises {n : ℕ} : Rule n → List (Fact n)
  | .base .. | .given .. => []
  | .linear i _ l r _ _ L R => [.bound i l L,.bound i r R]
  | .sep i j a _ u v pu pl qu ql => [.bound i (.pos a) u,.bound j (.neg a) v,
      .bound i (.pos a.other) pu,.bound i (.neg a.other) pl,
      .bound j (.pos a.other) qu,.bound j (.neg a.other) ql]
  | .upper i j a g b => [.gap i j a g,.bound j (.pos a) b]
  | .lower i j a g b => [.gap i j a g,.bound i (.neg a) b]
  | .close i a u l => [.bound i (.pos a) u,.bound i (.neg a) l]

def Rule.valid {n : ℕ} (h : List (Fact n)) : Rule n → Bool
  | .base .. | .upper .. | .lower .. => true
  | .given f => decide (f ∈ h)
  | .linear _ t l r k z L R => decide (0< k ∧ k*t.coeff.1=l.coeff.1+r.coeff.1 ∧
      k*t.coeff.2=l.coeff.2+r.coeff.2 ∧ L+R< k*(z+1))
  | .sep i j a g u v pu pl qu ql => decide (i≠j ∧ 0< g ∧ u+v< g ∧
      (g-1+a.slack)^2+(max (pu+ql) (qu+pl)+a.slack)^2 ≤ a.slack*1536^2)
  | .close _ _ u l => decide (u+l<0)

theorem Rule.sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    (r : Rule n) (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (v : r.valid extra=true)
    (given : ∀ f ∈ r.premises, f.Holds p) : (r.conclusion s).Holds p := by
  cases r with
  | base i u => exact hs i u
  | given f => exact he _ (of_decide_eq_true v)
  | linear i t l r k z L R =>
    apply combine t k z (l:=L) (r:=R) (u:=l) (v:=r)
    · exact given (.bound i l L) (by simp [premises])
    · exact given (.bound i r R) (by simp [premises])
    · exact of_decide_eq_true v
  | sep i j a g u w pu pl qu ql =>
    obtain ⟨hne,hnum⟩ := of_decide_eq_true v
    apply order a g (hd i j hne) (u:=u) (v:=w) (pu:=pu) (pl:=pl) (qu:=qu) (ql:=ql)
    · exact given (.bound i (.pos a) u) (by simp [premises])
    · exact given (.bound j (.neg a) w) (by simp [premises])
    · exact given (.bound i (.pos a.other) pu) (by simp [premises])
    · exact given (.bound i (.neg a.other) pl) (by simp [premises])
    · exact given (.bound j (.pos a.other) qu) (by simp [premises])
    · exact given (.bound j (.neg a.other) ql) (by simp [premises])
    · exact hnum
  | upper i j a g b =>
    apply left_bound (p:=p i) (q:=p j) (a:=a) (b:=b) (g:=g)
    · exact given (.gap i j a g) (by simp [premises])
    · exact given (.bound j (.pos a) b) (by simp [premises])
  | lower i j a g b =>
    apply right_bound (p:=p i) (q:=p j) (a:=a) (b:=b) (g:=g)
    · exact given (.gap i j a g) (by simp [premises])
    · exact given (.bound i (.neg a) b) (by simp [premises])
  | close i a u l =>
    apply CirclePackingSignedBounds.contradiction (p:=p i) (a:=a) (l:=l) (u:=u)
    · exact given (.bound i (.pos a) u) (by simp [premises])
    · exact given (.bound i (.neg a) l) (by simp [premises])
    · exact of_decide_eq_true v

structure Entry (n : ℕ) where
  rule : Rule n
  refs : List ℕ

def references {n : ℕ} (s : Vector Box n) (ops : Array (Entry n)) (limit : ℕ) :
    List ℕ → List (Fact n) → Bool
  | [],[] => true
  | j::js,f::fs => match ops[j]? with
    | none => false
    | some pre => decide (j< limit) && decide (pre.rule.conclusion s=f) && references s ops limit js fs
  | _,_ => false

theorem references_sound {n : ℕ} {s : Vector Box n} {p : Fin n → Point}
    {ops : Array (Entry n)} {lim : ℕ} (prev : ∀ j < lim, ∀ e, ops[j]?=some e → (e.rule.conclusion s).Holds p)
    {js : List ℕ} {fs : List (Fact n)} (h : references s ops lim js fs = true) :
    ∀ f ∈ fs, f.Holds p := by
  induction js generalizing fs with
  | nil => cases fs <;> simp_all [references]
  | cons j js ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      cases hr : ops[j]? with
      | none => simp [references,hr] at h
      | some e =>
        simp only [references,hr,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with ⟨⟨hj,he⟩,ht⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          rw [←he]
          exact prev j hj e hr
        · exact ih ht _ tail

def accepted {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (ops : Array (Entry n)) (i : ℕ) :=
  match ops[i]? with
  | none => false
  | some e => e.rule.valid extra && references s ops i e.refs e.rule.premises

def verifies {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (ops : Array (Entry n)) (last : ℕ) :=
  (List.range ops.size).all (accepted s extra ops) &&
  match ops[last]? with
  | some e => decide (e.rule.conclusion s = .impossible)
  | none => false

theorem verifies_sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    {ops : Array (Entry n)} {last : ℕ} (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (h : verifies s extra ops last=true) : False := by
  unfold verifies at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨checks,finalCheck⟩ := h
  have sound (i : ℕ) : ∀ e, ops[i]?=some e → (e.rule.conclusion s).Holds p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro e hit
      have ib : i< ops.size := (Array.getElem?_eq_some_iff.mp hit).choose
      have entry := List.all_eq_true.mp checks i (List.mem_range.mpr ib)
      simp only [accepted,hit,Bool.and_eq_true] at entry
      exact e.rule.sound hs hd he entry.1 (references_sound ih entry.2)
  cases hit : ops[last]? with
  | none => simp [hit] at finalCheck
  | some e =>
    simp only [hit,decide_eq_true_eq] at finalCheck
    have valid := sound last e hit
    rw [finalCheck] at valid
    exact valid

end CirclePackingDeductionTable

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingTileOctagons

private def field (v pos bits : ℕ) := (v >>> pos) &&& ((1 <<< bits)-1)
private def ax (v : ℕ) : Axis := match v with | 0=>.x | 1=>.y | 2=>.sum | _=>.diff
private def dir (v : ℕ) : Direction :=
  if (v &&& 1)==0 then .pos (ax (v >>> 1)) else .neg (ax (v >>> 1))
private def signed (v : ℕ) : ℤ :=
  if (v &&& 1)==0 then (v >>> 1 : ℕ) else -((v >>> 1 : ℕ):ℤ)-1

/-- Decode data only. Every resulting arithmetic deduction and its dependencies are checked by `verifies`. -/
def decode {n : ℕ} (hn : 0< n) (v : ℕ) : Entry n :=
  let tag := field v 0 3
  let i : Fin n := ⟨(field v 3 6)%n,Nat.mod_lt _ hn⟩
  let j : Fin n := ⟨(field v 9 6)%n,Nat.mod_lt _ hn⟩
  let a := ax (field v 15 3)
  let t := dir (field v 15 3)
  let z (k : ℕ) := signed (field v (24+16*k) 16)
  let ref (skip k : ℕ) := field v (24+16*(skip+k)) 16
  match tag with
  | 0 => ⟨.base i t,[]⟩
  | 1 => ⟨.given (.bound i t (z 0)),[]⟩
  | 2 => ⟨.linear i t (dir (field v 18 3)) (dir (field v 21 3)) (z 0) (z 1) (z 2) (z 3),[ref 4 0,ref 4 1]⟩
  | 3 => ⟨.sep i j a (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6),[ref 7 0,ref 7 1,ref 7 2,ref 7 3,ref 7 4,ref 7 5]⟩
  | 4 => ⟨.upper i j a (z 0) (z 1),[ref 2 0,ref 2 1]⟩
  | 5 => ⟨.lower i j a (z 0) (z 1),[ref 2 0,ref 2 1]⟩
  | _ => ⟨.close i a (z 0) (z 1),[ref 2 0,ref 2 1]⟩

end CirclePackingDeductionTable

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingTileOctagons

/-- Small literal pages avoid evaluating the entire table when checking one reference. -/
inductive Pages where
  | page (codes : Array ℕ)
  | branch (even odd : Pages)

def Pages.word (p : Pages) (j pos : ℕ) : Option ℕ :=
  match p with
  | .page vals => if j=0 then vals[pos]? else none
  | .branch l r => if j%2=0 then l.word (j/2) pos else r.word (j/2) pos

def Pages.read {n : ℕ} (p : Pages) (hn : 0< n) (index : ℕ) : Option (Entry n) :=
  (p.word (index/16) (index%16)).map (decode hn)

abbrev Reader (n : ℕ) := ℕ → Option (Entry n)

def localRefs {n : ℕ} (s : Vector Box n) (read : Reader n) (limit : ℕ) :
    List ℕ → List (Fact n) → Bool
  | [],[] => true
  | j::js,f::fs => match read j with
    | none => false
    | some e => decide (j< limit) && decide (e.rule.conclusion s=f) && localRefs s read limit js fs
  | _,_ => false

theorem localRefs_sound {n : ℕ} {s : Vector Box n} {p : Fin n → Point} {read : Reader n}
    {lim : ℕ} (prev : ∀ j < lim, ∀ e, read j=some e → (e.rule.conclusion s).Holds p)
    {js : List ℕ} {fs : List (Fact n)} (h : localRefs s read lim js fs=true) :
    ∀ f ∈ fs, f.Holds p := by
  induction js generalizing fs with
  | nil => cases fs <;> simp_all [localRefs]
  | cons j js ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      cases hr : read j with
      | none => simp [localRefs,hr] at h
      | some e =>
        simp only [localRefs,hr,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with ⟨⟨hj,he⟩,ht⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          rw [←he]
          exact prev j hj e hr
        · exact ih ht _ tail

def atIndex {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (read : Reader n) (i : ℕ) :=
  match read i with
  | none => false
  | some e => e.rule.valid extra && localRefs s read i e.refs e.rule.premises

def Segment {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (read : Reader n) (lo hi : ℕ) :=
  ∀ i, lo≤ i → i< hi → atIndex s extra read i=true

theorem segment_of_test {n : ℕ} {s : Vector Box n} {extra : List (Fact n)} {read : Reader n}
    (lo count : ℕ) (h : (List.range count).all (fun k => atIndex s extra read (lo+k))=true) :
    Segment s extra read lo (lo+count) := by
  intro i low high
  have good := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rwa [show lo+(i-lo)=i by omega] at good

theorem append_segment {n : ℕ} {s : Vector Box n} {extra : List (Fact n)} {read : Reader n}
    {l m r : ℕ} (a : Segment s extra read l m) (b : Segment s extra read m r) :
    Segment s extra read l r := by
  intro i low high
  by_cases h : i< m
  · exact a i low h
  · exact b i (by omega) high

def closes {n : ℕ} (s : Vector Box n) (read : Reader n) (last : ℕ) : Bool :=
  match read last with
  | some e => decide (e.rule.conclusion s = Fact.impossible (n:=n))
  | none => false

theorem segments_sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    {read : Reader n} {last : ℕ} (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (checked : Segment s extra read 0 (last+1))
    (finalCheck : closes s read last=true) : False := by
  have sound (i : ℕ) : i≤ last → ∀ e, read i=some e → (e.rule.conclusion s).Holds p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro small e hit
      have entry := checked i (by omega) (by omega)
      simp only [atIndex,hit,Bool.and_eq_true] at entry
      exact e.rule.sound hs hd he entry.1 (localRefs_sound (fun j hj => ih j hj (by omega)) entry.2)
  cases hit : read last with
  | none => simp [closes,hit] at finalCheck
  | some e =>
    simp only [closes,hit,decide_eq_true_eq] at finalCheck
    have valid := sound last (by omega) e hit
    rw [finalCheck] at valid
    exact valid

end CirclePackingDeductionTable

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000000030F
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v4 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v5 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v6 : Box := ⟨⟨0,327⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v7 : Box := ⟨⟨1355,1444⟩,⟨0,565⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨2553,2642⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v9 : Box := ⟨⟨3594,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v10 : Box := ⟨⟨0,565⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v11 : Box := ⟨⟨1355,1920⟩,⟨1355,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v12 : Box := ⟨⟨2809,327⟩,⟨0,493⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v13 : Box := ⟨⟨1355,(-1127)⟩,⟨0,124⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v14 : Box := ⟨⟨2553,2642⟩,⟨836,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v15 : Box := ⟨⟨0,565⟩,⟨1427,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
def initial : Vector Box 6 := ⟨#[v0,v1,v2,v3,v4,v5],rfl⟩
private def e1 : List (Edit 6) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 0 4 .y 1198,.pair 1 5 .y 1355,.pair 4 5 .x 1355,.pair 0 1 .x 1355,.pair 1 2 .x 1198]
private def s1 : Vector Box 6 := ⟨#[v6,v7,v8,v9,v10,v11],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 6) := [.pair 1 2 .y 836,.pair 0 4 .y 1427,.pair 1 0 .x 1454]
private def s2 : Vector Box 6 := ⟨#[v12,v13,v14,v9,v15,v11],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 6 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have inv : ((s2[0]).span .x).hi < ((s2[0]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h2 0) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C000000000000030F

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000000060F
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v4 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v5 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v6 : Box := ⟨⟨0,484⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v7 : Box := ⟨⟨1198,1215⟩,⟨0,565⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨2625,2642⟩,⟨0,565⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v9 : Box := ⟨⟨3594,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v10 : Box := ⟨⟨960,1453⟩,⟨1355,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v11 : Box := ⟨⟨2387,2880⟩,⟨1355,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v12 : Box := ⟨⟨0,17⟩,⟨938,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v13 : Box := ⟨⟨4160,1215⟩,⟨0,22⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v14 : Box := ⟨⟨2625,(-320)⟩,⟨0,22⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v15 : Box := ⟨⟨3823,3840⟩,⟨938,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v16 : Box := ⟨⟨960,1453⟩,⟨1514,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
def initial : Vector Box 6 := ⟨#[v0,v1,v2,v3,v4,v5],rfl⟩
private def e1 : List (Edit 6) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 1 4 .y 1355,.pair 2 5 .y 1355,.pair 4 5 .x 1427,.pair 0 1 .x 1198,.pair 1 2 .x 1427]
private def s1 : Vector Box 6 := ⟨#[v6,v7,v8,v9,v10,v11],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 6) := [.pair 2 3 .x 1198,.pair 2 3 .y 938,.pair 1 4 .y 1514,.pair 0 1 .x 1198,.pair 1 0 .y 938,.pair 2 1 .x 1535]
private def s2 : Vector Box 6 := ⟨#[v12,v13,v14,v15,v16,v11],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 6 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have inv : ((s2[1]).span .x).hi < ((s2[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h2 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C000000000000060F

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000000070E
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v5 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v6 : Box := ⟨⟨960,1287⟩,⟨0,722⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v7 : Box := ⟨⟨2315,2642⟩,⟨0,565⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v8 : Box := ⟨⟨3513,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v9 : Box := ⟨⟨0,722⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v10 : Box := ⟨⟨1198,1525⟩,⟨1198,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v11 : Box := ⟨⟨2553,2880⟩,⟨1355,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v12 : Box := ⟨⟨960,1188⟩,⟨0,493⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v13 : Box := ⟨⟨2414,2642⟩,⟨0,392⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v14 : Box := ⟨⟨3612,3840⟩,⟨568,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v15 : Box := ⟨⟨0,327⟩,⟨972,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v16 : Box := ⟨⟨1198,1426⟩,⟨1427,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v17 : Box := ⟨⟨2652,2880⟩,⟨1427,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v18 : Box := ⟨⟨960,1176⟩,⟨0,457⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v19 : Box := ⟨⟨2426,2633⟩,⟨0,392⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v20 : Box := ⟨⟨3633,3840⟩,⟨568,948⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v21 : Box := ⟨⟨0,219⟩,⟨972,1352⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v22 : Box := ⟨⟨1207,1393⟩,⟨1540,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v23 : Box := ⟨⟨2694,2880⟩,⟨1540,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v24 : Box := ⟨⟨960,1142⟩,⟨0,366⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v25 : Box := ⟨⟨2451,2596⟩,⟨0,351⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v26 : Box := ⟨⟨3695,3840⟩,⟨597,899⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v27 : Box := ⟨⟨0,175⟩,⟨986,1275⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v28 : Box := ⟨⟨1218,1375⟩,⟨1631,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v29 : Box := ⟨⟨2723,2880⟩,⟨1618,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v30 : Box := ⟨⟨960,1081⟩,⟨0,249⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v31 : Box := ⟨⟨2475,2573⟩,⟨0,246⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v32 : Box := ⟨⟨3742,3840⟩,⟨653,867⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v33 : Box := ⟨⟨0,127⟩,⟨1026,1238⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v34 : Box := ⟨⟨1248,1360⟩,⟨1708,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v35 : Box := ⟨⟨2768,2880⟩,⟨1706,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v36 : Box := ⟨⟨960,1046⟩,⟨0,148⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v37 : Box := ⟨⟨2487,2543⟩,⟨0,165⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v38 : Box := ⟨⟨3784,3840⟩,⟨702,821⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v39 : Box := ⟨⟨0,69⟩,⟨1090,1208⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v40 : Box := ⟨⟨1291,1349⟩,⟨1802,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v41 : Box := ⟨⟨2822,2880⟩,⟨1801,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v42 : Box := ⟨⟨960,1011⟩,⟨0,85⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v43 : Box := ⟨⟨2492,2543⟩,⟨0,96⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v44 : Box := ⟨⟨3785,3840⟩,⟨725,771⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v45 : Box := ⟨⟨0,37⟩,⟨1123,1188⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v46 : Box := ⟨⟨1312,1343⟩,⟨1855,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v47 : Box := ⟨⟨2846,2877⟩,⟨1874,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v48 : Box := ⟨⟨972,978⟩,⟨0,33⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v49 : Box := ⟨⟨5159,2513⟩,⟨0,37⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v50 : Box := ⟨⟨3820,1174⟩,⟨734,750⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v51 : Box := ⟨⟨0,37⟩,⟨1155,1188⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v52 : Box := ⟨⟨2846,2866⟩,⟨1904,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
def initial : Vector Box 6 := ⟨#[v0,v1,v2,v3,v4,v5],rfl⟩
private def e1 : List (Edit 6) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 0 4 .y 1198,.pair 3 4 .x 1198,.pair 1 5 .y 1355,.pair 4 5 .x 1355,.pair 0 1 .x 1355,.pair 1 2 .x 1198]
private def s1 : Vector Box 6 := ⟨#[v6,v7,v8,v9,v10,v11],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 6) := [.pair 0 4 .y 1427,.pair 3 4 .x 1198,.pair 1 5 .y 1427,.pair 4 5 .x 1454,.pair 0 1 .x 1454,.pair 1 2 .x 1198,.pair 1 2 .y 568,.pair 0 3 .y 972]
private def s2 : Vector Box 6 := ⟨#[v12,v13,v14,v15,v16,v17],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 6) := [.pair 0 4 .y 1463,.pair 3 4 .x 1207,.pair 3 4 .y 568,.pair 1 5 .y 1463,.pair 2 5 .y 972,.pair 4 5 .x 1487,.pair 0 1 .x 1466,.pair 1 2 .x 1207]
private def s3 : Vector Box 6 := ⟨#[v18,v19,v20,v21,v22,v23],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
private def e4 : List (Edit 6) := [.pair 1 2 .y 597,.pair 0 3 .y 986,.pair 3 4 .x 1218,.pair 3 4 .y 645,.pair 2 5 .y 1021,.pair 4 5 .x 1505,.pair 0 1 .x 1491,.pair 1 2 .x 1244]
private def s4 : Vector Box 6 := ⟨#[v24,v25,v26,v27,v28,v29],rfl⟩
private theorem c4 : e4.foldl (perform 1536) s3 = s4 := by decide +kernel
private def e5 : List (Edit 6) := [.pair 1 2 .y 653,.pair 0 3 .y 1026,.pair 3 4 .x 1248,.pair 3 4 .y 682,.pair 2 5 .y 1053,.pair 4 5 .x 1520,.pair 0 1 .x 1515,.pair 1 2 .x 1267]
private def s5 : Vector Box 6 := ⟨#[v30,v31,v32,v33,v34,v35],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private def e6 : List (Edit 6) := [.pair 1 2 .y 702,.pair 0 3 .y 1090,.pair 3 4 .x 1291,.pair 3 4 .y 712,.pair 2 5 .y 1099,.pair 4 5 .x 1531,.pair 0 1 .x 1527,.pair 1 2 .x 1297]
private def s6 : Vector Box 6 := ⟨#[v36,v37,v38,v39,v40,v41],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def e7 : List (Edit 6) := [.pair 1 2 .y 725,.pair 0 3 .y 1123,.pair 3 4 .x 1312,.pair 3 4 .y 732,.pair 5 2 .x 963,.pair 2 5 .y 1149,.pair 4 5 .x 1534,.pair 0 1 .x 1532]
private def s7 : Vector Box 6 := ⟨#[v42,v43,v44,v45,v46,v47],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
private def e8 : List (Edit 6) := [.pair 1 2 .x 1327,.pair 1 2 .y 734,.pair 3 0 .x 972,.pair 0 3 .y 1155,.pair 5 2 .x 974,.pair 2 5 .y 1170,.pair 0 1 .x 1535,.pair 2 1 .x 1339]
private def s8 : Vector Box 6 := ⟨#[v48,v49,v50,v51,v46,v52],rfl⟩
private theorem c8 : e8.foldl (perform 1536) s7 = s8 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 6 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have h4 := edits_sound h3 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have h8 := edits_sound h7 hd e8
  rw [c8] at h8
  have inv : ((s8[1]).span .x).hi < ((s8[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h8 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C000000000000070E

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000001040E04
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v3 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v6 : Box := ⟨⟨1920,2880⟩,⟨0,170⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v7 : Box := ⟨⟨960,1215⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v8 : Box := ⟨⟨2387,2413⟩,⟨1355,1426⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v9 : Box := ⟨⟨3814,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v10 : Box := ⟨⟨1920,2880⟩,⟨2809,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v11 : Box := ⟨⟨2955,2880⟩,⟨0,170⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v12 : Box := ⟨⟨2387,2312⟩,⟨1355,1426⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
def initial : Vector Box 6 := ⟨#[v0,v1,v2,v3,v4,v5],rfl⟩
private def e1 : List (Edit 6) := [.pair 0 2 .y 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 2 4 .y 1355,.pair 0 2 .y 1355,.pair 1 2 .x 1427,.pair 2 3 .x 1427,.pair 2 4 .y 1454]
private def s1 : Vector Box 6 := ⟨#[v6,v7,v8,v9,v10,v5],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 6) := [.pair 2 0 .x 568]
private def s2 : Vector Box 6 := ⟨#[v11,v7,v12,v9,v10,v5],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 6 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have inv : ((s2[0]).span .x).hi < ((s2[0]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h2 0) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000001040E04

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C0000000002030C04
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 6 := ⟨#[⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x10000,0x18008,0x0,0x8000,0x8,0x8008,0x5000400030002000100000eff16800eff1680077f0780095c008203,0x10008,0x700060f00095c008204,0x18000,0x900060000095c008205,0x8010,0x10010,0x18010,0xd000c000a0007000b0004077f0f00095b0f00167f1680095c00040b,0x10]
private def page1 : Pages := .page #[0x37003b06e709dd10c50002c58022,0x3d003f14220d3a215c0002420022,0x40003b10c509dd1aa30002668022,0x3d003b142209dd0a440002478022,0xa00070040003d0005003f095b0f0010c514220eff0d3a0544000223,0x3b004409dd0544000225,0x3b003f004500100040000709dd0d3a0f2114a410c50f00054400880b,0x3d00461422054400880c,0x2500240042004100380037185b23a41aa3215c01f306e70e5e018223,0x2f004806540e5e018224,0x4300480a440e5e018225,0x40003d00150014003b003a10c514220eff168009dd04720a8a00081b,0x3f004b0d3a0a8a00081c,0x1b004b00000a8a00081d,0x1f001e004d003f003e003d077f0f000a890d3a198d14220a8a008a23,0x21004e1e000a8a008a24]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x1f001e001c0019001d0016077f0f00095b0f00167f1680095c008a23,0x10028,0x2100201e00095c008a24,0x1700200eff095c008a25,0x700100f0014a423a4000242000a,0xa0005095b0eff185b000266800a,0xa0010095b14a40b48000263000a,0x22001914a40f0023a40002420022,0x17001c0eff095b185b0002668022,0x22001c14a4095b0b480002478022,0x30020,0x38008,0x25002400280027002b002a185b23a4185b23a4000000000ca8018223,0x26002c0b480ca8018224,0x29002c0b480ca8018225,0x654030009]
private def page4 : Pages := .branch page2 page3
private def page5 : Pages := .page #[0xf000e1e00095c00040c,0x5000e0eff095c00040d,0x18,0x8020,0x10018,0x18018,0x10020,0x18020,0x17001600150014001300120eff16800eff1680077f0780095c00081b,0x20,0x1900180f00095c00081c,0x8018,0x1b00180000095c00081d,0x18028,0x28,0x8028]
private def page6 : Pages := .page #[0x40004e10c50a8a008a25,0x4700100ede14a42382000242000a,0xa0045095b0f21187d000266800a,0x49004f080913760b6c0002c80022,0x49004d08090a8912930002c58022,0x4f005313760b6c1ee20002420022,0x54004d12930a891d1d0002668022,0x4f004d13760a8908ec0002478022,0x4a002f00570049005200550419065408ec0809187d1ee20766010223,0x51005823820766010224,0x5600581d1d0766010225,0x5a00512483238201000e]
private def page7 : Pages := .branch page5 page6
private def page8 : Pages := .page #[0x25002400280027002e002d185b23a4185b23a4015f015f0ca8018223,0x2f003006540ca8018224,0x310022065314a40e500002c80022,0x31001c0653095b0faf0002c58022,0x22003214a40e5022f40002420022,0x33001c0faf095b190b0002668022,0x25002400350034002e0031185b23a4190b22f4015f06530d3c018223,0x2f003606540d3c018224,0x2900360b480d3c018225,0x33002200150014001c001a0faf14a40eff1680095b05a409de00081b,0x3200390e5009de00081c,0x1b0039000009de00081d,0x1f001e003b003200230022077f0f0009dd0e50185b14a409de008a23,0x21003c1e0009de008a24,0x33003c0faf09de008a25,0x37003d06e714220d3a0002c80022]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .branch page4 page9
private def data1 : Reader 6 := page10.read (by decide)
private def assumptions1 : List (Fact 6) := [(.bound 1 (.pos .diff) 810)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 92 := segment_of_test 48 44 (by decide +kernel)
private theorem leaf1 (p : Fin 6 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .diff) 810) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=91) hs hd ?_ (append_segment part1_0 part1_48) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
private def page11 : Pages := .page #[0x21003f1e00097c008a24,0x3b003f0f27097c008a25,0x2f0034065509df10350002ec800a,0x2f0036065514200dca0002e1000a,0x4200360003000200340033103514200eff168009df046e0a36008203,0x4300440dca0a36008204,0x9004400000a36008205,0xd000c0046004300370036077f0f000a350dca199114200a3600040b,0xf00471e000a3600040c,0x42004710350a3600040d,0x460043003b0040004200390a350dca0f27148410350ed80622000223,0x48004a13ca0622000224,0x3e004b00420048003b0043097b0da8103513ca0f270dca062200880b,0x46004c0a35062200880d,0x4d004000150014003e003d105714840eff1680097b055c0a4a00081b,0x4b004e0da80a4a00081c]
private def page12 : Pages := .branch page0 page11
private def page13 : Pages := .page #[0x1f001e001c0019001d0016077f0f00095b0f00167f1680095c008a23,0x10028,0x2100201e00095c008a24,0x1700200eff095c008a25,0x700100f0014a423a4000242000a,0xa0005095b0eff185b000266800a,0xa0010095b14a40b48000263000a,0x22001914a40f0023a40002420022,0x17001c0eff095b185b0002668022,0x22001c14a4095b0b480002478022,0x30020,0x38008,0x25002400280027002b002a185b23a4185b23a4000000000ca8018223,0x26002c0b480ca8018224,0x29002c0b480ca8018225,0x655038009]
private def page14 : Pages := .page #[0x52005f13b6079200880c,0x58005f0a69079200880d,0x610052001500140050004f11fb13b60eff16800a49035e0b0800081b,0x5d00620c040b0800081c,0x1b006200000b0800081d,0x1f001e0064005d00530052077f0f000b070c041aa113b60b1c008a23,0x2100651e000b1c008a24,0x61006511fb0b1c008a25,0x5e005a000300020058005711db13960eff16800a69030a0b10008203,0x6000680c240b10008204,0x9006800000b10008205,0xd000c006a0060005b005a077f0f000b0f0c241af513960b1000040b,0xf006b1e000b1000040c,0x5e006b11db0b1000040d,0x6a006000610066005e005d0b0f0c2411fb12e411db0c040916000223,0x6c006e12f00916000224]
private def page15 : Pages := .branch page13 page14
private def page16 : Pages := .branch page12 page15
private def page17 : Pages := .page #[0x1b004e00000a4a00081d,0x1f001e0050004b00410040077f0f000a490da818a314840a4a008a23,0x2100511e000a4a008a24,0x4d005110570a4a008a25,0x2f004606550a35108b0002ec800a,0x2f0048065513ca0d740002e1000a,0x5400480003000200460045108b13ca0eff16800a3503940a6a008203,0x5500560d740a6a008204,0x9005600000a6a008205,0xd000c0058005500490048077f0f000a690d741a6b13ca0a6a00040b,0xf00591e000a6a00040c,0x540059108b0a6a00040d,0x580055004d00520054004b0a690d74105713b6108b0da80792000223,0x5a005c13960792000224,0x50005c0a490792000225,0x50005d005e005a004d00550a490c0411db139610570d74079200880b]
private def page18 : Pages := .branch page5 page17
private def page19 : Pages := .page #[0x2f000a0655095b0fb10002ec800a,0x2f0010065514a40e4e0002e1000a,0x30001000030002000a00080fb114a40eff1680095b05a409e0008203,0x3100320e4e09e0008204,0x90032000009e0008205,0xd000c0034003100110010077f0f0009df0e4e185b14a409e000040b,0xf00351e0009e000040c,0x3000350fb109e000040d,0x340031001700220030001909df0e4e0eff14a40fb10f000548000223,0x36003814200548000224,0x1c00390030003600170031095b0ed80fb114200eff0e4e054800880b,0x34003a09df054800880d,0x3b002200150014001c001a0f2714a40eff1680095b05a4097c00081b,0x39003c0ed8097c00081c,0x1b003c0000097c00081d,0x1f001e003e003900230022077f0f00097b0ed8185b14a4097c008a23]
private def page20 : Pages := .page #[0x64006e0b070916000225,0x70006c141d12f000000e]
private def page21 : Pages := .branch page19 page20
private def page22 : Pages := .branch page18 page21
private def page23 : Pages := .branch page16 page22
private def data2 : Reader 6 := page23.read (by decide)
private def assumptions2 : List (Fact 6) := [(.bound 1 (.neg .diff) (-811))]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 114 := segment_of_test 96 18 (by decide +kernel)
private theorem leaf2 (p : Fin 6 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 1) (.neg .diff) (-811)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=113) hs hd ?_ (append_segment part2_0 (append_segment part2_48 part2_96)) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 6 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 1) .diff 810 with hl1 | hr1
  · exact leaf1 p hs hd hl1
  · exact leaf2 p hs hd hr1
end CirclePackingQuarter.C0000000002030C04

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids63 : Vector (Fin 16) 6 := ⟨#[0,1,2,3,4,5],rfl⟩
theorem no63 (b : BitVec 16) (h : Realizes b) : (b &&& 63) ≠ 63 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,false,false,0,0⟩ ids63
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids1008 : Vector (Fin 16) 6 := ⟨#[4,5,6,7,8,9],rfl⟩
theorem no1008 (b : BitVec 16) (h : Realizes b) : (b &&& 1008) ≠ 1008 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,false,false,0,1⟩ ids1008
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids16128 : Vector (Fin 16) 6 := ⟨#[8,9,10,11,12,13],rfl⟩
theorem no16128 (b : BitVec 16) (h : Realizes b) : (b &&& 16128) ≠ 16128 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,false,false,0,2⟩ ids16128
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids243 : Vector (Fin 16) 6 := ⟨#[4,5,6,7,0,1],rfl⟩
theorem no243 (b : BitVec 16) (h : Realizes b) : (b &&& 243) ≠ 243 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,false,true,0,1⟩ ids243
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids3888 : Vector (Fin 16) 6 := ⟨#[8,9,10,11,4,5],rfl⟩
theorem no3888 (b : BitVec 16) (h : Realizes b) : (b &&& 3888) ≠ 3888 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,false,true,0,2⟩ ids3888
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids62208 : Vector (Fin 16) 6 := ⟨#[12,13,14,15,8,9],rfl⟩
theorem no62208 (b : BitVec 16) (h : Realizes b) : (b &&& 62208) ≠ 62208 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,false,true,0,3⟩ ids62208
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids207 : Vector (Fin 16) 6 := ⟨#[3,2,1,0,7,6],rfl⟩
theorem no207 (b : BitVec 16) (h : Realizes b) : (b &&& 207) ≠ 207 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,true,false,3,0⟩ ids207
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids3312 : Vector (Fin 16) 6 := ⟨#[7,6,5,4,11,10],rfl⟩
theorem no3312 (b : BitVec 16) (h : Realizes b) : (b &&& 3312) ≠ 3312 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,true,false,3,1⟩ ids3312
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids52992 : Vector (Fin 16) 6 := ⟨#[11,10,9,8,15,14],rfl⟩
theorem no52992 (b : BitVec 16) (h : Realizes b) : (b &&& 52992) ≠ 52992 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,true,false,3,2⟩ ids52992
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids252 : Vector (Fin 16) 6 := ⟨#[7,6,5,4,3,2],rfl⟩
theorem no252 (b : BitVec 16) (h : Realizes b) : (b &&& 252) ≠ 252 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,true,true,3,1⟩ ids252
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids4032 : Vector (Fin 16) 6 := ⟨#[11,10,9,8,7,6],rfl⟩
theorem no4032 (b : BitVec 16) (h : Realizes b) : (b &&& 4032) ≠ 4032 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,true,true,3,2⟩ ids4032
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids64512 : Vector (Fin 16) 6 := ⟨#[15,14,13,12,11,10],rfl⟩
theorem no64512 (b : BitVec 16) (h : Realizes b) : (b &&& 64512) ≠ 64512 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨false,true,true,3,3⟩ ids64512
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids4403 : Vector (Fin 16) 6 := ⟨#[0,4,8,12,1,5],rfl⟩
theorem no4403 (b : BitVec 16) (h : Realizes b) : (b &&& 4403) ≠ 4403 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,false,false,0,0⟩ ids4403
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids8806 : Vector (Fin 16) 6 := ⟨#[1,5,9,13,2,6],rfl⟩
theorem no8806 (b : BitVec 16) (h : Realizes b) : (b &&& 8806) ≠ 8806 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,false,false,1,0⟩ ids8806
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids17612 : Vector (Fin 16) 6 := ⟨#[2,6,10,14,3,7],rfl⟩
theorem no17612 (b : BitVec 16) (h : Realizes b) : (b &&& 17612) ≠ 17612 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,false,false,2,0⟩ ids17612
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids13073 : Vector (Fin 16) 6 := ⟨#[12,8,4,0,13,9],rfl⟩
theorem no13073 (b : BitVec 16) (h : Realizes b) : (b &&& 13073) ≠ 13073 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,false,true,0,3⟩ ids13073
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids26146 : Vector (Fin 16) 6 := ⟨#[13,9,5,1,14,10],rfl⟩
theorem no26146 (b : BitVec 16) (h : Realizes b) : (b &&& 26146) ≠ 26146 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,false,true,1,3⟩ ids26146
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids52292 : Vector (Fin 16) 6 := ⟨#[14,10,6,2,15,11],rfl⟩
theorem no52292 (b : BitVec 16) (h : Realizes b) : (b &&& 52292) ≠ 52292 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,false,true,2,3⟩ ids52292
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids8755 : Vector (Fin 16) 6 := ⟨#[1,5,9,13,0,4],rfl⟩
theorem no8755 (b : BitVec 16) (h : Realizes b) : (b &&& 8755) ≠ 8755 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,true,false,1,0⟩ ids8755
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids17510 : Vector (Fin 16) 6 := ⟨#[2,6,10,14,1,5],rfl⟩
theorem no17510 (b : BitVec 16) (h : Realizes b) : (b &&& 17510) ≠ 17510 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,true,false,2,0⟩ ids17510
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids35020 : Vector (Fin 16) 6 := ⟨#[3,7,11,15,2,6],rfl⟩
theorem no35020 (b : BitVec 16) (h : Realizes b) : (b &&& 35020) ≠ 35020 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,true,false,3,0⟩ ids35020
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids13090 : Vector (Fin 16) 6 := ⟨#[13,9,5,1,12,8],rfl⟩
theorem no13090 (b : BitVec 16) (h : Realizes b) : (b &&& 13090) ≠ 13090 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,true,true,1,3⟩ ids13090
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids26180 : Vector (Fin 16) 6 := ⟨#[14,10,6,2,13,9],rfl⟩
theorem no26180 (b : BitVec 16) (h : Realizes b) : (b &&& 26180) ≠ 26180 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,true,true,2,3⟩ ids26180
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
private def ids52360 : Vector (Fin 16) 6 := ⟨#[15,11,7,3,14,10],rfl⟩
theorem no52360 (b : BitVec 16) (h : Realizes b) : (b &&& 52360) ≠ 52360 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000030F.initial)
    ⟨true,true,true,3,3⟩ ids52360
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000030F.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids111 : Vector (Fin 16) 6 := ⟨#[0,1,2,3,5,6],rfl⟩
theorem no111 (b : BitVec 16) (h : Realizes b) : (b &&& 111) ≠ 111 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨false,false,false,0,0⟩ ids111
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids1776 : Vector (Fin 16) 6 := ⟨#[4,5,6,7,9,10],rfl⟩
theorem no1776 (b : BitVec 16) (h : Realizes b) : (b &&& 1776) ≠ 1776 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨false,false,false,0,1⟩ ids1776
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids28416 : Vector (Fin 16) 6 := ⟨#[8,9,10,11,13,14],rfl⟩
theorem no28416 (b : BitVec 16) (h : Realizes b) : (b &&& 28416) ≠ 28416 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨false,false,false,0,2⟩ ids28416
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids246 : Vector (Fin 16) 6 := ⟨#[4,5,6,7,1,2],rfl⟩
theorem no246 (b : BitVec 16) (h : Realizes b) : (b &&& 246) ≠ 246 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨false,false,true,0,1⟩ ids246
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids3936 : Vector (Fin 16) 6 := ⟨#[8,9,10,11,5,6],rfl⟩
theorem no3936 (b : BitVec 16) (h : Realizes b) : (b &&& 3936) ≠ 3936 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨false,false,true,0,2⟩ ids3936
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids62976 : Vector (Fin 16) 6 := ⟨#[12,13,14,15,9,10],rfl⟩
theorem no62976 (b : BitVec 16) (h : Realizes b) : (b &&& 62976) ≠ 62976 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨false,false,true,0,3⟩ ids62976
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids4913 : Vector (Fin 16) 6 := ⟨#[0,4,8,12,5,9],rfl⟩
theorem no4913 (b : BitVec 16) (h : Realizes b) : (b &&& 4913) ≠ 4913 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨true,false,false,0,0⟩ ids4913
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids9826 : Vector (Fin 16) 6 := ⟨#[1,5,9,13,6,10],rfl⟩
theorem no9826 (b : BitVec 16) (h : Realizes b) : (b &&& 9826) ≠ 9826 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨true,false,false,1,0⟩ ids9826
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids19652 : Vector (Fin 16) 6 := ⟨#[2,6,10,14,7,11],rfl⟩
theorem no19652 (b : BitVec 16) (h : Realizes b) : (b &&& 19652) ≠ 19652 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨true,false,false,2,0⟩ ids19652
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids9010 : Vector (Fin 16) 6 := ⟨#[1,5,9,13,4,8],rfl⟩
theorem no9010 (b : BitVec 16) (h : Realizes b) : (b &&& 9010) ≠ 9010 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨true,true,false,1,0⟩ ids9010
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids18020 : Vector (Fin 16) 6 := ⟨#[2,6,10,14,5,9],rfl⟩
theorem no18020 (b : BitVec 16) (h : Realizes b) : (b &&& 18020) ≠ 18020 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨true,true,false,2,0⟩ ids18020
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
private def ids36040 : Vector (Fin 16) 6 := ⟨#[3,7,11,15,6,10],rfl⟩
theorem no36040 (b : BitVec 16) (h : Realizes b) : (b &&& 36040) ≠ 36040 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000060F.initial)
    ⟨true,true,false,3,0⟩ ids36040
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000060F.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids126 : Vector (Fin 16) 6 := ⟨#[1,2,3,4,5,6],rfl⟩
theorem no126 (b : BitVec 16) (h : Realizes b) : (b &&& 126) ≠ 126 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨false,false,false,0,0⟩ ids126
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids2016 : Vector (Fin 16) 6 := ⟨#[5,6,7,8,9,10],rfl⟩
theorem no2016 (b : BitVec 16) (h : Realizes b) : (b &&& 2016) ≠ 2016 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨false,false,false,0,1⟩ ids2016
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids32256 : Vector (Fin 16) 6 := ⟨#[9,10,11,12,13,14],rfl⟩
theorem no32256 (b : BitVec 16) (h : Realizes b) : (b &&& 32256) ≠ 32256 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨false,false,false,0,2⟩ ids32256
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids231 : Vector (Fin 16) 6 := ⟨#[5,6,7,0,1,2],rfl⟩
theorem no231 (b : BitVec 16) (h : Realizes b) : (b &&& 231) ≠ 231 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨false,false,true,0,1⟩ ids231
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids3696 : Vector (Fin 16) 6 := ⟨#[9,10,11,4,5,6],rfl⟩
theorem no3696 (b : BitVec 16) (h : Realizes b) : (b &&& 3696) ≠ 3696 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨false,false,true,0,2⟩ ids3696
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids59136 : Vector (Fin 16) 6 := ⟨#[13,14,15,8,9,10],rfl⟩
theorem no59136 (b : BitVec 16) (h : Realizes b) : (b &&& 59136) ≠ 59136 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨false,false,true,0,3⟩ ids59136
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids4914 : Vector (Fin 16) 6 := ⟨#[4,8,12,1,5,9],rfl⟩
theorem no4914 (b : BitVec 16) (h : Realizes b) : (b &&& 4914) ≠ 4914 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨true,false,false,0,0⟩ ids4914
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids9828 : Vector (Fin 16) 6 := ⟨#[5,9,13,2,6,10],rfl⟩
theorem no9828 (b : BitVec 16) (h : Realizes b) : (b &&& 9828) ≠ 9828 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨true,false,false,1,0⟩ ids9828
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids19656 : Vector (Fin 16) 6 := ⟨#[6,10,14,3,7,11],rfl⟩
theorem no19656 (b : BitVec 16) (h : Realizes b) : (b &&& 19656) ≠ 19656 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨true,false,false,2,0⟩ ids19656
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids9009 : Vector (Fin 16) 6 := ⟨#[8,4,0,13,9,5],rfl⟩
theorem no9009 (b : BitVec 16) (h : Realizes b) : (b &&& 9009) ≠ 9009 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨true,false,true,0,3⟩ ids9009
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids18018 : Vector (Fin 16) 6 := ⟨#[9,5,1,14,10,6],rfl⟩
theorem no18018 (b : BitVec 16) (h : Realizes b) : (b &&& 18018) ≠ 18018 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨true,false,true,1,3⟩ ids18018
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
private def ids36036 : Vector (Fin 16) 6 := ⟨#[10,6,2,15,11,7],rfl⟩
theorem no36036 (b : BitVec 16) (h : Realizes b) : (b &&& 36036) ≠ 36036 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000000070E.initial)
    ⟨true,false,true,2,3⟩ ids36036
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000000070E.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids5348 : Vector (Fin 16) 6 := ⟨#[2,5,6,7,10,12],rfl⟩
theorem no5348 (b : BitVec 16) (h : Realizes b) : (b &&& 5348) ≠ 5348 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001040E04.initial)
    ⟨false,false,false,0,0⟩ ids5348
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001040E04.impossible h
private def ids20033 : Vector (Fin 16) 6 := ⟨#[14,9,10,11,6,0],rfl⟩
theorem no20033 (b : BitVec 16) (h : Realizes b) : (b &&& 20033) ≠ 20033 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001040E04.initial)
    ⟨false,false,true,0,3⟩ ids20033
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001040E04.impossible h
private def ids33394 : Vector (Fin 16) 6 := ⟨#[1,6,5,4,9,15],rfl⟩
theorem no33394 (b : BitVec 16) (h : Realizes b) : (b &&& 33394) ≠ 33394 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001040E04.initial)
    ⟨false,true,false,3,0⟩ ids33394
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001040E04.impossible h
private def ids10024 : Vector (Fin 16) 6 := ⟨#[13,10,9,8,5,3],rfl⟩
theorem no10024 (b : BitVec 16) (h : Realizes b) : (b &&& 10024) ≠ 10024 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001040E04.initial)
    ⟨false,true,true,3,3⟩ ids10024
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001040E04.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids9156 : Vector (Fin 16) 6 := ⟨#[2,6,7,8,9,13],rfl⟩
theorem no9156 (b : BitVec 16) (h : Realizes b) : (b &&& 9156) ≠ 9156 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002030C04.initial)
    ⟨false,false,false,0,0⟩ ids9156
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002030C04.impossible h
private def ids19506 : Vector (Fin 16) 6 := ⟨#[14,10,11,4,5,1],rfl⟩
theorem no19506 (b : BitVec 16) (h : Realizes b) : (b &&& 19506) ≠ 19506 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002030C04.initial)
    ⟨false,false,true,0,3⟩ ids19506
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002030C04.impossible h
end CirclePackingQuarterSmall

theorem solution (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 63) ≠ 63) ∧ (((b &&& 111) ≠ 111) ∧ ((b &&& 126) ≠ 126))) ∧ (((b &&& 207) ≠ 207) ∧ (((b &&& 231) ≠ 231) ∧ ((b &&& 243) ≠ 243)))) ∧ ((((b &&& 246) ≠ 246) ∧ (((b &&& 252) ≠ 252) ∧ ((b &&& 1008) ≠ 1008))) ∧ ((((b &&& 1776) ≠ 1776) ∧ ((b &&& 2016) ≠ 2016)) ∧ (((b &&& 3312) ≠ 3312) ∧ ((b &&& 3696) ≠ 3696))))) ∧ (((((b &&& 3888) ≠ 3888) ∧ (((b &&& 3936) ≠ 3936) ∧ ((b &&& 4032) ≠ 4032))) ∧ ((((b &&& 4403) ≠ 4403) ∧ ((b &&& 4913) ≠ 4913)) ∧ (((b &&& 4914) ≠ 4914) ∧ ((b &&& 5348) ≠ 5348)))) ∧ ((((b &&& 8755) ≠ 8755) ∧ (((b &&& 8806) ≠ 8806) ∧ ((b &&& 9009) ≠ 9009))) ∧ ((((b &&& 9010) ≠ 9010) ∧ ((b &&& 9156) ≠ 9156)) ∧ (((b &&& 9826) ≠ 9826) ∧ ((b &&& 9828) ≠ 9828)))))) ∧ ((((((b &&& 10024) ≠ 10024) ∧ (((b &&& 13073) ≠ 13073) ∧ ((b &&& 13090) ≠ 13090))) ∧ (((b &&& 16128) ≠ 16128) ∧ (((b &&& 17510) ≠ 17510) ∧ ((b &&& 17612) ≠ 17612)))) ∧ ((((b &&& 18018) ≠ 18018) ∧ (((b &&& 18020) ≠ 18020) ∧ ((b &&& 19506) ≠ 19506))) ∧ ((((b &&& 19652) ≠ 19652) ∧ ((b &&& 19656) ≠ 19656)) ∧ (((b &&& 20033) ≠ 20033) ∧ ((b &&& 26146) ≠ 26146))))) ∧ (((((b &&& 26180) ≠ 26180) ∧ (((b &&& 28416) ≠ 28416) ∧ ((b &&& 32256) ≠ 32256))) ∧ ((((b &&& 33394) ≠ 33394) ∧ ((b &&& 35020) ≠ 35020)) ∧ (((b &&& 36036) ≠ 36036) ∧ ((b &&& 36040) ≠ 36040)))) ∧ ((((b &&& 52292) ≠ 52292) ∧ (((b &&& 52360) ≠ 52360) ∧ ((b &&& 52992) ≠ 52992))) ∧ ((((b &&& 59136) ≠ 59136) ∧ ((b &&& 62208) ≠ 62208)) ∧ (((b &&& 62976) ≠ 62976) ∧ ((b &&& 64512) ≠ 64512))))))) := by
  exact ⟨⟨⟨⟨⟨CirclePackingQuarterSmall.no63 b h,⟨CirclePackingQuarterSmall.no111 b h,CirclePackingQuarterSmall.no126 b h⟩⟩,⟨CirclePackingQuarterSmall.no207 b h,⟨CirclePackingQuarterSmall.no231 b h,CirclePackingQuarterSmall.no243 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no246 b h,⟨CirclePackingQuarterSmall.no252 b h,CirclePackingQuarterSmall.no1008 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no1776 b h,CirclePackingQuarterSmall.no2016 b h⟩,⟨CirclePackingQuarterSmall.no3312 b h,CirclePackingQuarterSmall.no3696 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no3888 b h,⟨CirclePackingQuarterSmall.no3936 b h,CirclePackingQuarterSmall.no4032 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no4403 b h,CirclePackingQuarterSmall.no4913 b h⟩,⟨CirclePackingQuarterSmall.no4914 b h,CirclePackingQuarterSmall.no5348 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no8755 b h,⟨CirclePackingQuarterSmall.no8806 b h,CirclePackingQuarterSmall.no9009 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no9010 b h,CirclePackingQuarterSmall.no9156 b h⟩,⟨CirclePackingQuarterSmall.no9826 b h,CirclePackingQuarterSmall.no9828 b h⟩⟩⟩⟩⟩,⟨⟨⟨⟨CirclePackingQuarterSmall.no10024 b h,⟨CirclePackingQuarterSmall.no13073 b h,CirclePackingQuarterSmall.no13090 b h⟩⟩,⟨CirclePackingQuarterSmall.no16128 b h,⟨CirclePackingQuarterSmall.no17510 b h,CirclePackingQuarterSmall.no17612 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no18018 b h,⟨CirclePackingQuarterSmall.no18020 b h,CirclePackingQuarterSmall.no19506 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no19652 b h,CirclePackingQuarterSmall.no19656 b h⟩,⟨CirclePackingQuarterSmall.no20033 b h,CirclePackingQuarterSmall.no26146 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no26180 b h,⟨CirclePackingQuarterSmall.no28416 b h,CirclePackingQuarterSmall.no32256 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no33394 b h,CirclePackingQuarterSmall.no35020 b h⟩,⟨CirclePackingQuarterSmall.no36036 b h,CirclePackingQuarterSmall.no36040 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no52292 b h,⟨CirclePackingQuarterSmall.no52360 b h,CirclePackingQuarterSmall.no52992 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no59136 b h,CirclePackingQuarterSmall.no62208 b h⟩,⟨CirclePackingQuarterSmall.no62976 b h,CirclePackingQuarterSmall.no64512 b h⟩⟩⟩⟩⟩⟩
