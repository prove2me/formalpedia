-- Prove2me | solution 1 for CirclePackingConstants.quarter_mesh_seven_cell_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:31:06.564637+00:00
-- url     : https://prove2.me/submissions/e2dc1478-0793-4f77-bb4a-ce105f6f49e5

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
namespace CirclePackingQuarter.C0000000000010D0E
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v5 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v6 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v7 : Box := ⟨⟨960,1444⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨2158,2485⟩,⟨0,565⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v9 : Box := ⟨⟨3513,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v10 : Box := ⟨⟨0,960⟩,⟨960,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v11 : Box := ⟨⟨1920,2485⟩,⟨1355,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v12 : Box := ⟨⟨3275,3840⟩,⟨1198,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v13 : Box := ⟨⟨0,960⟩,⟨2158,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v14 : Box := ⟨⟨960,1287⟩,⟨0,846⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v15 : Box := ⟨⟨2158,2386⟩,⟨0,457⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v16 : Box := ⟨⟨3612,3840⟩,⟨0,457⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v17 : Box := ⟨⟨1920,2386⟩,⟨1463,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v18 : Box := ⟨⟨3374,3840⟩,⟨1463,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v19 : Box := ⟨⟨3647,1105⟩,⟨568,617⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v20 : Box := ⟨⟨2241,(-301)⟩,⟨0,278⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v21 : Box := ⟨⟨3707,3840⟩,⟨0,457⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v22 : Box := ⟨⟨0,49⟩,⟨1633,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
def initial : Vector Box 7 := ⟨#[v0,v1,v2,v3,v4,v5,v6],rfl⟩
private def e1 : List (Edit 7) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 1 4 .y 1355,.pair 2 5 .y 1198,.pair 4 5 .x 1355,.pair 3 6 .y 1198,.pair 0 1 .x 1198,.pair 1 2 .x 1355]
private def s1 : Vector Box 7 := ⟨#[v7,v8,v9,v10,v11,v12,v13],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 7) := [.pair 1 4 .y 1427,.pair 2 5 .y 1427,.pair 4 5 .x 1454,.pair 0 1 .x 1198,.pair 1 2 .x 1454,.pair 0 3 .y 836,.pair 1 4 .y 1463,.pair 2 5 .y 1463]
private def s2 : Vector Box 7 := ⟨#[v14,v15,v16,v10,v17,v18,v13],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 7) := [.pair 0 1 .x 1281,.pair 1 0 .y 568,.pair 1 2 .x 1466,.pair 3 0 .x 1056,.pair 0 3 .y 1065,.pair 1 0 .x 1406]
private def s3 : Vector Box 7 := ⟨#[v19,v20,v21,v22,v17,v18,v13],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 7 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have inv : ((s3[0]).span .x).hi < ((s3[0]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h3 0) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000000010D0E

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000000030507
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v7 : Box := ⟨⟨0,484⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v8 : Box := ⟨⟨1198,1682⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v9 : Box := ⟨⟨2396,2880⟩,⟨0,722⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v10 : Box := ⟨⟨0,960⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v11 : Box := ⟨⟨1920,2880⟩,⟨1198,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v12 : Box := ⟨⟨0,722⟩,⟨2396,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v13 : Box := ⟨⟨1198,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v14 : Box := ⟨⟨1198,1682⟩,⟨0,480⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v15 : Box := ⟨⟨0,225⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v16 : Box := ⟨⟨1457,1525⟩,⟨0,147⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v17 : Box := ⟨⟨2812,2880⟩,⟨575,722⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v18 : Box := ⟨⟨2261,2141⟩,⟨1773,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v19 : Box := ⟨⟨1198,1078⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v20 : Box := ⟨⟨1198,1682⟩,⟨481,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v21 : Box := ⟨⟨0,484⟩,⟨0,95⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v22 : Box := ⟨⟨0,557⟩,⟨1430,1525⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v23 : Box := ⟨⟨0,722⟩,⟨2785,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v24 : Box := ⟨⟨0,484⟩,⟨0,94⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v25 : Box := ⟨⟨0,557⟩,⟨1431,1525⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v26 : Box := ⟨⟨0,722⟩,⟨2786,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v27 : Box := ⟨⟨0,361⟩,⟨2786,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v28 : Box := ⟨⟨1697,1682⟩,⟨481,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v29 : Box := ⟨⟨506,491⟩,⟨1431,1449⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v30 : Box := ⟨⟨0,51⟩,⟨2862,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v31 : Box := ⟨⟨362,722⟩,⟨2786,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v32 : Box := ⟨⟨0,484⟩,⟨0,68⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v33 : Box := ⟨⟨0,147⟩,⟨1457,1525⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v34 : Box := ⟨⟨2790,2880⟩,⟨1198,1297⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v35 : Box := ⟨⟨575,722⟩,⟨2812,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v36 : Box := ⟨⟨1704,1794⟩,⟨2184,2283⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v37 : Box := ⟨⟨3072,722⟩,⟨2812,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v38 : Box := ⟨⟨1704,(-646)⟩,⟨2184,2283⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
def initial : Vector Box 7 := ⟨#[v0,v1,v2,v3,v4,v5,v6],rfl⟩
private def e1 : List (Edit 7) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 0 3 .y 1198,.pair 2 4 .y 1198,.pair 3 5 .y 1198,.pair 5 6 .x 1198,.pair 0 1 .x 1198,.pair 0 3 .y 1198]
private def s1 : Vector Box 7 := ⟨#[v7,v8,v9,v10,v11,v12,v13],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def b2 : Vector Box 7 := ⟨#[v7,v14,v9,v10,v11,v12,v13],rfl⟩
private theorem bc2 : lowerBranch s1 1 .y 480 = b2 := by decide +kernel
private def e3 : List (Edit 7) := [.pair 0 1 .x 1457,.pair 1 2 .x 1355,.pair 1 2 .y 575,.pair 4 2 .x 739,.pair 2 4 .y 1198,.pair 6 4 .x 1063]
private def s3 : Vector Box 7 := ⟨#[v15,v16,v17,v10,v18,v12,v19],rfl⟩
private theorem c3 : e3.foldl (perform 1536) b2 = s3 := by decide +kernel
private theorem n2 : ¬ ∃ p : Fin 7 → Point, fits b2 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h3 := edits_sound h0 hd e3
  rw [c3] at h3
  have inv : ((s3[4]).span .x).hi < ((s3[4]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h3 4) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b4 : Vector Box 7 := ⟨#[v7,v20,v9,v10,v11,v12,v13],rfl⟩
private theorem bc4 : upperBranch s1 1 .y 480 = b4 := by decide +kernel
private def e5 : List (Edit 7) := [.pair 3 1 .x 956,.pair 3 5 .y 1353,.pair 0 3 .y 1353,.pair 3 1 .x 1123,.pair 3 5 .y 1355,.pair 0 3 .y 1430,.pair 3 1 .x 1125,.pair 3 5 .y 1355]
private def s5 : Vector Box 7 := ⟨#[v21,v20,v9,v22,v11,v23,v13],rfl⟩
private theorem c5 : e5.foldl (perform 1536) b4 = s5 := by decide +kernel
private def e6 : List (Edit 7) := [.pair 0 3 .y 1431,.pair 3 5 .y 1355]
private def s6 : Vector Box 7 := ⟨#[v24,v20,v9,v25,v11,v26,v13],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def b7 : Vector Box 7 := ⟨#[v24,v20,v9,v25,v11,v27,v13],rfl⟩
private theorem bc7 : lowerBranch s6 5 .x 361 = b7 := by decide +kernel
private def e8 : List (Edit 7) := [.pair 5 3 .x 506,.pair 3 5 .y 1431,.pair 3 1 .x 1191]
private def s8 : Vector Box 7 := ⟨#[v24,v28,v9,v29,v11,v30,v13],rfl⟩
private theorem c8 : e8.foldl (perform 1536) b7 = s8 := by decide +kernel
private theorem n7 : ¬ ∃ p : Fin 7 → Point, fits b7 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h8 := edits_sound h0 hd e8
  rw [c8] at h8
  have inv : ((s8[1]).span .x).hi < ((s8[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h8 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b9 : Vector Box 7 := ⟨#[v24,v20,v9,v25,v11,v31,v13],rfl⟩
private theorem bc9 : upperBranch s6 5 .x 361 = b9 := by decide +kernel
private def e10 : List (Edit 7) := [.pair 3 5 .x 506,.pair 5 6 .x 1198,.pair 6 5 .y 597,.pair 0 3 .y 1457,.pair 3 5 .x 575,.pair 3 5 .y 1355,.pair 6 4 .x 1086,.pair 4 6 .y 986]
private def s10 : Vector Box 7 := ⟨#[v32,v20,v9,v33,v34,v35,v36],rfl⟩
private theorem c10 : e10.foldl (perform 1536) b9 = s10 := by decide +kernel
private def e11 : List (Edit 7) := [.pair 6 5 .x 1368]
private def s11 : Vector Box 7 := ⟨#[v32,v20,v9,v33,v34,v37,v38],rfl⟩
private theorem c11 : e11.foldl (perform 1536) s10 = s11 := by decide +kernel
private theorem n9 : ¬ ∃ p : Fin 7 → Point, fits b9 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h10 := edits_sound h0 hd e10
  rw [c10] at h10
  have h11 := edits_sound h10 hd e11
  rw [c11] at h11
  have inv : ((s11[5]).span .x).hi < ((s11[5]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h11 5) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private theorem n4 : ¬ ∃ p : Fin 7 → Point, fits b4 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h5 := edits_sound h0 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  rcases branch_choice h6 5 .x 361 with hb | hb
  · rw [bc7] at hb
    exact n7 ⟨p,hb,hd⟩
  · rw [bc9] at hb
    exact n9 ⟨p,hb,hd⟩
theorem impossible : ¬ ∃ p : Fin 7 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  rcases branch_choice h1 1 .y 480 with hb | hb
  · rw [bc2] at hb
    exact n2 ⟨p,hb,hd⟩
  · rw [bc4] at hb
    exact n4 ⟨p,hb,hd⟩
end CirclePackingQuarter.C0000000000030507

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C0000000000050705
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 7 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x10000,0x18010,0x0,0x8000,0x10,0x8010,0x5000400030002000100000000078000000780077f0780095c008403,0x10010,0x700060f00095c008404,0x18000,0x900060000095c008405,0x8018,0x10018,0x18018,0xd000c000a0007000b0004077f0f00095b0f00077f0780095c000613,0x18]
private def page1 : Pages := .page #[0x500fe00ff00d6003d00e90000008e0ae50b740b630950038e00841b,0xf001000c80038e00841c,0xee001600fc001400ec00eb15c51680124716800b3300f60b3a00880b,0xc401020c2a0b3a00880c,0x1b010200000b3a00880d,0x10400c4000d010100ee00d60b390c2a077f08f215c50b740b0c00081b,0xff01050ae50b0c00081d,0x3f00f7000500fe00f100f0048306880000008e15630c800a0e008a13,0x24010716800a0e008a14,0x3d01070b630a0e008a15,0x10400c400f5002b010600f30b390c2a1589168015f1127a0416000833,0x16010a16800416000834,0xf8010b0106001600f500c41075126a15f1168015890c2a0a5c008c23,0x2b010c16800a5c008c24,0x104010c0b390a5c008c25,0x10e002b0109002400f800f71595168015711680107506880bf2000c2b]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x1b007e00000ada00880d,0x800074000d007d0070006f0ad90c56077f09da158d0b880afa00081b,0x16008116800afa00081c,0x3200810a950afa00081d,0x8000740075002b008300720ad90c5614dd1680158f145a02da000833,0x160084168002da000834,0x7700850083001600750074106113a6158f168014dd0c560a50008c23,0x2b008616800a50008c24,0x8000860ad90a50008c25,0x1b007f000d007d007900820000017c077f09da11630b8606d600021b,0x3200890a9506d600021d,0xd007d003d00250032007b077f09da0b630d240a9500f20a96000613,0x82008b0b860a96000614,0x5008c00320082003d007d000000f00a950b860b6309da035200841b,0x25008d0d24035200841c,0x830016008a00140080007f158f1680116b16800ad9017c0ade00880b]
private def page4 : Pages := .page #[0x17f0168000501720161016004d705be0000005415fb0c060a88008a13,0x24018016800a88008a14,0x16c01800b870a88008a15,0x17801650166002b017b01630ba30c0015ff1680163911ba0516000833,0x16018316800516000834,0x1690184017b00160166016510c5116a1639168015ff0c000a8a008c23,0x2b018516800a8a008c24,0x17801850ba30a8a008c25,0x187002b0182002401690168162d1680160f168010c505be0bfc000c2b,0x1840188116a0bfc000c2c,0x17f018804d70bfc000c2d,0x9016b016c0181000301720000007e0b870bf80000005400be000013,0x5018b000000be000015,0x50172018c016e016c016b0000005400bd02ee0b87007e0ba2008403,0x181018d0bf80ba2008404,0x9018d00000ba2008405]
private def page5 : Pages := .branch page3 page4
private def page6 : Pages := .branch page2 page5
private def page7 : Pages := .page #[0x3f00210005003900260025048307800000015412b70d24095c008a13,0x3d00400b63095c008a15,0x3f0021003200360041000c048307800a950bea14bf0f000970008a1b,0x24004216800970008a1c,0x2d002b004100240029002112b7168014bf16800eff07800b62000c2b,0x3f004404830b62000c2d,0x45002800370016002d002c0fe51680152b168012b70d240a04008c23,0x2b004616800a04008c24,0x1c0046095b0a04008c25,0x48002b0041002400450021135f168014bf16800fe507800b94000c2b,0x3f004904830b94000c2d,0x37001600150014001c0034152b16800eff1680095b03c8095c00880b,0x47004b0c7c095c00880c,0x1c0047000d004300370036095b0c7c077f0d10152b0bea0ae800081b,0x16004d16800ae800081c,0x32004d0a950ae800081d]
private def page8 : Pages := .page #[0x24013f16800a6e008a14,0x12e013f0b7b0a6e008a15,0x13a010d0128002b013c01260b750c2415cb1680160111e004ae000833,0x160142168004ae000834,0x12b0143013c00160128010d107711d21601168015cb0c240a5e008c23,0x2b014416800a5e008c24,0x13a01440b750a5e008c25,0x146002b01410024012b012a15d3168015e91680107705ec0bfa000c2b,0x143014711d20bfa000c2c,0x13e014704bb0bfa000c2d,0x5013400030130012e012d0000007e000003640b7b00ea0b82008403,0x140014a0c120b82008404,0x9014a00000b82008405,0xd01370009014b01350130077f08cc000000900af103640826000603,0x120014d0b700826000604,0x1b0139000d013701320120000000ae077f08cc12f90b70082600021b]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .page #[0x3f00b5000500ba00b300b204830726000000c014fd0ce609a0008a13,0x2400c0168009a0008a14,0x3d00c00b6309a0008a15,0xb600ac00bf001600ae00871069130c15bf168015530c300a56008c23,0x2b00c316800a56008c24,0xaa00c30b030a56008c25,0xc5002b00c2002400b600b51559168015031680106907260be8000c2b,0xac00c6130c0be8000c2c,0x3f00c604830be8000c2d,0x500ba0003003a003d00b8000000c0000003c00b6301820b64008403,0xc100c90ce00b64008404,0x1b00a9000d00bd00a700930000012c077f096011bf0b76077a00021b,0xbb00cb0ab5077a00021d,0xd00bd003d00c100bb00ba077f09600b630ce00ab500c00ab8000613,0x9300cd0b760ab8000614,0x500cd00000ab8000615]
private def page11 : Pages := .page #[0x19d01ab001b019c01a0019a0baf0bee00000046164315a4013800080b,0x1601c01680013800080c,0x1a0001601ba01c1019d019c1643168013ef15480baf00460bb800880b,0x1ab01c20bee0bb800880c,0x1b01c200000bb800880d,0x1c401ab01b801bf01a0019f0bb70bee079f07fc16430b5e0b3200081b,0x1601c516800b3200081c,0x1bd01c50b3d0b3200081d,0x1c7001601bd01c601c401bf166f16800b3d0b4e0bb707fc042200881b,0x1ab01c80bee042200881c,0x1b801c8079f042200881d,0x1a7002401b401a601a401bc165316800baf0bce051100200530000a13,0x501cb00000530000a15,0x1cc01ae000501bc01a701a6052f05520000002016530bce0ac0008a13,0x2401cd16800ac0008a14,0x1b401cd0baf0ac0008a15]
private def page12 : Pages := .branch page10 page11
private def page13 : Pages := .branch page9 page12
private def page14 : Pages := .branch page6 page13
private def page15 : Pages := .page #[0x18028,0x28,0x8028,0x220021000500100020000700000780000005a40eff0f00095c008a13,0x10028,0x2400231680095c008a14,0xa0023095b095c008a15,0x18030,0x30,0x8030,0x290028001f0016002700190eff168012b716800eff0f00095c008c23,0x10030,0x2b002a1680095c008c24,0x1c002a095b095c008c25,0x5001000030002000a0008000005a400000780095b05a4095c008403,0x25002e0d24095c008404]
private def page16 : Pages := .page #[0x16011f16800b1000081c,0x119011f0aed0b1000081d,0x3f01100005011801090108048306780000008615710c720a1a008a13,0x24012216800a1a008a14,0x3d01220b630a1a008a15,0x11e010d010e002b0121010b0b6f0c241595168015fd126a04a0000833,0x160125168004a0000834,0xf8012601210016010e010d107511e015fd168015950c240a5c008c23,0x11e01270b6f0a5c008c25,0x128002b0124002400f8011015cb1680157d1680107506780bf4000c2b,0x126012911e00bf4000c2c,0x3f012904830bf4000c2d,0x5011800030114003d011200000086000003780b63010e0b7c008403,0x123012c0c660b7c008404,0x9012c00000b7c008405,0xd011b0009012d01190114077f08e4000000ea0aed0378080c000603]
private def page17 : Pages := .branch page15 page16
private def page18 : Pages := .page #[0x87009f0c300ae400880c,0x1b009f00000ae400880d,0xa100870098002b009400960ae30c30152d1680159f13960300000833,0x1600a216800300000834,0x7700a3009400160098008710611380159f1680152d0c300a50008c23,0xa100a40ae30a50008c25,0x1b00a0000d009e009a00930000014c077f099e11770b76072a00021b,0x3200a60a95072a00021d,0x94001600a7001400a100a0159f168011bf16800ae3014c0b0400880b,0x8700a80c300b0400880c,0x1b00a800000b0400880d,0xaa008700a5002b009400a30b030c3015331680159f13800374000833,0x1600ab16800374000834,0x7700ac0094001600a500871061130c159f168015330c300a50008c23,0xaa00ad0b030a50008c25,0xae002b00410024007700211553168014bf1680106107800bde000c2b]
private def page19 : Pages := .page #[0x196019e0b210b2200081d,0x1a000160196019f019d0198164316800b210b5e0baf083203d200881b,0x18601a10bf603d200881c,0x1820024018f0181017f0195160f16800ba10bf804d700400512000a13,0x501a300000512000a15,0x1a4018900050195018201810511056e00000040160f0bf80ab2008a13,0x2401a516800ab2008a14,0x18f01a50ba10ab2008a15,0x19d01860187002b01a001840baf0bf6162d16801643116a0530000833,0x1601a816800530000834,0x18a01a901a000160187018610d3115016431680162d0bf60a92008c23,0x2b01aa16800a92008c24,0x19d01aa0baf0a92008c25,0x1ac002b01a70024018a0189164116801653168010d3056e0bfe000c2b,0x1a901ad11500bfe000c2c,0x1a401ad05110bfe000c2d]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .branch page17 page20
private def page22 : Pages := .page #[0x560028005f001600540053101f1680158b1680137f0c5c0a28008c23,0x2b006016800a28008c24,0x1c0060095b0a28008c25,0x62002b00410024005600211383168014bf1680101f07800b9e000c2b,0x3f006304830b9e000c2d,0x1b005c000d005a0015005e00000300077f0a140eff0b8a068000021b,0x3200650a95068000021d,0xd005a003d002500320058077f0a140b630d240a9501020a96000613,0x5e00670b8a0a96000614,0x500680032005e003d005a000000f40a950b8a0b630a14034400841b,0x2500690d24034400841c,0x5f001600660014001c005c158b168011151680095b03000ab400880b,0x61006b0c580ab400880c,0x1b006b00000ab400880d,0x6d0061000d006a005f005e0ab30c58077f09e0158b0b8a0af800081b,0x16006e16800af800081c]
private def page23 : Pages := .page #[0x24015f16800a7a008a14,0x14c015f0b810a7a008a15,0x15801450146002b015a01430b7f0c2215d31680162511d204c6000833,0x160162168004c6000834,0x1490163015a00160146014510b511ba1625168015d30c220a80008c23,0x2b016416800a80008c24,0x15801640b7f0a80008c25,0x166002b016100240149014815ff168015fb168010b505d80bfc000c2b,0x163016711ba0bfc000c2c,0x15e016704c90bfc000c2d,0x501520003014e014c014b0000005a0000034a0b8100900b88008403,0x160016a0c060b88008404,0x9016a00000b88008405,0xd015c0009016b0153014e077f08740000007e0b15034a0882000603,0x120016d0b700882000604,0x1b0157000d015c01500120000000a2077f087413170b70088200021b]
private def page24 : Pages := .branch page22 page23
private def page25 : Pages := .page #[0xdc00df12860be8000c2c,0x500ce0003003a003d00ca000000be000003c00b63017c0b64008403,0xd900e10cde0b64008404,0x1b00d3000d00d100cc00d6000000fa077f095a122f0b74078200021b,0xcf00e30ab7078200021d,0xd00d1003d00d900cf00ce077f095a0b630cde0ab700be0aba000613,0xd600e50b740aba000614,0x500e500000aba000615,0x500e600e700d6003d00d1000000ba0ab90b740b63095a038e00841b,0xd900e80cde038e00841c,0xd7001600e4001400d400d315c31680123916800b2f00fa0b3400880b,0xc400ea0c2a0b3400880c,0x1b00ea00000b3400880d,0xec00c4000d00e900d700d60b330c2a077f095015c30b740b0c00081b,0xe700ed0ab90b0c00081d,0x3f00e0000500e600da00d90483069e000000ba15050cde0a00008a13]
private def page26 : Pages := .branch page24 page25
private def page27 : Pages := .branch page21 page26
private def page28 : Pages := .branch page14 page27
private def page29 : Pages := .page #[0xf000e0f00095c000614,0x5000e0000095c000615,0x10008,0x18020,0x8,0x8008,0x20,0x8020,0x17001600150014001300120eff16800eff1680077f0780095c00880b,0x10020,0x1900180f00095c00880c,0x18008,0x1b00180000095c00880d,0x1c0019000d000c0017000f095b0f00077f0f000eff0f00095c00081b,0x16001d1680095c00081c,0x11001d095b095c00081d]
private def page30 : Pages := .page #[0x10b010f126a0bf2000c2c,0x500fe0003003a003d00fa0000008e000003c00b63011c0b64008403,0x10801110c720b64008404,0xd01010009011200ff003a077f08f20000010e0ae503c007fc000603,0xd601130b7407fc000604,0x1b0103000d010100fc00d6000000f0077f08f212470b7407fc00021b,0xff01150ae507fc00021d,0xd0101003d010800ff00fe077f08f20b630c720ae5008e0aee000613,0xd601170b740aee000614,0x5011700000aee000615,0x50118011900d6003d0101000000860aed0b740b6308f2038e00841b,0x108011a0c72038e00841c,0x1060016011600140104010315f1168012e116800b3900f00b7000880b,0x10d011c0c240b7000880c,0x1b011c00000b7000880d,0x11e010d000d011b010600d60b6f0c24077f08e415f10b740b1000081b]
private def page31 : Pages := .branch page29 page30
private def page32 : Pages := .page #[0x87008f0c300ade00880c,0x1b008f00000ade00880d,0x910087000d008e008300820add0c30077f09d2158f0b860b0a00081b,0x16009216800b0a00081c,0x3200920a950b0a00081d,0x9100870088002b009400850add0c3015291680159f13a602ea000833,0x160095168002ea000834,0x770096009400160088008710611396159f168015290c300a50008c23,0x9100970add0a50008c25,0x1b0090000d008e008a009300000152077f09d2116b0b7606e200021b,0x3200990a9506e200021d,0xd008e003d00250032008c077f09d20b630d240a9500f00a96000613,0x93009b0b760a96000614,0x5009c00320093003d008e000000e00a950b760b6309d2038600841b,0x25009d0d24038600841c,0x940016009a001400910090159f1680117716800add01520ae400880b]
private def page33 : Pages := .page #[0xd017d0009018e0173016e077f0840000000560b1b02ee08b4000603,0x17a01900b6208b4000604,0x1b0177000d017d0170017a0000005c077f084013970b6208b400021b,0x17301920b1b08b400021d,0xd017d018f018101730172077f08400ba10bf80b1b00540b22000613,0x17a01940b620b22000614,0x5019400000b22000615,0x501950196017a018f017d000000400b210b620ba1084003c600841b,0x18101970bf803c600841c,0x1780186001b0177017b00140ba30bf60000005c1639168000dc00080b,0x160199168000dc00080c,0x17b00160193019a017801771639168013cf15a40ba3005c0bb000880b,0x186019b0bf60bb000880c,0x1b019b00000bb000880d,0x19d0186000d0198017b017a0baf0bf6077f083216390b620b2200081b,0x16019e16800b2200081c]
private def page34 : Pages := .branch page32 page33
private def page35 : Pages := .branch page31 page34
private def page36 : Pages := .page #[0x3f00210032004e00410043048307800a950b9814bf0d1009ae008a1b,0x240050168009ae008a1c,0x4a0028004f00160048004710171680157d1680135f0c7c0a24008c23,0x2b005216800a24008c24,0x1c0052095b0a24008c25,0x54002b00410024004a0021137f168014bf1680101707800b9c000c2b,0x3f005504830b9c000c2d,0xd0051003d002500320039077f0cd20b630d240a9501540a96000613,0x4e00570b980a96000614,0x500580032004e003d0051000001020a950b980b630cd2031000841b,0x2500590d24031000841c,0x4f001600150014001c004c157d16800eff1680095b0320095c00880b,0x53005b0c5c095c00880c,0x1c0053000d005a004f004e095b0c5c077f0a14157d0b980af600081b,0x16005d16800af600081c,0x32005d0a950af600081d]
private def page37 : Pages := .page #[0x135014f0af1082600021d,0xd0137014c014001350134077f08cc0b810c120af1007e0b16000613,0x12001510b700b16000614,0x5015100000b16000615,0x5015201530120014c01370000005a0b150b700b8108cc039a00841b,0x14001540c12039a00841c,0x13c001601500014013a013916011680131716800b7500ae0b8000880b,0x14501560c220b8000880c,0x1b015600000b8000880d,0x1580145000d0155013c01200b7f0c22077f087816010b700b1000081b,0x15301590b150b1000081d,0x15a00160153012001580155162516800b150b700b7f087803ae00881b,0x145015b0c2203ae00881c,0x1410024014c0140013e015215e916800b810c1204bb005a04ca000a13,0x5015d000004ca000a15,0x15e0148000501520141014004c905d80000005a15e90c120a7a008a13]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .page #[0x500ce00cf0093003d00bd000000be0ab70b760b630960038600841b,0xc100d00ce0038600841c,0xbf001600cc001400aa00a915bf1680122f16800b03012c0b3000880b,0xc400d20c2a0b3000880c,0x1b00d200000b3000880d,0xd400c4000d00d100bf00930b2f0c2a077f095a15bf0b760b0c00081b,0x1600d516800b0c00081c,0xcf00d50ab70b0c00081d,0x3f00c7000500ce00c200c104830724000000be15030ce009a2008a13,0x2400d8168009a2008a14,0x3d00d80b6309a2008a15,0xd400c400c5002b00d700ac0b2f0c2a1559168015c3130c03fa000833,0x1600db168003fa000834,0xc800dc00d7001600c500c4106b128615c3168015590c2a0a56008c23,0xd400dd0b2f0a56008c25,0xde002b00da002400c800c71585168015051680106b07240be8000c2b]
private def page40 : Pages := .page #[0x1ca01ab01ac002b01c701a90bc10bee16411680166f11500554000833,0x1601d016800554000834,0x1af01d101c7001601ac01ab110f112c166f168016410bee0ab0008c23,0x2b01d216800ab0008c24,0x1ca01d20bc10ab0008c25,0x1cf002401d4002b01cc01d1166f168016711680052f112c0bfe000a33,0x1ae01d505520bfe000a34,0x1af01d5110f0bfe000a35,0x1d701ae1d0d055200002e]
private def page41 : Pages := .branch page39 page40
private def page42 : Pages := .branch page38 page41
private def page43 : Pages := .branch page35 page42
private def page44 : Pages := .page #[0xd000c000a002500110010077f0f00095b0d24095b05a40a96000613,0x1e00300d240a96000614,0x5003000000a96000615,0x1f001600150014001c001a12b716800eff1680095b05a4095c00880b,0x2c00330d24095c00880c,0x1c002c000d000c001f001e095b0d24077f0f0012b70d240a9600081b,0x16003516800a9600081c,0x3200350a950a9600081d,0xd000c000a002500320031077f0f00095b0d240a95028e0a96000613,0x3600380bea0a96000614,0x3c0000001,0x500390003003a000a002f00000154000003c0095b03c80b64008403,0x25003b0d240b64008404,0x9003b00000b64008405,0x260024003d00250022003912b716800b630d24000001540484000a13,0x5003e00000484000a15]
private def page45 : Pages := .page #[0x120012f0b70080c000604,0x1b011d000d011b01160120000000b4077f08e412e10b70080c00021b,0x11901310aed080c00021d,0xd011b012e012301190118077f08e40b7b0c660aed00860af2000613,0x12001330b700af2000614,0x5013300000af2000615,0x5013401350120012e011b0000007e0af10b700b7b08e4039a00841b,0x12301360c66039a00841c,0x121001601320014011e011d15fd168012f916800b6f00b40b7600880b,0x10d01380c240b7600880c,0x1b013800000b7600880d,0x13a010d000d0137012101200b750c24077f08cc15fd0b700b1000081b,0x135013b0af10b1000081d,0x1240024012e0123003f0134157d16800b7b0c660483007e04bc000a13,0x5013d000004bc000a15,0x13e012a000501340124012304bb05ec0000007e157d0c660a6e008a13]
private def page46 : Pages := .branch page44 page45
private def page47 : Pages := .page #[0xac00af130c0bde000c2c,0x3f00b00005009c004100250483072e000000e014bf0d24099a008a13,0x2400b11680099a008a14,0x3d00b10b63099a008a15,0xae002b00b30024007700b01553168014fd16801061072e0be6000c2b,0xac00b4130c0be6000c2c,0x3f00b404830be6000c2d,0x5009c0003003a003d003c000000e0000003c00b6301c00b64008403,0xb200b70ce60b64008404,0xd009e003d00b20032009c077f099e0b630ce60a9500e00ab6000613,0x9300b90b760ab6000614,0x500b900000ab6000615,0x500ba00bb0093003d009e000000c00ab50b760b63099e038600841b,0xb200bc0ce6038600841c,0xaa0087000d00bd009400930b030c30077f0960159f0b760b0a00081b,0xbb00be0ab50b0a00081d]
private def page48 : Pages := .page #[0x9018e018f01a6018c0195000000560ba10bce00bd0040021c000013,0x501b00000021c000015,0x5019501b10191018f018e00000040021b02ae0ba100560bb0008403,0x1a601b20bce0bb0008404,0x901b200000bb0008405,0xd01a2000901b301960191077f08240000001e0b2102ae08ce000603,0x19f01b50b5e08ce000604,0x196019f01b101b6000d01b30b210b5e021b0290077f001e07a0008603,0x901b7000007a0008605,0x1b019c01b801a20193019f00000046079f082413cf0b5e08ce00021b,0x19601b90b2108ce00021d,0x1b801a201b401a601960195079f08240baf0bce0b2100400b3e000613,0x19f01bb0b5e0b3e000614,0x501bb00000b3e000615,0x501bc01bd019f01b401a2000000200b3d0b5e0baf082403d200841b,0x1a601be0bce03d200841c]
private def page49 : Pages := .branch page47 page48
private def page50 : Pages := .branch page46 page49
private def page51 : Pages := .page #[0x32006e0a950af800081d,0x6d00610062002b007000280ab30c5813831680158d16800226000833,0x16007116800226000834,0x64007200700016006200611021145a158d168013830c580a2a008c23,0x2b007316800a2a008c24,0x6d00730ab30a2a008c25,0x75002b004100240064002114dd168014bf1680102107800bde000c2b,0x3f007604830bde000c2d,0x1b006c000d006a0066006f000001a4077f09e011150b8806ce00021b,0x3200780a9506ce00021d,0xd006a003d002500320068077f09e00b630d240a9500f40a96000613,0x6f007a0b880a96000614,0x5007b0032006f003d006a000000f20a950b880b6309e0034a00841b,0x25007c0d24034a00841c,0x70001600790014006d006c158d1680116316800ab301a40ada00880b,0x74007e0c560ada00880c]
private def page52 : Pages := .page #[0x153016f0b15088200021d,0xd015c016c016001530152077f08740b870c060b15005a0b1c000613,0x12001710b700b1c000614,0x5017100000b1c000615,0x5017201730120016c015c000000540b1b0b700b870874039a00841b,0x16001740c06039a00841c,0x15a0016017000140158015716251680139716800b7f00a20ba400880b,0x16501760c000ba400880c,0x1b017600000ba400880d,0x1780165000d0175015a01200ba30c00077f086c16250b700b1e00081b,0x16017916800b1e00081c,0x17301790b1b0b1e00081d,0x17b00160173017a01780175163916800b1b0b620ba3086c03c000881b,0x165017c0c0003c000881c,0x1610024016c0160015e017215fb16800b870c0604c9005404d8000a13,0x5017e000004d8000a15]
private def page53 : Pages := .branch page51 page52
private def page54 : Pages := .page #[0x2400ef16800a00008a14,0x3d00ef0b630a00008a15,0xec00c400de002b00ee00dc0b330c2a1585168015c512860406000833,0x1600f216800406000834,0xc800f300ee001600de00c4106b127a15c5168015850c2a0a56008c23,0xec00f40b330a56008c25,0xf5002b00f1002400c800e01589168015631680106b069e0bf2000c2b,0xf300f6127a0bf2000c2c,0x3f00f604830bf2000c2d,0x500e60003003a003d00e2000000ba000003c00b63017a0b64008403,0xf000f90c800b64008404,0x1b00eb000d00e900e400d6000000f6077f095012390b74078e00021b,0xe700fb0ab9078e00021d,0xd00e9003d00f000e700e6077f09500b630c800ab900ba0ae6000613,0xd600fd0b740ae6000614,0x500fd00000ae6000615]
private def page55 : Pages := .branch page53 page54
private def page56 : Pages := .branch page50 page55
private def page57 : Pages := .branch page43 page56
private def page58 : Pages := .branch page28 page57
private def data1 : Reader 7 := page58.read (by decide)
private def assumptions1 : List (Fact 7) := [(.bound 0 (.pos .x) 480)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part1_240 : Segment initial assumptions1 data1 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part1_288 : Segment initial assumptions1 data1 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part1_336 : Segment initial assumptions1 data1 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part1_384 : Segment initial assumptions1 data1 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part1_432 : Segment initial assumptions1 data1 432 473 := segment_of_test 432 41 (by decide +kernel)
private theorem leaf1 (p : Fin 7 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 0) (.pos .x) 480) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=472) hs hd ?_ (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 (append_segment part1_144 part1_192))) (append_segment (append_segment part1_240 part1_288) (append_segment part1_336 (append_segment part1_384 part1_432)))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
private def page59 : Pages := .page #[0x2c003f0d24097800880c,0x1b003f0000097800880d,0x41002c003e000c0037003609770d2408c90f00152b0bea0aa400081b,0x16004216800aa400081c,0x3200420a950aa400081d,0x29002800440016002d002c0eff16801539168012b70d24095c008c23,0x4100450977095c008c25,0x320043003a0002003e002f0a950bdc03c1078008c903c808d8008603,0x90047000008d8008605,0x48000c000a00250032003908d70f00095b0d240a9501540a96000613,0x4300490bdc0a96000614,0x12c0000031,0x29004b003200430046000c0eff12c00a950bdc12d30f0008c8008c1b,0x2b004c168008c8008c1c,0x46002b002600240029002112d3168012b716800eff07800b62000c2b,0x4b004e12c00b62000c2c]
private def page60 : Pages := .branch page0 page59
private def page61 : Pages := .page #[0x51005f00b00b5c00041c,0x52005f0b2b0b5c00041d,0x610051168700b0000016]
private def page62 : Pages := .branch page15 page61
private def page63 : Pages := .branch page60 page62
private def page64 : Pages := .page #[0x48004d000a00250032004a08d70db8095b0d240a9501460b2c000613,0x4300500bdc0b2c000614,0x5005000000b2c000615,0x41002c0048004d0044004309770d2408d70db815390bdc0b3200081b,0x16005316800b3200081c,0x5200530b2b0b3200081d,0x22004f00050051002600250000075e000000b012b70d240976008a13,0x24005616800976008a14,0xa0056095b0976008a15,0x29004b005200540046004d0eff12c00b2b0b4e12d30db8094c008c1b,0x2b00591680094c008c1c,0x50051003a0002000a002f000000b003c10780095b03c8095c008403,0x57005b0d0a095c008404,0x520054003a00020048005c0b2b0b4e03c1078008d703ae0952008603,0x9005d00000952008605,0xa0057005e005a00050054095b0d0a09510d3400000b4e0b5c00041b]
private def page65 : Pages := .branch page29 page64
private def page66 : Pages := .page #[0xd000c000a002500110010077f0f00095b0d24095b05a40a96000613,0x1e00300d240a96000614,0x5003000000a96000615,0x1f001600150014001c001a12b716800eff1680095b05a4095c00880b,0x2c00330d24095c00880c,0x1c002c000d000c001f001e095b0d24077f0f0012b70d240a9600081b,0x16003516800a9600081c,0x3200350a950a9600081d,0xd000c000a002500320031077f0f00095b0d240a95028e0a96000613,0x3600380bea0a96000614,0x3c1008001,0x1b00340009002f00150002000003c8000003c80eff07800b62000203,0x3a003b03c10b62000205,0x320036003a0002000d002f0a950bea03c10780077f03c808ca008603,0x9003d000008ca008605,0x370016003c0014001c0034152b16800f231680095b03c8097800880b]
private def page67 : Pages := .branch page65 page66
private def page68 : Pages := .branch page63 page67
private def data2 : Reader 7 := page68.read (by decide)
private def assumptions2 : List (Fact 7) := [(.bound 0 (.neg .x) (-481)),(.bound 6 (.pos .x) 2400)]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 99 := segment_of_test 96 3 (by decide +kernel)
private theorem leaf2 (p : Fin 7 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 0) (.neg .x) (-481)) (hl2 : Upper (p 6) (.pos .x) 2400) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=98) hs hd ?_ (append_segment part2_0 (append_segment part2_48 part2_96)) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page69 : Pages := .page #[0xf800fe0b190b0a00081d,0xf800ff0100001600e300ec0b190b76162316800d8f0b0203ba008623,0xfd01010a5103ba008625,0x2200e8000500f700e600e5000003aa0000008e15cd0b1e0b6c008a13,0x24010316800b6c008a14,0xf501030a730b6c008a15,0x102000c0105002400f800e80e0b0f0015df16800b1903aa088200062b,0xff01060b76088200062c,0xed002b0102000c00ea00ff155f16800e0b0f0013130b760882000c1b,0xf801080b190882000c1d,0x10900280100001600ed00ec139b168016231680155f0b020ba4008c23,0x2b010a16800ba4008c24,0xfd010a0a510ba4008c25,0x1b00fc000900f400f000ef000000b0000000aa106305e20bfa000203,0xfa010d11be0bfa000204,0xf2010d047d0bfa000205]
private def page70 : Pages := .branch page0 page69
private def page71 : Pages := .page #[0x5006c003a007e006a0069000000e403c1065a0a2702fc0a2c008403,0x7700800bac0a2c008404,0x9008000000a2c008405,0x75000c00820077006d006c0ce90f000a2b0bac0af700e40afa000613,0x7200830bc80afa000614,0x5008300000afa000615,0x730016007f00500070006f15af16800f5f11f8099f017a09a600880b,0x4d00860b1a09a600880c,0x1b0086000009a600880d,0x88004d0075000c0073007209a50b1a0ce90f0015af0bc80abc00081b,0x16008916800abc00081c,0x8500890af90abc00081d,0x85008a008b00160075004d0af90bc415b516800ce90b1a0352008623,0x88008c09a50352008625,0x22007a000500840078007700000494000000ce14fb0bac0b16008a13,0x24008e16800b16008a14]
private def page72 : Pages := .branch page70 page71
private def page73 : Pages := .page #[0x2c003f0d24097800880c,0x1b003f0000097800880d,0x41002c003e000c0037003609770d2408c90f00152b0bea0aa400081b,0x16004216800aa400081c,0x3200420a950aa400081d,0x29002800440016002d002c0eff16801539168012b70d24095c008c23,0x4100450977095c008c25,0x320043003a0002003e002f0a950bdc03c1078008c903c808d8008603,0x90047000008d8008605,0x48000c000a00250032003908d70f00095b0d240a9501540a96000613,0x4300490bdc0a96000614,0x12c1008031,0x4b0028004400160046002c12c116801539168012d30d240b66008c23,0x2b004c16800b66008c24,0x41004c09770b66008c25,0x41004d001b00400044001409770b1a000003ac15391680048800080b]
private def page74 : Pages := .page #[0x13f012c013a000c011f011e0a6b0ad40e4b0f00162f0b700b1600081b,0x16014016800b1600081c,0x13801400b310b1600081d,0x138014101420016013a012c0b310b6a164716800e4b0ad40400008623,0x13f01430a6b0400008625,0x12600240135012501230137162316800ab10ae0006d003e021c000a13,0x501450000021c000a15,0x14601280005013701260125021b02d20000003e16230ae00ba8008a13,0x24014716800ba8008a14,0x13501470ab10ba8008a15,0x144000c01490024013801280e6b0f00165916800b3102d208dc00062b,0x141014a0b6a08dc00062c,0x146014b013801410149000c021b028e0b310b6a16590f000790008a1b,0x24014c16800790008a1c,0x12d002b0144014d012a0141160916800e6b0ef013bd0b6a08dc000c1b,0x138014e0b3108dc000c1d]
private def page75 : Pages := .branch page73 page74
private def page76 : Pages := .page #[0xbf00ae00a5000c00a300a209dd0b100d6d0f0015e10bac0ad600081b,0x1600c016800ad600081c,0xba00c00b0f0ad600081d,0xba00c100c2001600a500ae0b0f0baa15e516800d6d0b10039a008623,0xbf00c309dd039a008625,0x2200aa000500b900a800a7000003d40000009c15750b620b5e008a13,0x2400c516800b5e008a14,0xb700c50a5b0b5e008a15,0xc4000c00c7002400ba00aa0d770f0015b916800b0f03d407e400062b,0xc100c80baa07e400062c,0xaf002b00c4000c00ac00c1154916800d770f0012e50baa07e4000c1b,0xba00ca0b0f07e4000c1d,0xcb002800c2001600af00ae12f3168015e5168015490b100b76008c23,0x2b00cc16800b76008c24,0xbf00cc09dd0b76008c25,0x1b00be000900b600b200b100000132000001060faf060a0bf0000203]
private def page77 : Pages := .branch page75 page76
private def page78 : Pages := .branch page72 page77
private def page79 : Pages := .page #[0x117011e011f00160102010b0b1f0b70162f16800e0b0adc03cc008623,0x11c01200a5d03cc008625,0x1050024011401040022011615df16800a830b1400000056006e000a13,0x501220000006e000a15,0x12301070005011601050104006d02f40000005615df0b140ba0008a13,0x24012416800ba0008a14,0x11401240a830ba0008a15,0x121000c01260024011701070e290f00162316800b1f02f4089e00062b,0x11e01270b70089e00062c,0x10c002b0121000c0109011e15f516800e290f00139b0b70089e000c1b,0x11701290b1f089e000c1d,0x12a0028011f0016010c010b13bd1680162f168015f50adc0bac008c23,0x2b012b16800bac008c24,0x11c012b0a5d0bac008c25,0x1b011b00090113010f010e0000007e00000090107705c40bfc000203,0x119012e116a0bfc000204]
private def page80 : Pages := .branch page15 page79
private def page81 : Pages := .page #[0x1b009e000009da00880d,0xa0004d008d000c008b008a09d90b1a0cf70f0015b50bc40ad400081b,0x1600a116800ad400081c,0x9d00a10b0d0ad400081d,0x9d00a200a30016008d004d0b0d0bac15e116800cf70b1a0394008623,0xa000a409d90394008625,0x2200920005009c0090008f0000047e000000b615410b6a0b1e008a13,0x2400a616800b1e008a14,0x9a00a60a570b1e008a15,0xa5000c00a80024009d00920d6d0f00157516800b0d047e07d800062b,0xa200a90bac07d800062c,0x94002b00a5000c004b00a2150b16800d6d0f0012c10bac07d8000c1b,0x9d00ab0b0d07d8000c1d,0xac002800a300160094004d12e5168015e11680150b0b1a0b70008c23,0x2b00ad16800b70008c24,0xa000ad09d90b70008c25]
private def page82 : Pages := .branch page80 page81
private def page83 : Pages := .page #[0x41005f09770318008625,0x2200210005005b0026002500000780000000f212b70d24095c008a13,0x5700610a05095c008a15,0x60000c00620024005c00210c8f0f00136116800ae9078006b600062b,0x4300630bdc06b600062c,0x1b005200090056003c0054000001a20000031e0f2306960b96000203,0x50006511f80b96000204,0x3a006503c10b96000205,0x5005b003a006600570056000000f203c106620a05031e0a28008403,0x2500680d240a28008404,0x9006800000a28008405,0x60000c006a0025005c005b0c8f0f000a270d240ae900f20af8000613,0x43006b0bdc0af8000614,0x5006b00000af8000615,0x5e00160067005000410052158d16800f5711f8097701a209a000880b,0x4d006e0b1a09a000880c]
private def page84 : Pages := .page #[0x155015e110b054c00080d,0x16000160155015f013f013e16571680110b11340a6b00680aae00880b,0x15101610ac20aae00880c,0x1b016100000aae00880d,0x16301510144014d016001410aad0ac20e6b0ef016570b6a0b3600081b,0x16016416800b3600081c,0x15d01640b390b3600081d,0x15d016501660016014401510b390b4a166f16800e6b0ac20416008623,0x16301670aad0416008625,0x1490024015a01480146015c165916800ab90ad8021b00300246000a13,0x5016900000246000a15,0x16a014b0005015c014901480245028e0000003016590ad80bb8008a13,0x24016b16800bb8008a14,0x15a016b0ab90bb8008a15,0x168014d016d0024015d014b0ec30ef0167116800b39028e092a00062b,0x165016e0b4a092a00062c]
private def page85 : Pages := .branch page83 page84
private def page86 : Pages := .page #[0x1600df16800ad800081c,0xd900df0b150ad800081d,0xd900e000e1001600c400cd0b150ba815ed16800d770b0a03ae008623,0xde00e209e103ae008625,0x2200c9000500d800c700c6000003c60000009415b90b220b62008a13,0x2400e416800b62008a14,0xd600e40a6b0b62008a15,0xe3000c00e6002400d900c90d8f0f0015cd16800b1503c607fe00062b,0xe000e70ba807fe00062c,0xce002b00e3000c00cb00e0155316800d8f0f0012f30ba807fe000c1b,0xd900e90b1507fe000c1d,0xea002800e1001600ce00cd1313168015ed168015530b0a0b7e008c23,0x2b00eb16800b7e008c24,0xde00eb09e10b7e008c25,0x1b00dd000900d500d100d000000128000000b60fb505f00bf0000203,0xdb00ee11d20bf0000204]
private def page87 : Pages := .branch page85 page86
private def page88 : Pages := .branch page82 page87
private def page89 : Pages := .branch page78 page88
private def page90 : Pages := .page #[0x900f400f5010400f200f7000000aa0a730b14047d008e0496000013,0x5011000000496000015,0x500f70111010e00f500f40000008e049505c40a7300aa0a84008403,0x10401120b140a84008404,0x9011200000a84008405,0x102000c0114010400f800f70e0b0f000a830b140b19008e0b20000613,0xff01150b760b20000614,0x5011500000b20000615,0xfd010b001b00fc010000fa0a510adc000000b0162311be051600080b,0x1601181680051600080c,0x1000016010f011900fd00fc162316801077116a0a5100b00a5e00880b,0x10b011a0adc0a5e00880c,0x1b011a00000a5e00880d,0x11c010b0102000c010000ff0a5d0adc0e0b0f0016230b760b1000081b,0x16011d16800b1000081c,0x117011d0b1f0b1000081d]
private def page91 : Pages := .branch page29 page90
private def page92 : Pages := .page #[0x82008e0a2b0b16008a15,0x8d000c009000240085007a0cf70f00154116800af90494074600062b,0x8a00910bc4074600062c,0x4b0028008b0016007c004d12c1168015b5168015050b1a0b66008c23,0x88009309a50b66008c25,0x1b008700090081007f007e00000174000001800f5f065a0be6000203,0x50009511f80be6000204,0x3a009503c10be6000205,0x50084003a009600820081000000ce03c106120a2b01800a58008403,0x8f00980b6a0a58008404,0x9009800000a58008405,0x8d000c009a008f008500840cf70f000a570b6a0af900ce0b0e000613,0x8a009b0bc40b0e000614,0x5009b00000b0e000615,0x8b0016009700500088008715b516800fa711f809a5017409da00880b,0x4d009e0b1a09da00880c]
private def page93 : Pages := .branch page91 page92
private def page94 : Pages := .page #[0x16004f1680048800080c,0x440016003c005000410040153916800f2311f8097703ac097800880b,0x4d00510b1a097800880c,0x1b00520009002f003c0002000001a2000003c80f2307800b62000203,0x50005311f80b62000204,0x5004a003a0054000a002f0000014603c10696095b03c80a06008403,0x2500550d240a06008404,0x9005500000a06008405,0x320043003c0050004800520a950bdc0f2311f808d701a2097400860b,0x1b00580000097400860d,0x59000c005700250032004a09730f000a050d240a9501460aea000613,0x43005a0bdc0aea000614,0x5005a00000aea000615,0x41004d0059000c0044004309770b1a09730f0015390bdc0aa400081b,0x5c005d0ae90aa400081d,0x5c0043005e00160059004d0ae90bdc158d168009730b1a0318008623]
private def page95 : Pages := .page #[0x14f002801420016012d012c140d16801647168016090ad40bbe008c23,0x2b015016800bbe008c24,0x13f01500a6b0bbe008c25,0x1b013e000901340130012f000000680000002e1091056e0bfe000203,0x13c0153115a0bfe000204,0x1320153050d0bfe000205,0x9013401350148013201370000002e0ab10ad8050d003e051e000013,0x501560000051e000015,0x5013701570154013501340000003e051d055c0ab1002e0aba008403,0x14801580ad80aba008404,0x9015800000aba008405,0x144014d015a0148013801370e6b0ef00ab90ad80b31003e0b3a000613,0x141015b0b6a0b3a000614,0x5015b00000b3a000615,0x13f0151001b013e0142013c0a6b0ac2000000681647115a054c00080b,0x16015e1680054c00080c]
private def page96 : Pages := .branch page94 page95
private def page97 : Pages := .page #[0xbc00cf11e00bf0000204,0xb400cf03c50bf0000205,0x900b600b700c600b400b9000001060a5b0b2203c5009c0474000013,0x500d200000474000015,0x500b900d300d000b700b60000009c047305f00a5b01060a6c008403,0xc600d40b220a6c008404,0x900d400000a6c008405,0xc4000c00d600c600ba00b90d770f000a6b0b220b0f009c0b16000613,0xc100d70baa0b16000614,0x500d700000b16000615,0xbf00cd001b00be00c200bc09dd0b0a0000013215e511e004ae00080b,0x1600da168004ae00080c,0xc2001600d100db00bf00be15e516800fb511d209dd013209e200880b,0xcd00dc0b0a09e200880c,0x1b00dc000009e200880d,0xde00cd00c4000c00c200c109e10b0a0d770f0015e50baa0ad800081b]
private def page98 : Pages := .branch page96 page97
private def page99 : Pages := .branch page93 page98
private def page100 : Pages := .page #[0x111012e04950bfc000205,0x901130114012501110116000000900a830ae004950056050e000013,0x501310000050e000015,0x501160132012f0114011300000056050d056e0a8300900ab2008403,0x12501330ae00ab2008404,0x9013300000ab2008405,0x121000c01350125011701160e290f000ab10ae00b1f00560b32000613,0x11e01360b700b32000614,0x5013600000b32000615,0x138011e00050137012101250b310b700000003e0e290ae0039a008613,0x13501390ab1039a008615,0x11c012c001b011b011f01190a5d0ad40000007e162f116a052600080b,0x16013b1680052600080c,0x11f00160130013c011c011b162f16801091115a0a5d007e0a6c00880b,0x12c013d0ad40a6c00880c,0x1b013d00000a6c00880d]
private def page101 : Pages := .branch page66 page100
private def page102 : Pages := .page #[0x1b009f000900990097009600000140000001120fa706120bee000203,0x5000b011f80bee000204,0x3a00b003c10bee000205,0x90099009a00a7003a009c000001120a570b6203c100b603c6000013,0x500b3000003c6000015,0x5009c00b400b1009a0099000000b603c5060a0a5701120a5c008403,0xa700b50b620a5c008404,0x900b500000a5c008405,0xa5000c00b700a7009d009c0d6d0f000a5b0b620b0d00b60b10000613,0xa200b80bac0b10000614,0x500b800000b10000615,0xa000ae001b009f00a3005009d90b100000014015e111f804a000080b,0x1600bb168004a000080c,0xa3001600b200bc00a0009f15e116800faf11e009d9014009de00880b,0xae00bd0b1009de00880c,0x1b00bd000009de00880d]
private def page103 : Pages := .branch page101 page102
private def page104 : Pages := .page #[0x1b006e000009a000880d,0x70004d0060000c005e0043099f0b1a0c8f0f00158d0bdc0ab800081b,0x16007116800ab800081c,0x6d00710af70ab800081d,0x6d0072007300160060004d0af70bc815af16800c8f0b1a034a008623,0x700074099f034a008625,0x2200640005006c0062002500000526000000e413610d240ad4008a13,0x24007616800ad4008a14,0x6a00760a270ad4008a15,0x75000c00780024006d00640ce90f0014fb16800af70526073400062b,0x7200790bc8073400062c,0x4b002800730016004e004d12c1168015af168014dd0b1a0b66008c23,0x70007b099f0b66008c25,0x1b006f00090069006700660000017a000002fc0f5706620b9e000203,0x50007d11f80b9e000204,0x3a007d03c10b9e000205]
private def page105 : Pages := .page #[0x16a016e0245092a00062d,0x17001650b6f0b4a00001e]
private def page106 : Pages := .branch page104 page105
private def page107 : Pages := .page #[0xd300ee04730bf0000205,0x900d500d600e500d300d8000000b60a6b0b1e04730094047e000013,0x500f10000047e000015,0x500d800f200ef00d600d500000094047d05e20a6b00b60a74008403,0xe500f30b1e0a74008404,0x900f300000a74008405,0xe3000c00f500e500d900d80d8f0f000a730b1e0b1500940b1a000613,0xe000f60ba80b1a000614,0x500f600000b1a000615,0xde00ec001b00dd00e100db09e10b020000012815ed11d204c200080b,0x1600f9168004c200080c,0xe1001600f000fa00de00dd15ed1680106311be09e101280a5200880b,0xec00fb0b020a5200880c,0x1b00fb00000a5200880d,0xfd00ec00e3000c00e100e00a510b020d8f0f0015ed0ba80b0a00081b,0x1600fe16800b0a00081c]
private def page108 : Pages := .branch page106 page107
private def page109 : Pages := .branch page103 page108
private def page110 : Pages := .branch page99 page109
private def page111 : Pages := .branch page89 page110
private def data3 : Reader 7 := page111.read (by decide)
private def assumptions3 : List (Fact 7) := [(.bound 0 (.neg .x) (-481)),(.bound 6 (.neg .x) (-2401))]
private theorem part3_0 : Segment initial assumptions3 data3 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part3_48 : Segment initial assumptions3 data3 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part3_96 : Segment initial assumptions3 data3 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part3_144 : Segment initial assumptions3 data3 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part3_192 : Segment initial assumptions3 data3 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part3_240 : Segment initial assumptions3 data3 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part3_288 : Segment initial assumptions3 data3 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part3_336 : Segment initial assumptions3 data3 336 370 := segment_of_test 336 34 (by decide +kernel)
private theorem leaf3 (p : Fin 7 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 0) (.neg .x) (-481)) (hr2 : Upper (p 6) (.neg .x) (-2401)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions3) (read:=data3) (last:=369) hs hd ?_ (append_segment (append_segment (append_segment part3_0 part3_48) (append_segment part3_96 part3_144)) (append_segment (append_segment part3_192 part3_240) (append_segment part3_288 part3_336))) (by decide +kernel)
  unfold assumptions3
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 7 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 0) .x 480 with hl1 | hr1
  · exact leaf1 p hs hd hl1
  · rcases alternatives (p 6) .x 2400 with hl2 | hr2
    · exact leaf2 p hs hd hr1 hl2
    · exact leaf3 p hs hd hr1 hr2
end CirclePackingQuarter.C0000000000050705

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000101010F
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v4 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v7 : Box := ⟨⟨0,484⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v8 : Box := ⟨⟨1198,1444⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v9 : Box := ⟨⟨2396,2642⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v10 : Box := ⟨⟨3594,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v11 : Box := ⟨⟨0,960⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v12 : Box := ⟨⟨0,960⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v13 : Box := ⟨⟨0,960⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v14 : Box := ⟨⟨0,246⟩,⟨0,440⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v15 : Box := ⟨⟨1746,1444⟩,⟨520,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v16 : Box := ⟨⟨520,218⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
def initial : Vector Box 7 := ⟨#[v0,v1,v2,v3,v4,v5,v6],rfl⟩
private def e1 : List (Edit 7) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 0 4 .y 1198,.pair 4 5 .y 1198,.pair 5 6 .y 1198,.pair 0 1 .x 1198,.pair 1 2 .x 1198]
private def s1 : Vector Box 7 := ⟨#[v7,v8,v9,v10,v11,v12,v13],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 7) := [.pair 0 4 .y 1198,.pair 4 5 .y 1198,.pair 0 1 .x 1198,.pair 0 1 .y 520,.pair 0 4 .x 520,.pair 4 1 .x 1226]
private def s2 : Vector Box 7 := ⟨#[v14,v15,v9,v10,v16,v12,v13],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 7 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have inv : ((s2[1]).span .x).hi < ((s2[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h2 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C000000000101010F

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000001010F01
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v2 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v3 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v4 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v7 : Box := ⟨⟨0,960⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v8 : Box := ⟨⟨0,327⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v9 : Box := ⟨⟨1355,1682⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v10 : Box := ⟨⟨2396,2642⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v11 : Box := ⟨⟨3594,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v12 : Box := ⟨⟨0,960⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v13 : Box := ⟨⟨0,960⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v14 : Box := ⟨⟨520,852⟩,⟨0,190⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v15 : Box := ⟨⟨0,327⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v16 : Box := ⟨⟨1355,1444⟩,⟨1226,1416⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v17 : Box := ⟨⟨2553,2642⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v18 : Box := ⟨⟨520,960⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v19 : Box := ⟨⟨2875,327⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v20 : Box := ⟨⟨1355,(-1193)⟩,⟨1226,1416⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
def initial : Vector Box 7 := ⟨#[v0,v1,v2,v3,v4,v5,v6],rfl⟩
private def e1 : List (Edit 7) := [.pair 0 1 .y 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 3 4 .x 1198,.pair 1 5 .y 1198,.pair 5 6 .y 1198,.pair 0 1 .y 1198,.pair 1 2 .x 1355]
private def s1 : Vector Box 7 := ⟨#[v7,v8,v9,v10,v11,v12,v13],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 7) := [.pair 2 3 .x 1198,.pair 1 5 .x 520,.pair 1 5 .y 1198,.pair 2 5 .y 1226,.pair 1 0 .x 520,.pair 0 1 .y 1198,.pair 0 2 .x 592,.pair 0 2 .y 1226]
private def s2 : Vector Box 7 := ⟨#[v14,v15,v16,v17,v11,v18,v13],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 7) := [.pair 2 1 .x 1520]
private def s3 : Vector Box 7 := ⟨#[v14,v19,v20,v17,v11,v18,v13],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 7 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have inv : ((s3[1]).span .x).hi < ((s3[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h3 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000001010F01

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000001070901
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v4 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v5 : Box := ⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v6 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v7 : Box := ⟨⟨0,960⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v8 : Box := ⟨⟨0,960⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v9 : Box := ⟨⟨0,327⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v10 : Box := ⟨⟨1355,1682⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v11 : Box := ⟨⟨2553,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v12 : Box := ⟨⟨0,960⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v13 : Box := ⟨⟨520,960⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v14 : Box := ⟨⟨0,211⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v15 : Box := ⟨⟨1471,1649⟩,⟨2238,2800⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v16 : Box := ⟨⟨2702,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v17 : Box := ⟨⟨520,960⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v18 : Box := ⟨⟨2880,3840⟩,⟨960,1765⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v19 : Box := ⟨⟨0,77⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v20 : Box := ⟨⟨4175,1576⟩,⟨2312,2726⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v21 : Box := ⟨⟨2785,186⟩,⟨2075,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
def initial : Vector Box 7 := ⟨#[v0,v1,v2,v3,v4,v5,v6],rfl⟩
private def e1 : List (Edit 7) := [.pair 0 1 .y 1198,.pair 1 3 .y 1198,.pair 3 4 .x 1198,.pair 4 5 .x 1198,.pair 3 6 .y 1198,.pair 1 3 .y 1198,.pair 3 4 .x 1355,.pair 4 5 .x 1198]
private def s1 : Vector Box 7 := ⟨#[v7,v8,v2,v9,v10,v11,v12],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 7) := [.pair 3 6 .x 520,.pair 4 6 .y 1003,.pair 3 1 .x 520,.pair 1 4 .y 1003,.pair 3 4 .x 1471,.pair 4 5 .x 1231,.pair 4 6 .y 1040,.pair 1 4 .y 1040]
private def s2 : Vector Box 7 := ⟨#[v7,v13,v2,v14,v15,v16,v17],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 7) := [.pair 3 4 .x 1481,.pair 2 5 .y 1030,.pair 4 5 .x 1304,.pair 4 6 .y 1114,.pair 1 4 .y 1114,.pair 3 4 .x 1499,.pair 2 5 .y 1115,.pair 5 4 .x 1390]
private def s3 : Vector Box 7 := ⟨#[v7,v13,v18,v19,v20,v21,v17],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 7 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have inv : ((s3[4]).span .x).hi < ((s3[4]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h3 4) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000001070901

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids478 : Vector (Fin 16) 7 := ⟨#[1,2,3,4,6,7,8],rfl⟩
theorem no478 (b : BitVec 16) (h : Realizes b) : (b &&& 478) ≠ 478 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,false,false,0,0⟩ ids478
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids7648 : Vector (Fin 16) 7 := ⟨#[5,6,7,8,10,11,12],rfl⟩
theorem no7648 (b : BitVec 16) (h : Realizes b) : (b &&& 7648) ≠ 7648 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,false,false,0,1⟩ ids7648
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids3793 : Vector (Fin 16) 7 := ⟨#[9,10,11,4,6,7,0],rfl⟩
theorem no3793 (b : BitVec 16) (h : Realizes b) : (b &&& 3793) ≠ 3793 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,false,true,0,2⟩ ids3793
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids60688 : Vector (Fin 16) 7 := ⟨#[13,14,15,8,10,11,4],rfl⟩
theorem no60688 (b : BitVec 16) (h : Realizes b) : (b &&& 60688) ≠ 60688 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,false,true,0,3⟩ ids60688
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids2231 : Vector (Fin 16) 7 := ⟨#[2,1,0,7,5,4,11],rfl⟩
theorem no2231 (b : BitVec 16) (h : Realizes b) : (b &&& 2231) ≠ 2231 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,true,false,3,0⟩ ids2231
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids35696 : Vector (Fin 16) 7 := ⟨#[6,5,4,11,9,8,15],rfl⟩
theorem no35696 (b : BitVec 16) (h : Realizes b) : (b &&& 35696) ≠ 35696 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,true,false,3,1⟩ ids35696
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids1976 : Vector (Fin 16) 7 := ⟨#[10,9,8,7,5,4,3],rfl⟩
theorem no1976 (b : BitVec 16) (h : Realizes b) : (b &&& 1976) ≠ 1976 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,true,true,3,2⟩ ids1976
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids31616 : Vector (Fin 16) 7 := ⟨#[14,13,12,11,9,8,7],rfl⟩
theorem no31616 (b : BitVec 16) (h : Realizes b) : (b &&& 31616) ≠ 31616 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨false,true,true,3,3⟩ ids31616
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids13078 : Vector (Fin 16) 7 := ⟨#[4,8,12,1,9,13,2],rfl⟩
theorem no13078 (b : BitVec 16) (h : Realizes b) : (b &&& 13078) ≠ 13078 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,false,false,0,0⟩ ids13078
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids26156 : Vector (Fin 16) 7 := ⟨#[5,9,13,2,10,14,3],rfl⟩
theorem no26156 (b : BitVec 16) (h : Realizes b) : (b &&& 26156) ≠ 26156 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,false,false,1,0⟩ ids26156
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids24883 : Vector (Fin 16) 7 := ⟨#[8,4,0,13,5,1,14],rfl⟩
theorem no24883 (b : BitVec 16) (h : Realizes b) : (b &&& 24883) ≠ 24883 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,false,true,0,3⟩ ids24883
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids49766 : Vector (Fin 16) 7 := ⟨#[9,5,1,14,6,2,15],rfl⟩
theorem no49766 (b : BitVec 16) (h : Realizes b) : (b &&& 49766) ≠ 49766 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,false,true,1,3⟩ ids49766
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids26179 : Vector (Fin 16) 7 := ⟨#[6,10,14,1,9,13,0],rfl⟩
theorem no26179 (b : BitVec 16) (h : Realizes b) : (b &&& 26179) ≠ 26179 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,true,false,2,0⟩ ids26179
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids52358 : Vector (Fin 16) 7 := ⟨#[7,11,15,2,10,14,1],rfl⟩
theorem no52358 (b : BitVec 16) (h : Realizes b) : (b &&& 52358) ≠ 52358 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,true,false,3,0⟩ ids52358
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids13414 : Vector (Fin 16) 7 := ⟨#[10,6,2,13,5,1,12],rfl⟩
theorem no13414 (b : BitVec 16) (h : Realizes b) : (b &&& 13414) ≠ 13414 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,true,true,2,3⟩ ids13414
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
private def ids26828 : Vector (Fin 16) 7 := ⟨#[11,7,3,14,6,2,13],rfl⟩
theorem no26828 (b : BitVec 16) (h : Realizes b) : (b &&& 26828) ≠ 26828 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000010D0E.initial)
    ⟨true,true,true,3,3⟩ ids26828
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000010D0E.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids855 : Vector (Fin 16) 7 := ⟨#[0,1,2,4,6,8,9],rfl⟩
theorem no855 (b : BitVec 16) (h : Realizes b) : (b &&& 855) ≠ 855 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,false,0,0⟩ ids855
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids13680 : Vector (Fin 16) 7 := ⟨#[4,5,6,8,10,12,13],rfl⟩
theorem no13680 (b : BitVec 16) (h : Realizes b) : (b &&& 13680) ≠ 13680 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,false,0,1⟩ ids13680
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids1710 : Vector (Fin 16) 7 := ⟨#[1,2,3,5,7,9,10],rfl⟩
theorem no1710 (b : BitVec 16) (h : Realizes b) : (b &&& 1710) ≠ 1710 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,false,1,0⟩ ids1710
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids27360 : Vector (Fin 16) 7 := ⟨#[5,6,7,9,11,13,14],rfl⟩
theorem no27360 (b : BitVec 16) (h : Realizes b) : (b &&& 27360) ≠ 27360 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,false,1,1⟩ ids27360
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids1875 : Vector (Fin 16) 7 := ⟨#[8,9,10,4,6,0,1],rfl⟩
theorem no1875 (b : BitVec 16) (h : Realizes b) : (b &&& 1875) ≠ 1875 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,true,0,2⟩ ids1875
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids30000 : Vector (Fin 16) 7 := ⟨#[12,13,14,8,10,4,5],rfl⟩
theorem no30000 (b : BitVec 16) (h : Realizes b) : (b &&& 30000) ≠ 30000 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,true,0,3⟩ ids30000
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids3750 : Vector (Fin 16) 7 := ⟨#[9,10,11,5,7,1,2],rfl⟩
theorem no3750 (b : BitVec 16) (h : Realizes b) : (b &&& 3750) ≠ 3750 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,true,1,2⟩ ids3750
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids60000 : Vector (Fin 16) 7 := ⟨#[13,14,15,9,11,5,6],rfl⟩
theorem no60000 (b : BitVec 16) (h : Realizes b) : (b &&& 60000) ≠ 60000 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,false,true,1,3⟩ ids60000
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids1623 : Vector (Fin 16) 7 := ⟨#[2,1,0,6,4,10,9],rfl⟩
theorem no1623 (b : BitVec 16) (h : Realizes b) : (b &&& 1623) ≠ 1623 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,false,2,0⟩ ids1623
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids25968 : Vector (Fin 16) 7 := ⟨#[6,5,4,10,8,14,13],rfl⟩
theorem no25968 (b : BitVec 16) (h : Realizes b) : (b &&& 25968) ≠ 25968 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,false,2,1⟩ ids25968
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids3246 : Vector (Fin 16) 7 := ⟨#[3,2,1,7,5,11,10],rfl⟩
theorem no3246 (b : BitVec 16) (h : Realizes b) : (b &&& 3246) ≠ 3246 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,false,3,0⟩ ids3246
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids51936 : Vector (Fin 16) 7 := ⟨#[7,6,5,11,9,15,14],rfl⟩
theorem no51936 (b : BitVec 16) (h : Realizes b) : (b &&& 51936) ≠ 51936 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,false,3,1⟩ ids51936
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids1878 : Vector (Fin 16) 7 := ⟨#[10,9,8,6,4,2,1],rfl⟩
theorem no1878 (b : BitVec 16) (h : Realizes b) : (b &&& 1878) ≠ 1878 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,true,2,2⟩ ids1878
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids30048 : Vector (Fin 16) 7 := ⟨#[14,13,12,10,8,6,5],rfl⟩
theorem no30048 (b : BitVec 16) (h : Realizes b) : (b &&& 30048) ≠ 30048 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,true,2,3⟩ ids30048
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids3756 : Vector (Fin 16) 7 := ⟨#[11,10,9,7,5,3,2],rfl⟩
theorem no3756 (b : BitVec 16) (h : Realizes b) : (b &&& 3756) ≠ 3756 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,true,3,2⟩ ids3756
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
private def ids60096 : Vector (Fin 16) 7 := ⟨#[15,14,13,11,9,7,6],rfl⟩
theorem no60096 (b : BitVec 16) (h : Realizes b) : (b &&& 60096) ≠ 60096 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030507.initial)
    ⟨false,true,true,3,3⟩ ids60096
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030507.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids1397 : Vector (Fin 16) 7 := ⟨#[0,2,4,5,6,8,10],rfl⟩
theorem no1397 (b : BitVec 16) (h : Realizes b) : (b &&& 1397) ≠ 1397 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨false,false,false,0,0⟩ ids1397
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids22352 : Vector (Fin 16) 7 := ⟨#[4,6,8,9,10,12,14],rfl⟩
theorem no22352 (b : BitVec 16) (h : Realizes b) : (b &&& 22352) ≠ 22352 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨false,false,false,0,1⟩ ids22352
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids2794 : Vector (Fin 16) 7 := ⟨#[1,3,5,6,7,9,11],rfl⟩
theorem no2794 (b : BitVec 16) (h : Realizes b) : (b &&& 2794) ≠ 2794 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨false,false,false,1,0⟩ ids2794
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids44704 : Vector (Fin 16) 7 := ⟨#[5,7,9,10,11,13,15],rfl⟩
theorem no44704 (b : BitVec 16) (h : Realizes b) : (b &&& 44704) ≠ 44704 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨false,false,false,1,1⟩ ids44704
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids1831 : Vector (Fin 16) 7 := ⟨#[0,8,1,5,9,2,10],rfl⟩
theorem no1831 (b : BitVec 16) (h : Realizes b) : (b &&& 1831) ≠ 1831 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨true,false,false,0,0⟩ ids1831
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids29296 : Vector (Fin 16) 7 := ⟨#[4,12,5,9,13,6,14],rfl⟩
theorem no29296 (b : BitVec 16) (h : Realizes b) : (b &&& 29296) ≠ 29296 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨true,false,false,0,1⟩ ids29296
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids3662 : Vector (Fin 16) 7 := ⟨#[1,9,2,6,10,3,11],rfl⟩
theorem no3662 (b : BitVec 16) (h : Realizes b) : (b &&& 3662) ≠ 3662 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨true,false,false,1,0⟩ ids3662
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
private def ids58592 : Vector (Fin 16) 7 := ⟨#[5,13,6,10,14,7,15],rfl⟩
theorem no58592 (b : BitVec 16) (h : Realizes b) : (b &&& 58592) ≠ 58592 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000050705.initial)
    ⟨true,false,false,1,1⟩ ids58592
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000050705.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids4383 : Vector (Fin 16) 7 := ⟨#[0,1,2,3,4,8,12],rfl⟩
theorem no4383 (b : BitVec 16) (h : Realizes b) : (b &&& 4383) ≠ 4383 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000101010F.initial)
    ⟨false,false,false,0,0⟩ ids4383
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000101010F.impossible h
private def ids61713 : Vector (Fin 16) 7 := ⟨#[12,13,14,15,8,4,0],rfl⟩
theorem no61713 (b : BitVec 16) (h : Realizes b) : (b &&& 61713) ≠ 61713 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000101010F.initial)
    ⟨false,false,true,0,3⟩ ids61713
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000101010F.impossible h
private def ids34959 : Vector (Fin 16) 7 := ⟨#[3,2,1,0,7,11,15],rfl⟩
theorem no34959 (b : BitVec 16) (h : Realizes b) : (b &&& 34959) ≠ 34959 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000101010F.initial)
    ⟨false,true,false,3,0⟩ ids34959
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000101010F.impossible h
private def ids63624 : Vector (Fin 16) 7 := ⟨#[15,14,13,12,11,7,3],rfl⟩
theorem no63624 (b : BitVec 16) (h : Realizes b) : (b &&& 63624) ≠ 63624 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000101010F.initial)
    ⟨false,true,true,3,3⟩ ids63624
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000101010F.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids4593 : Vector (Fin 16) 7 := ⟨#[0,4,5,6,7,8,12],rfl⟩
theorem no4593 (b : BitVec 16) (h : Realizes b) : (b &&& 4593) ≠ 4593 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨false,false,false,0,0⟩ ids4593
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids7953 : Vector (Fin 16) 7 := ⟨#[12,8,9,10,11,4,0],rfl⟩
theorem no7953 (b : BitVec 16) (h : Realizes b) : (b &&& 7953) ≠ 7953 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨false,false,true,0,3⟩ ids7953
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids35064 : Vector (Fin 16) 7 := ⟨#[3,7,6,5,4,11,15],rfl⟩
theorem no35064 (b : BitVec 16) (h : Realizes b) : (b &&& 35064) ≠ 35064 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨false,true,false,3,0⟩ ids35064
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids36744 : Vector (Fin 16) 7 := ⟨#[15,11,10,9,8,7,3],rfl⟩
theorem no36744 (b : BitVec 16) (h : Realizes b) : (b &&& 36744) ≠ 36744 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨false,true,true,3,3⟩ ids36744
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids8751 : Vector (Fin 16) 7 := ⟨#[0,1,5,9,13,2,3],rfl⟩
theorem no8751 (b : BitVec 16) (h : Realizes b) : (b &&& 8751) ≠ 8751 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨true,false,false,0,0⟩ ids8751
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids61986 : Vector (Fin 16) 7 := ⟨#[12,13,9,5,1,14,15],rfl⟩
theorem no61986 (b : BitVec 16) (h : Realizes b) : (b &&& 61986) ≠ 61986 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨true,false,true,0,3⟩ ids61986
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids17487 : Vector (Fin 16) 7 := ⟨#[3,2,6,10,14,1,0],rfl⟩
theorem no17487 (b : BitVec 16) (h : Realizes b) : (b &&& 17487) ≠ 17487 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨true,true,false,3,0⟩ ids17487
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
private def ids62532 : Vector (Fin 16) 7 := ⟨#[15,14,10,6,2,13,12],rfl⟩
theorem no62532 (b : BitVec 16) (h : Realizes b) : (b &&& 62532) ≠ 62532 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001010F01.initial)
    ⟨true,true,true,3,3⟩ ids62532
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001010F01.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids6033 : Vector (Fin 16) 7 := ⟨#[0,4,7,8,9,10,12],rfl⟩
theorem no6033 (b : BitVec 16) (h : Realizes b) : (b &&& 6033) ≠ 6033 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨false,false,false,0,0⟩ ids6033
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids6513 : Vector (Fin 16) 7 := ⟨#[12,8,11,4,5,6,0],rfl⟩
theorem no6513 (b : BitVec 16) (h : Realizes b) : (b &&& 6513) ≠ 6513 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨false,false,true,0,3⟩ ids6513
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids36504 : Vector (Fin 16) 7 := ⟨#[3,7,4,11,10,9,15],rfl⟩
theorem no36504 (b : BitVec 16) (h : Realizes b) : (b &&& 36504) ≠ 36504 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨false,true,false,3,0⟩ ids36504
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids35304 : Vector (Fin 16) 7 := ⟨#[15,11,8,7,6,5,3],rfl⟩
theorem no35304 (b : BitVec 16) (h : Realizes b) : (b &&& 35304) ≠ 35304 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨false,true,true,3,3⟩ ids35304
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids9295 : Vector (Fin 16) 7 := ⟨#[0,1,13,2,6,10,3],rfl⟩
theorem no9295 (b : BitVec 16) (h : Realizes b) : (b &&& 9295) ≠ 9295 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨true,false,false,0,0⟩ ids9295
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids62530 : Vector (Fin 16) 7 := ⟨#[12,13,1,14,10,6,15],rfl⟩
theorem no62530 (b : BitVec 16) (h : Realizes b) : (b &&& 62530) ≠ 62530 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨true,false,true,0,3⟩ ids62530
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids16943 : Vector (Fin 16) 7 := ⟨#[3,2,14,1,5,9,0],rfl⟩
theorem no16943 (b : BitVec 16) (h : Realizes b) : (b &&& 16943) ≠ 16943 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨true,true,false,3,0⟩ ids16943
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
private def ids61988 : Vector (Fin 16) 7 := ⟨#[15,14,2,13,9,5,12],rfl⟩
theorem no61988 (b : BitVec 16) (h : Realizes b) : (b &&& 61988) ≠ 61988 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001070901.initial)
    ⟨true,true,true,3,3⟩ ids61988
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001070901.impossible h
end CirclePackingQuarterSmall

theorem solution (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 478) ≠ 478) ∧ (((b &&& 855) ≠ 855) ∧ ((b &&& 1397) ≠ 1397))) ∧ ((((b &&& 1623) ≠ 1623) ∧ ((b &&& 1710) ≠ 1710)) ∧ (((b &&& 1831) ≠ 1831) ∧ ((b &&& 1875) ≠ 1875)))) ∧ (((((b &&& 1878) ≠ 1878) ∧ ((b &&& 1976) ≠ 1976)) ∧ (((b &&& 2231) ≠ 2231) ∧ ((b &&& 2794) ≠ 2794))) ∧ ((((b &&& 3246) ≠ 3246) ∧ ((b &&& 3662) ≠ 3662)) ∧ (((b &&& 3750) ≠ 3750) ∧ ((b &&& 3756) ≠ 3756))))) ∧ (((((b &&& 3793) ≠ 3793) ∧ (((b &&& 4383) ≠ 4383) ∧ ((b &&& 4593) ≠ 4593))) ∧ ((((b &&& 6033) ≠ 6033) ∧ ((b &&& 6513) ≠ 6513)) ∧ (((b &&& 7648) ≠ 7648) ∧ ((b &&& 7953) ≠ 7953)))) ∧ (((((b &&& 8751) ≠ 8751) ∧ ((b &&& 9295) ≠ 9295)) ∧ (((b &&& 13078) ≠ 13078) ∧ ((b &&& 13414) ≠ 13414))) ∧ ((((b &&& 13680) ≠ 13680) ∧ ((b &&& 16943) ≠ 16943)) ∧ (((b &&& 17487) ≠ 17487) ∧ ((b &&& 22352) ≠ 22352)))))) ∧ ((((((b &&& 24883) ≠ 24883) ∧ (((b &&& 25968) ≠ 25968) ∧ ((b &&& 26156) ≠ 26156))) ∧ ((((b &&& 26179) ≠ 26179) ∧ ((b &&& 26828) ≠ 26828)) ∧ (((b &&& 27360) ≠ 27360) ∧ ((b &&& 29296) ≠ 29296)))) ∧ (((((b &&& 30000) ≠ 30000) ∧ ((b &&& 30048) ≠ 30048)) ∧ (((b &&& 31616) ≠ 31616) ∧ ((b &&& 34959) ≠ 34959))) ∧ ((((b &&& 35064) ≠ 35064) ∧ ((b &&& 35304) ≠ 35304)) ∧ (((b &&& 35696) ≠ 35696) ∧ ((b &&& 36504) ≠ 36504))))) ∧ (((((b &&& 36744) ≠ 36744) ∧ (((b &&& 44704) ≠ 44704) ∧ ((b &&& 49766) ≠ 49766))) ∧ ((((b &&& 51936) ≠ 51936) ∧ ((b &&& 52358) ≠ 52358)) ∧ (((b &&& 58592) ≠ 58592) ∧ ((b &&& 60000) ≠ 60000)))) ∧ (((((b &&& 60096) ≠ 60096) ∧ ((b &&& 60688) ≠ 60688)) ∧ (((b &&& 61713) ≠ 61713) ∧ ((b &&& 61986) ≠ 61986))) ∧ ((((b &&& 61988) ≠ 61988) ∧ ((b &&& 62530) ≠ 62530)) ∧ (((b &&& 62532) ≠ 62532) ∧ ((b &&& 63624) ≠ 63624))))))) := by
  exact ⟨⟨⟨⟨⟨CirclePackingQuarterSmall.no478 b h,⟨CirclePackingQuarterSmall.no855 b h,CirclePackingQuarterSmall.no1397 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no1623 b h,CirclePackingQuarterSmall.no1710 b h⟩,⟨CirclePackingQuarterSmall.no1831 b h,CirclePackingQuarterSmall.no1875 b h⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no1878 b h,CirclePackingQuarterSmall.no1976 b h⟩,⟨CirclePackingQuarterSmall.no2231 b h,CirclePackingQuarterSmall.no2794 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no3246 b h,CirclePackingQuarterSmall.no3662 b h⟩,⟨CirclePackingQuarterSmall.no3750 b h,CirclePackingQuarterSmall.no3756 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no3793 b h,⟨CirclePackingQuarterSmall.no4383 b h,CirclePackingQuarterSmall.no4593 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no6033 b h,CirclePackingQuarterSmall.no6513 b h⟩,⟨CirclePackingQuarterSmall.no7648 b h,CirclePackingQuarterSmall.no7953 b h⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no8751 b h,CirclePackingQuarterSmall.no9295 b h⟩,⟨CirclePackingQuarterSmall.no13078 b h,CirclePackingQuarterSmall.no13414 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no13680 b h,CirclePackingQuarterSmall.no16943 b h⟩,⟨CirclePackingQuarterSmall.no17487 b h,CirclePackingQuarterSmall.no22352 b h⟩⟩⟩⟩⟩,⟨⟨⟨⟨CirclePackingQuarterSmall.no24883 b h,⟨CirclePackingQuarterSmall.no25968 b h,CirclePackingQuarterSmall.no26156 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no26179 b h,CirclePackingQuarterSmall.no26828 b h⟩,⟨CirclePackingQuarterSmall.no27360 b h,CirclePackingQuarterSmall.no29296 b h⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no30000 b h,CirclePackingQuarterSmall.no30048 b h⟩,⟨CirclePackingQuarterSmall.no31616 b h,CirclePackingQuarterSmall.no34959 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no35064 b h,CirclePackingQuarterSmall.no35304 b h⟩,⟨CirclePackingQuarterSmall.no35696 b h,CirclePackingQuarterSmall.no36504 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no36744 b h,⟨CirclePackingQuarterSmall.no44704 b h,CirclePackingQuarterSmall.no49766 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no51936 b h,CirclePackingQuarterSmall.no52358 b h⟩,⟨CirclePackingQuarterSmall.no58592 b h,CirclePackingQuarterSmall.no60000 b h⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no60096 b h,CirclePackingQuarterSmall.no60688 b h⟩,⟨CirclePackingQuarterSmall.no61713 b h,CirclePackingQuarterSmall.no61986 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no61988 b h,CirclePackingQuarterSmall.no62530 b h⟩,⟨CirclePackingQuarterSmall.no62532 b h,CirclePackingQuarterSmall.no63624 b h⟩⟩⟩⟩⟩⟩
