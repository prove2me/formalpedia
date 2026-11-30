-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.Raw.sdp_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:21:14.944204+00:00
-- url     : https://prove2.me/submissions/f950abd4-1f21-4b93-a2ff-3596b9674b52

import Mathlib
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Theorems.hex_fc.hex_aa.Thm_STOC2027BoolCSP_Approximation_lemma_7_1_G0_props

-- ===== Solutions/Sol_sdppt_Defs.lean =====
section

/-!
# Raw (list-based) ellipsoid solver: shared definitions for the proof of `Raw.sdp_polytime`

Everything is computed on lists of rationals indexed by natural numbers (`getE`, `getV`, `mk`,
`mkV`). Loop states are protected by a clipping guard `clip b` that replaces a rational of height
above `2^b` by `0`; on valid inputs the guard never fires (proved separately).
-/

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

/-! ## Generic list helpers -/

def getE (M : RawMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0
def getV (v : List ℚ) (i : ℕ) : ℚ := v.getD i 0
def mk (N : ℕ) (g : ℕ → ℕ → ℚ) : RawMat :=
  (List.range N).map fun i => (List.range N).map fun j => g i j
def mkV (N : ℕ) (g : ℕ → ℚ) : List ℚ := (List.range N).map g

/-- `q` has height at most `2^b`: `|q| ≤ 2^b` and denominator at most `2^b`. -/
def small (b : ℕ) (q : ℚ) : Prop := |q| ≤ 2 ^ b ∧ (q.den : ℚ) ≤ 2 ^ b

/-- The clipping guard. -/
def clip (b : ℕ) (q : ℚ) : ℚ :=
  if (decide (|q| ≤ 2 ^ b) && decide ((q.den : ℚ) ≤ 2 ^ b)) = true then q else 0

/-- Raw slot-indexed matrix of a matrix over an enumeration `es`. -/
def rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) : RawMat :=
  es.map fun i => es.map fun j => Q i j

/-! ## Exact pivoting test on raw matrices -/

/-- State of the forward pass: current size, current matrix, recorded lifts (`(0, [])` for a
deleted zero row, `(a, b)` for a pivot), termination flag, base witness. -/
abbrev PState := ℕ × RawMat × List (ℚ × List ℚ) × Bool × List ℚ

/-- Index of the first nonzero entry in row `0`, columns `1 … m-1` (shifted by one). -/
def pivIdx (B : RawMat) (m : ℕ) : ℕ :=
  ((List.range (m - 1)).map fun j => decide (getE B 0 (j + 1) ≠ 0)).idxOf true

def fwd (b : ℕ) (st : PState) : PState :=
  if (st.2.2.2.1 || st.1 == 0) = true then st else
  if getE st.2.1 0 0 < 0 then
    (st.1, st.2.1, st.2.2.1, true, mkV st.1 fun i => if i = 0 then 1 else 0)
  else if getE st.2.1 0 0 = 0 then
    if pivIdx st.2.1 st.1 < st.1 - 1 then
      (st.1, st.2.1, st.2.2.1, true, mkV st.1 fun i =>
        if i = 0 then
          clip b (-(getE st.2.1 (pivIdx st.2.1 st.1 + 1) (pivIdx st.2.1 st.1 + 1) + 1) /
            (2 * getE st.2.1 0 (pivIdx st.2.1 st.1 + 1)))
        else if i = pivIdx st.2.1 st.1 + 1 then 1 else 0)
    else
      (st.1 - 1, mk (st.1 - 1) (fun i j => getE st.2.1 (i + 1) (j + 1)), (0, []) :: st.2.2.1,
        false, [])
  else
    (st.1 - 1, mk (st.1 - 1) (fun i j => clip b (getE st.2.1 (i + 1) (j + 1) -
        getE st.2.1 (i + 1) 0 * getE st.2.1 0 (j + 1) / getE st.2.1 0 0)),
      (getE st.2.1 0 0, mkV (st.1 - 1) fun j => getE st.2.1 0 (j + 1)) :: st.2.2.1, false, [])

/-- Back-substitution step. -/
def liftStep (b : ℕ) (v : List ℚ) (e : ℚ × List ℚ) : List ℚ :=
  if e.1 = 0 then 0 :: v
  else clip b (-((List.range e.2.length).map fun j => getV e.2 j * getV v j).sum / e.1) :: v

def psdInit (b : ℕ) (A : RawMat) : PState :=
  (A.length, mk A.length (fun i j => clip b (getE A i j)), [], false, [])

/-- Raw version of `psdWitness`. -/
def psdRaw (b : ℕ) (A : RawMat) : Option (List ℚ) :=
  if ((fwd b)^[A.length] (psdInit b A)).2.2.2.1 = true then
    some (((fwd b)^[A.length] (psdInit b A)).2.2.1.foldl (liftStep b)
      ((fwd b)^[A.length] (psdInit b A)).2.2.2.2)
  else none

/-- Every matrix met by the recursion of `psdWitness` has all entries satisfying `P`. -/
def TraceAll (P : ℚ → Prop) : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Prop
  | 0, _ => True
  | m + 1, A => (∀ i j, P (A i j)) ∧
      (A 0 0 = 0 → (∀ j : Fin m, A 0 j.succ = 0) →
        TraceAll P m (fun i j => A i.succ j.succ)) ∧
      (0 < A 0 0 → TraceAll P m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0))

/-! ## Rounding, square root, central cut -/

def sqrtStep (n t m : ℕ) : ℕ := if (2 * t + 1) ^ 2 ≤ n / 2 ^ (2 * m) then 2 * t + 1 else 2 * t
def sqrtR (n M : ℕ) : ℕ := (List.range M).reverse.foldl (fun t m => sqrtStep n t m) 0

def sqrtLowR (m : ℕ) (x : ℚ) : ℚ :=
  (sqrtR (x.num.toNat * x.den * 4 ^ m) (x.num.toNat * x.den * 4 ^ m).size : ℚ) /
    (2 ^ m * x.den)

def dyRoundR (p : ℕ) (x : ℚ) : ℚ := (⌊x * 2 ^ p⌋ : ℚ) / 2 ^ p

/-- Raw central cut (`cutUpdate`) on `d`-dimensional data. -/
def cutR (p d : ℕ) (c : List ℚ) (Q : RawMat) (a : List ℚ) : List ℚ × RawMat :=
  if ((List.range d).map fun i => getV a i *
      ((List.range d).map fun j => getE Q i j * getV a j).sum).sum ≤ 0 then (c, Q) else
  (mkV d fun i => dyRoundR p (getV c i +
      ((List.range d).map fun j => getE Q i j * getV a j).sum /
        (((d : ℚ) + 1) * sqrtLowR p ((List.range d).map fun i => getV a i *
          ((List.range d).map fun j => getE Q i j * getV a j).sum).sum)),
    mk d fun i j => dyRoundR p ((1 + 2 * (1 / (12 * (d : ℚ) ^ 2))) *
      ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1) * (getE Q i j - 2 / ((d : ℚ) + 1) *
        (((List.range d).map fun l => getE Q i l * getV a l).sum *
          ((List.range d).map fun l => getE Q j l * getV a l).sum) /
        ((List.range d).map fun i => getV a i *
          ((List.range d).map fun j => getE Q i j * getV a j).sum).sum))))

/-! ## The instance -/

/-- Raw input: `((n, clauses), τ)`. -/
abbrev RIn := RawInst × ℚ

def nR (x : RIn) : ℕ := x.1.1
def MR (x : RIn) : ℕ := x.1.2.length
def DR (x : RIn) : ℕ := nR x + 1 + MR x
def clR (x : RIn) (c : ℕ) : (List ℕ × List Bool) × ℚ := x.1.2.getD c (([], []), 0)
def wR (x : RIn) (c : ℕ) : ℚ := (clR x c).2

/-- `link C c a` on raw data. -/
def linkR (k : ℕ) (x : RIn) (c a : ℕ) : ℚ :=
  if a = 0 then 1 else
    ((List.range k).map fun j => if (clR x c).1.1.getD j 0 + 1 = a then
      sgnQ ((clR x c).1.2.getD j false) else 0).sum

/-- `linked C c a` on raw data. -/
def linkedR (k : ℕ) (x : RIn) (c a : ℕ) : Bool :=
  decide (a = 0) || (List.range k).any fun j => decide ((clR x c).1.1.getD j 0 + 1 = a)

def ipColR (k : ℕ) (x : RIn) (c a : ℕ) : ℚ := (1 / (2 * ((k : ℚ) + 1))) * linkR k x c a

/-- `G0mat` at positions (`i ≤ n`: shared vector `i`; `i > n`: clause `i - (n+1)`). -/
def G0R (k : ℕ) (x : RIn) (i j : ℕ) : ℚ :=
  if i ≤ nR x then
    (if j ≤ nR x then (if i = j then 1 else 0) else ipColR k x (j - (nR x + 1)) i)
  else if j ≤ nR x then ipColR k x (i - (nR x + 1)) j
  else ((List.range (nR x + 1)).map fun a =>
      ipColR k x (i - (nR x + 1)) a * ipColR k x (j - (nR x + 1)) a).sum +
    (if i = j then 1 / (4 * ((k : ℚ) + 1)) else 0)

/-- Free positions (`slotB`) at positions. -/
def slotR (k : ℕ) (x : RIn) (i j : ℕ) : Bool :=
  if i ≤ nR x then
    (if j ≤ nR x then decide (i < j) else !linkedR k x (j - (nR x + 1)) i)
  else if j ≤ nR x then false else decide (i ≤ j)

/-- The list of free coordinates, as position pairs. -/
def slots (k : ℕ) (x : RIn) : List (ℕ × ℕ) :=
  (List.range (DR x)).flatMap fun i =>
    ((List.range (DR x)).filter fun j => slotR k x i j).map fun j => (i, j)

/-- Coordinate vector read at a position pair (`yAt`). -/
def yAtR (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ := y.getD (sl.idxOf (i, j)) 0

def deltaR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ :=
  if i ≤ nR x then
    (if j ≤ nR x then
      (if i < j then yAtR sl y i j else if j < i then yAtR sl y j i else 0)
    else if linkedR k x (j - (nR x + 1)) i = true then
      linkR k x (j - (nR x + 1)) i * yAtR sl y j j else yAtR sl y i j)
  else if j ≤ nR x then
    (if linkedR k x (i - (nR x + 1)) j = true then
      linkR k x (i - (nR x + 1)) j * yAtR sl y i i else yAtR sl y j i)
  else (if i ≤ j then yAtR sl y i j else yAtR sl y j i)

def gramR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ :=
  G0R k x i j + deltaR k x sl y i j

def gramM (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) : RawMat :=
  mk (DR x) (gramR k x sl y)

def cutVecR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (v : List ℚ) : List ℚ :=
  sl.map fun l => if l.1 = l.2 then
      getV v l.1 * getV v l.1 + 2 * getV v l.1 * ((List.range (nR x + 1)).map fun a =>
        if linkedR k x (l.1 - (nR x + 1)) a = true then
          linkR k x (l.1 - (nR x + 1)) a * getV v a else 0).sum
    else 2 * getV v l.1 * getV v l.2

def objVecR (x : RIn) (sl : List (ℕ × ℕ)) : List ℚ :=
  sl.map fun l => if l.1 = l.2 then wR x (l.1 - (nR x + 1)) else 0

def objQR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) : ℚ :=
  ((List.range (MR x)).map fun c =>
    wR x c * gramR k x sl y (nR x + 1 + c) (nR x + 1 + c)).sum

/-! ## Counts and the iteration -/

def dR (k : ℕ) (x : RIn) : ℕ := (slots k x).length

def volR (k : ℕ) (x : RIn) : ℚ :=
  (4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ)) /
    ((x.2 / 8) * ((1 / (2 * (MR x : ℚ) + 4 * ((k : ℚ) + 1))) / (2 * (DR x : ℚ) * k))) ^ 2

def itersR (k : ℕ) (x : RIn) : ℕ :=
  (2 * dR k x + 2) * (dR k x * (Nat.log 2 ⌈volR k x⌉₊ + 1))

def precR (k : ℕ) (x : RIn) : ℕ := 2 * itersR k x + 16 + 5 * dR k x

/-- The clipping bound. -/
def bndR (k : ℕ) (x : RIn) : ℕ := 64 * (DR x + 2) * (precR k x + k + DR x + 10)

abbrev RState := List ℚ × RawMat × List ℚ

def initR (k : ℕ) (x : RIn) : RState :=
  (mkV (dR k x) fun _ => 0,
    mk (dR k x) (fun i j => if i = j then 4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ) else 0),
    mkV (dR k x) fun _ => 0)

/-- One raw iteration (`b`: clip bound, `p`: precision). -/
def stepR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (b p : ℕ) (st : RState) : RState :=
  if (psdRaw b (gramM k x sl st.1)).isSome = true then
    ((cutR p sl.length st.1 st.2.1
        (cutVecR k x sl ((psdRaw b (gramM k x sl st.1)).getD []))).1.map (clip b),
      (cutR p sl.length st.1 st.2.1
        (cutVecR k x sl ((psdRaw b (gramM k x sl st.1)).getD []))).2.map (List.map (clip b)),
      st.2.2)
  else
    ((cutR p sl.length st.1 st.2.1 (objVecR x sl)).1.map (clip b),
      (cutR p sl.length st.1 st.2.1 (objVecR x sl)).2.map (List.map (clip b)),
      if objQR k x sl st.2.2 < objQR k x sl st.1 then st.1 else st.2.2)

/-- The raw solver. -/
def fR (k : ℕ) (x : RIn) : RawMat :=
  gramM k x (slots k x)
    ((stepR k x (slots k x) (bndR k x) (precR k x))^[itersR k x] (initR k x)).2.2

/-! ## Spec-side vocabulary -/

/-- Position of an index of the Gram matrix (order `e, d_1, …, d_n, z_1, …, z_M`). -/
def posIdx {n M : ℕ} : Idx n M → ℕ
  | Sum.inl a => a.val
  | Sum.inr c => n + 1 + c.val

/-- The spec-side clip bound. -/
def bndS {k : ℕ} (C : ConjInstance k) (τ : ℚ) : ℕ :=
  64 * (gramDim C + 2) * (prec C τ + k + gramDim C + 10)

/-- The Gram matrix reindexed by `Fin (n + 1 + M)` (as in `gramWitness`). -/
def finGram {k : ℕ} (C : ConjInstance k) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) :
    Matrix (Fin (C.n + 1 + C.M)) (Fin (C.n + 1 + C.M)) ℚ :=
  G.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

end SPT

end

-- ===== Solutions/Sol_sdppt_Cut.lean =====
section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)

namespace SPT.Cut

theorem sqrt_rec (n : ℕ) : Nat.sqrt n =
    if (2 * Nat.sqrt (n / 4) + 1) ^ 2 ≤ n then 2 * Nat.sqrt (n / 4) + 1 else 2 * Nat.sqrt (n / 4) := by
  set r := Nat.sqrt (n / 4)
  have h1 : r * r ≤ n / 4 := Nat.sqrt_le _
  have h2 : n / 4 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have h1' : 4 * (r * r) ≤ n := by omega
  have h2' : n < 4 * ((r + 1) * (r + 1)) := by omega
  split_ifs with h
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · nlinarith
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · push Not at h; nlinarith

theorem sqrtStep_eq (n m : ℕ) : sqrtStep n (Nat.sqrt (n / 4 ^ (m + 1))) m = Nat.sqrt (n / 4 ^ m) := by
  have e1 : n / 4 ^ (m + 1) = n / 4 ^ m / 4 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [sqrt_rec (n / 4 ^ m), sqrtStep, e1, e2]

theorem sqrtR_fold (n : ℕ) : ∀ M, (List.range M).reverse.foldl (fun t m => sqrtStep n t m)
    (Nat.sqrt (n / 4 ^ M)) = Nat.sqrt n := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, sqrtStep_eq, ih]

theorem sqrtR_of_lt (n M : ℕ) (h : n < 4 ^ M) : sqrtR n M = Nat.sqrt n := by
  have h0 : n / 4 ^ M = 0 := Nat.div_eq_of_lt h
  have := sqrtR_fold n M
  rw [h0, Nat.sqrt_zero] at this
  exact this

theorem sqrtR_size (n : ℕ) : sqrtR n n.size = Nat.sqrt n := by
  apply sqrtR_of_lt
  calc n < 2 ^ n.size := Nat.lt_size_self n
    _ ≤ 4 ^ n.size := Nat.pow_le_pow_left (by norm_num) _

theorem sqrtLowR_eq (m : ℕ) (x : ℚ) : sqrtLowR m x = sqrtLow m x := by
  unfold sqrtLowR sqrtLow; rw [sqrtR_size]

theorem range_map_eq {σ β : Type} (es : List σ) (F : ℕ → β) (G : σ → β)
    (h : ∀ j (hj : j < es.length), F j = G es[j]) : (List.range es.length).map F = es.map G := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  simp at h1
  exact h _ h1

theorem getV_map {σ : Type} (es : List σ) (a : σ → ℚ) (j : ℕ) (hj : j < es.length) :
    getV (es.map a) j = a es[j] := by
  unfold getV; simp [hj]

theorem getE_rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) (i j : ℕ) (hi : i < es.length)
    (hj : j < es.length) : getE (rmE es Q) i j = Q es[i] es[j] := by
  unfold getE rmE; simp [hi, hj]

theorem card_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) : Fintype.card σ = es.length := by
  rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x; simp [hall]

theorem sum_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (f : σ → ℚ) : ∑ i, f i = (es.map f).sum := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x; simp [hall]

theorem row_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (a : σ → ℚ) (Q : Matrix σ σ ℚ) (i : ℕ) (hi : i < es.length) :
    ((List.range es.length).map fun j => getE (rmE es Q) i j * getV (es.map a) j).sum =
      (Matrix.mulVec Q a) es[i] := by
  rw [range_map_eq es _ (fun j => Q es[i] j * a j), Matrix.mulVec, dotProduct, sum_eq es hnd hall]
  intro j hj
  rw [getE_rmE es Q i j hi hj, getV_map es a j hj]

theorem quad_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (a : σ → ℚ) (Q : Matrix σ σ ℚ) :
    ((List.range es.length).map fun i => getV (es.map a) i *
      ((List.range es.length).map fun j => getE (rmE es Q) i j * getV (es.map a) j).sum).sum =
      a ⬝ᵥ (Matrix.mulVec Q a) := by
  rw [range_map_eq es _ (fun i => a i * (Matrix.mulVec Q a) i), dotProduct, sum_eq es hnd hall]
  intro j hj
  rw [getV_map es a j hj, row_eq es hnd hall a Q j hj]

end SPT.Cut

namespace SPT.Cut

theorem sqrtStep_growth (n t m : ℕ) : (encNat (sqrtStep n t m)).length ≤ (encNat t).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  unfold sqrtStep
  split_ifs
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega

abbrev eS := encPair (encPair (encPair encNat encUnary) encNat) encUnary

theorem sqrtStep_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => sqrtStep p.1.1.1 p.1.2 p.2) eS encNat := by
  have h1 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2 + 1) eS encNat := by
    fun_prop
  have h0 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2) eS encNat := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (2 * p.1.2 + 1) ^ 2) eS encNat :=
    ComputableTidilyInPolyTime.binary_pow' h1 (ComputableTidilyInPolyTime.const 2)
  have h3 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.2) eS encUnary := by
    fun_prop
  have h4 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) eS encNat := by
    fun_prop
  have h5 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 / 2 ^ (2 * p.2)) eS
      encNat :=
    ComputableTidilyInPolyTime.binary_div' h4 (ComputableTidilyInPolyTime.binary_two_pow.comp h3)
  exact .of_tidy (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' h2 h5) h1 h0)

theorem sqrtR_pt : ComputableInPolyTime (fun p : ℕ × ℕ => sqrtR p.1 p.2) (encPair encNat encUnary) encNat := by
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).reverse) (encPair encNat encUnary)
      (encList encUnary) := by
    fun_prop
  unfold sqrtR
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (par := id)
    (step := fun (p : ℕ × ℕ) t m => sqrtStep p.1 t m) id' hl (const 0) sqrtStep_pt
    (growth := fun _ => 1) (.const 1) (fun x state value _ => sqrtStep_growth _ _ _)

@[fun_prop] theorem sqrtR_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => sqrtR (f a) (g a)) input encNat :=
  sqrtR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem toNat_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => (f a).toNat) input encNat :=
  intBin_toNat.comp hf

theorem sqrtLowR_pt : ComputableInPolyTime (fun p : ℕ × ℚ => sqrtLowR p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold sqrtLowR
  fun_prop

@[fun_prop] theorem sqrtLowR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => sqrtLowR (f a) (g a)) input encRat :=
  sqrtLowR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem dyRoundR_pt : ComputableInPolyTime (fun p : ℕ × ℚ => dyRoundR p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold dyRoundR
  fun_prop

@[fun_prop] theorem dyRoundR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => dyRoundR (f a) (g a)) input encRat :=
  dyRoundR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

end SPT.Cut

namespace SPT

theorem cutR_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (p : ℕ) (c a : σ → ℚ) (Q : Matrix σ σ ℚ) :
    cutR p es.length (es.map c) (rmE es Q) (es.map a) =
      (es.map (cutUpdate p c Q a).1, rmE es (cutUpdate p c Q a).2) := by
  unfold cutR
  rw [Cut.quad_eq es hnd hall]
  simp only [cutUpdate, qStar, slack, Cut.card_eq es hnd hall, Cut.sqrtLowR_eq]
  split_ifs with h
  · rfl
  · refine Prod.ext ?_ ?_
    · simp only [mkV]
      apply Cut.range_map_eq
      intro j hj
      rw [Cut.getV_map es c j hj, Cut.row_eq es hnd hall a Q j hj, dyRoundR, dyRound]
    · simp only [mk]
      conv_rhs => rw [rmE]
      apply Cut.range_map_eq
      intro i hi
      apply Cut.range_map_eq
      intro j hj
      rw [Cut.getE_rmE es Q i j hi hj, Cut.row_eq es hnd hall a Q i hi,
        Cut.row_eq es hnd hall a Q j hj, Matrix.of_apply, Matrix.of_apply, dyRoundR, dyRound]


theorem cutR_pt : ComputableInPolyTime
    (fun z : (ℕ × ℕ) × (List ℚ × RawMat × List ℚ) => cutR z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encPair encUnary encUnary)
      (encPair (encList Encoding.encRat) (encPair encRawMat (encList Encoding.encRat))))
    (encPair (encList Encoding.encRat) encRawMat) := by
  unfold cutR mkV mk getE getV encRawMat
  fun_prop

end SPT


end

-- ===== Solutions/Sol_sdppt_PsdRef.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

namespace PsdRef

/-- Output of a forward state after back-substitution. -/
def result (b : ℕ) (st : PState) : Option (List ℚ) :=
  if st.2.2.2.1 = true then some (st.2.2.1.foldl (liftStep b) st.2.2.2.2) else none

lemma fwd_done (b : ℕ) (st : PState) (h : st.2.2.2.1 = true) : fwd b st = st := by
  unfold fwd; simp [h]

lemma iter_done (b k : ℕ) (st : PState) (h : st.2.2.2.1 = true) : (fwd b)^[k] st = st :=
  Function.iterate_fixed (fwd_done b st h) k

lemma getE_mk (N : ℕ) (g : ℕ → ℕ → ℚ) (i j : ℕ) (hi : i < N) (hj : j < N) :
    getE (mk N g) i j = g i j := by
  simp [getE, mk, hi, hj]

lemma getV_mkV (N : ℕ) (g : ℕ → ℚ) (i : ℕ) (hi : i < N) : getV (mkV N g) i = g i := by
  simp [getV, mkV, hi]

lemma getV_ofFn {n : ℕ} (v : Fin n → ℚ) (i : ℕ) (hi : i < n) : getV (List.ofFn v) i = v ⟨i, hi⟩ := by
  simp [getV, hi]

lemma clip_of_small {b : ℕ} {q : ℚ} (h : small b q) : clip b q = q := by
  simp [clip, h.1, h.2]

lemma trace_entries {P : ℚ → Prop} : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ},
    TraceAll P m A → ∀ i j, P (A i j)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => h.1

lemma ofFn_eq_mkV {n : ℕ} (f : Fin n → ℚ) (g : ℕ → ℚ) (h : ∀ i : Fin n, f i = g i) :
    List.ofFn f = mkV n g := by
  apply List.ext_getElem
  · simp [mkV]
  · intro i h1 h2; simp [mkV, h]

lemma sum_range_eq (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i)]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ]; simp [ih]

lemma idx_find {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) (x : α), l.find? p = some x → (l.map p).idxOf true = l.idxOf x
  | [], x, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · simp [ha] at h
      subst h
      simp [ha]
    · have ha' : p a = false := by simpa using ha
      rw [List.find?_cons, ha'] at h
      have hx : p x = true := List.find?_some h
      have hxa : x ≠ a := by rintro rfl; simp [hx] at ha'
      rw [List.map_cons, ha', List.idxOf_cons_ne _ (by simp), List.idxOf_cons_ne _ (Ne.symm hxa),
        idx_find p l x h]

lemma idx_none {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.find? p = none → (l.map p).idxOf true = l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.find?_cons] at h
    cases ha : p a
    · rw [ha] at h
      rw [List.map_cons, ha, List.idxOf_cons_ne _ (by simp), idx_none p l h]; simp
    · rw [ha] at h; simp at h

theorem main (b : ℕ) : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (B : RawMat)
    (L : List (ℚ × List ℚ)) (k : ℕ), TraceAll (small b) m A →
    (∀ v, psdWitness m A = some v → ∀ i, small b (v i)) →
    (∀ i j : Fin m, getE B i j = A i j) →
    result b ((fwd b)^[m + k] (m, B, L, false, [])) =
      (psdWitness m A).map (fun v => L.foldl (liftStep b) (List.ofFn v)) := by
  intro m
  induction m with
  | zero =>
    intro A B L k _ _ _
    rw [Function.iterate_fixed (by unfold fwd; simp)]
    simp [result, psdWitness]
  | succ m ih =>
    intro A B L k hT hv hB
    rw [show m + 1 + k = (m + k) + 1 by omega, Function.iterate_succ_apply]
    have h00 : getE B 0 0 = A 0 0 := by simpa using hB 0 0
    have h0s : ∀ j : Fin m, getE B 0 (j + 1) = A 0 j.succ := fun j => by simpa using hB 0 j.succ
    have hs0 : ∀ j : Fin m, getE B (j + 1) 0 = A j.succ 0 := fun j => by simpa using hB j.succ 0
    have hss : ∀ i j : Fin m, getE B (i + 1) (j + 1) = A i.succ j.succ := fun i j => by
      simpa using hB i.succ j.succ
    by_cases hneg : A 0 0 < 0
    · have hf : fwd b (m + 1, B, L, false, []) =
          (m + 1, B, L, true, mkV (m + 1) fun i => if i = 0 then 1 else 0) := by
        unfold fwd; simp [h00, hneg]
      rw [hf, iter_done _ _ _ rfl]
      simp only [result, psdWitness, hneg, if_true, Option.map_some]
      congr 2
      symm; apply ofFn_eq_mkV
      intro i; cases i using Fin.cases <;> simp
    by_cases hz : A 0 0 = 0
    · have hpiv : pivIdx B (m + 1) =
          ((List.finRange m).map fun j => decide (A 0 j.succ ≠ 0)).idxOf true := by
        unfold pivIdx
        rw [Nat.add_sub_cancel, ← List.map_coe_finRange_eq_range, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j _
        simp [h0s j]
      cases hfind : (List.finRange m).find? (fun j => A 0 j.succ ≠ 0) with
      | some j =>
        have hpj : pivIdx B (m + 1) = j.val := by
          rw [hpiv, idx_find _ _ _ hfind, List.idxOf_finRange]
        have hW : psdWitness (m + 1) A =
            some (Fin.cons (-(A j.succ j.succ + 1) / (2 * A 0 j.succ)) (Pi.single j 1)) := by
          rw [psdWitness]; simp only [hz, lt_irrefl, if_false, if_true, hfind]
        have ht := hv _ hW 0
        simp only [Fin.cons_zero] at ht
        have hf : fwd b (m + 1, B, L, false, []) =
            (m + 1, B, L, true, mkV (m + 1) fun i =>
              if i = 0 then -(A j.succ j.succ + 1) / (2 * A 0 j.succ)
              else if i = j.val + 1 then 1 else 0) := by
          unfold fwd
          simp only [hpj, h00, hz, lt_irrefl, if_false, if_true, j.2, Nat.add_sub_cancel,
            Bool.false_or, beq_iff_eq, Nat.add_one_ne_zero]
          simp only [hss j j, h0s j, clip_of_small ht]
        rw [hf, iter_done _ _ _ rfl, hW]
        simp only [result, if_true, Option.map_some]
        congr 2
        symm; apply ofFn_eq_mkV
        intro i; cases i using Fin.cases with
        | zero => simp
        | succ i =>
          simp only [Fin.cons_succ, Fin.val_succ, Nat.add_one_ne_zero, if_false, Nat.add_right_cancel_iff,
            Pi.single_apply, Fin.ext_iff]
      | none =>
        have hpj : pivIdx B (m + 1) = m := by
          rw [hpiv, idx_none _ _ hfind, List.length_finRange]
        have hzero : ∀ j : Fin m, A 0 j.succ = 0 := by
          intro j
          have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simpa using this
        have hW : psdWitness (m + 1) A =
            (psdWitness m (fun i j => A i.succ j.succ)).map (Fin.cons 0) := by
          rw [psdWitness]; simp only [hz, lt_irrefl, if_false, if_true, hfind]
        have hf : fwd b (m + 1, B, L, false, []) =
            (m, mk m (fun i j => getE B (i + 1) (j + 1)), (0, []) :: L, false, []) := by
          unfold fwd
          simp [hpj, h00, hz]
        rw [hf, ih (fun i j => A i.succ j.succ) _ _ k (hT.2.1 hz hzero) ?_ ?_, hW]
        · cases hw : psdWitness m (fun i j => A i.succ j.succ) with
          | none => simp
          | some w =>
            simp [List.ofFn_succ, liftStep]
        · intro v hv' i
          have := hv _ (by rw [hW, hv']; rfl) i.succ
          simpa using this
        · intro i j
          rw [getE_mk _ _ _ _ i.2 j.2, hss]
    · have hpos : 0 < A 0 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hz)
      have hW : psdWitness (m + 1) A =
          (psdWitness m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)).map
            (fun v => Fin.cons (-(∑ j, A 0 j.succ * v j) / A 0 0) v) := by
        rw [psdWitness]; simp only [hneg, hz, if_false]
      have hT' := hT.2.2 hpos
      have hf : fwd b (m + 1, B, L, false, []) =
          (m, mk m (fun i j => clip b (getE B (i + 1) (j + 1) -
              getE B (i + 1) 0 * getE B 0 (j + 1) / getE B 0 0)),
            (getE B 0 0, mkV m fun j => getE B 0 (j + 1)) :: L, false, []) := by
        unfold fwd
        simp [h00, hneg, hz]
      rw [hf, ih _ _ _ k hT' ?_ ?_, hW]
      · cases hw : psdWitness m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) with
        | none => simp
        | some w =>
          have hx := hv _ (by rw [hW, hw]; rfl) 0
          simp only [Fin.cons_zero] at hx
          have hl : liftStep b (List.ofFn w) (getE B 0 0, mkV m fun j => getE B 0 (j + 1)) =
              List.ofFn (Fin.cons (-(∑ j, A 0 j.succ * w j) / A 0 0) w : Fin (m + 1) → ℚ) := by
            rw [List.ofFn_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            unfold liftStep
            rw [if_neg (by rw [h00]; exact hz)]
            have hlen : (mkV m fun j => getE B 0 (j + 1)).length = m := by simp [mkV]
            rw [hlen, sum_range_eq, h00]
            congr 1
            rw [← clip_of_small hx]
            congr 3
            apply Finset.sum_congr rfl
            intro j _
            rw [getV_mkV _ _ _ j.2, getV_ofFn _ _ j.2, h0s]
          simp only [Option.map_some, List.foldl_cons, hl]
      · intro v hv' i
        have := hv _ (by rw [hW, hv']; rfl) i.succ
        simpa using this
      · intro i j
        rw [getE_mk _ _ _ _ i.2 j.2, hss, hs0, h0s, h00, clip_of_small (trace_entries hT' i j)]

end PsdRef

/-- Refinement of the raw pivoting test (no clip fires). -/
theorem psdRaw_rawMat (b m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hT : TraceAll (small b) m A) (hv : ∀ v, psdWitness m A = some v → ∀ i, small b (v i)) :
    psdRaw b (rawMat A) = (psdWitness m A).map List.ofFn := by
  have hlen : (rawMat A).length = m := by simp [rawMat]
  have key := PsdRef.main b m A (mk m (fun i j => clip b (getE (rawMat A) i j))) [] 0 hT hv
    (fun i j => by
      rw [PsdRef.getE_mk _ _ _ _ i.2 j.2, PsdRef.clip_of_small]
      · simp [getE, rawMat]
      · simpa [getE, rawMat] using PsdRef.trace_entries hT i j)
  simp only [Nat.add_zero, List.foldl_nil] at key
  rw [← key]
  unfold psdRaw psdInit PsdRef.result
  rw [hlen]

end SPT

end

-- ===== Solutions/Sol_sdppt_Edm.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT.Edm

open Matrix

def Ht (K : ℕ) (q : ℚ) : Prop := ∃ z w : ℤ, w ≠ 0 ∧ q * w = z ∧ |z| ≤ K ∧ |w| ≤ K

theorem Ht.mono {K K' : ℕ} (h : K ≤ K') {q : ℚ} (hq : Ht K q) : Ht K' q := by
  obtain ⟨z, w, hw, hqw, hz, hw'⟩ := hq
  exact ⟨z, w, hw, hqw, hz.trans (by exact_mod_cast h), hw'.trans (by exact_mod_cast h)⟩

theorem Ht.small {K b : ℕ} (hK : K ≤ 2 ^ b) {q : ℚ} (hq : Ht K q) : small b q := by
  obtain ⟨z, w, hw, hqw, hz, hw'⟩ := hq
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq : q = z / w := by rw [← hqw]; field_simp
  have hK' : ((K : ℤ) : ℚ) ≤ 2 ^ b := by exact_mod_cast hK
  constructor
  · rw [hq, abs_div]
    have h1 : (1 : ℚ) ≤ |(w : ℚ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw
    have h2 : |(z : ℚ)| ≤ K := by rw [← Int.cast_abs]; exact_mod_cast hz
    calc |(z : ℚ)| / |(w : ℚ)| ≤ |(z : ℚ)| := div_le_self (abs_nonneg _) h1
      _ ≤ K := h2
      _ ≤ 2 ^ b := by exact_mod_cast hK
  · have hd : ((q.den : ℤ)) ∣ w := by
      have := Rat.den_dvd z w
      rwa [Rat.divInt_eq_div, ← hq] at this
    have h3 : (q.den : ℤ) ≤ |w| := by
      have := Int.le_of_dvd (abs_pos.mpr hw) ((dvd_abs _ _).mpr hd)
      exact this
    have h4 : (q.den : ℤ) ≤ K := h3.trans hw'
    have h5 : (q.den : ℕ) ≤ K := by exact_mod_cast h4
    exact (by exact_mod_cast h5 : (q.den : ℚ) ≤ K).trans (by exact_mod_cast hK)

/-- Integer-scaled minors. -/
theorem minor_int {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (L H : ℕ)
    (hA : ∀ i j, ∃ z : ℤ, A i j * L = z ∧ |z| ≤ H)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u w : ι → Fin N) :
    ∃ z : ℤ, (A.submatrix u w).det * (L : ℚ) ^ Fintype.card ι = z ∧
      |z| ≤ ((Fintype.card ι).factorial * H ^ Fintype.card ι : ℕ) := by
  choose Z hZ using hA
  let Zm : Matrix ι ι ℤ := Matrix.of fun i j => Z (u i) (w j)
  refine ⟨Zm.det, ?_, ?_⟩
  · rw [Int.cast_det]
    have : (Zm.map fun x => (x : ℚ)) = (L : ℚ) • A.submatrix u w := by
      ext i j; simp [Zm, Matrix.map_apply, (hZ _ _).1, mul_comm]
    rw [this, det_smul, mul_comm]
  · have := Matrix.det_le (A := Zm) (abv := AbsoluteValue.abs) (x := (H : ℤ))
      (fun i j => (hZ _ _).2)
    simpa [nsmul_eq_mul] using this

/-- The invariant of the pivoting recursion relative to the original matrix `A0`. -/
def Inv {N m : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (A : Matrix (Fin m) (Fin m) ℚ) (s : ℕ)
    (σ : Fin s → Fin N) (e : Fin m → Fin N) (D : ℚ) : Prop :=
  D ≠ 0 ∧ ∀ (r : ℕ) (f g : Fin r → Fin m),
    (A0.submatrix (Sum.elim σ (e ∘ f)) (Sum.elim σ (e ∘ g))).det = D * (A.submatrix f g).det

theorem inv_init {N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) :
    Inv A0 A0 0 Fin.elim0 id 1 := by
  refine ⟨one_ne_zero, fun r f g => ?_⟩
  rw [one_mul, ← det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin r)).symm]
  congr 1

theorem inv_del {N m : ℕ} {A0 : Matrix (Fin N) (Fin N) ℚ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ}
    {s : ℕ} {σ : Fin s → Fin N} {e : Fin (m+1) → Fin N} {D : ℚ} (h : Inv A0 A s σ e D) :
    Inv A0 (fun i j => A i.succ j.succ) s σ (e ∘ Fin.succ) D :=
  ⟨h.1, fun r f g => h.2 r (Fin.succ ∘ f) (Fin.succ ∘ g)⟩

/-- Reindexing equivalence for the pivot step. -/
def pivEquiv (s r : ℕ) : Fin (s+1) ⊕ Fin r ≃ Fin s ⊕ Fin (r+1) where
  toFun := Sum.elim (Fin.cases (Sum.inr 0) (fun i => Sum.inl i)) (fun j => Sum.inr j.succ)
  invFun := Sum.elim (fun i => Sum.inl i.succ) (Fin.cases (Sum.inl 0) (fun j => Sum.inr j))
  left_inv := by
    rintro (x | x)
    · cases x using Fin.cases <;> simp
    · simp
  right_inv := by
    rintro (x | x)
    · simp
    · cases x using Fin.cases <;> simp

theorem det_schur {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin m =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).det := by
  set c : Fin (m+1) → ℚ := Fin.cons 0 (fun i => A i.succ 0 / A 0 0) with hc
  set B : Matrix (Fin (m+1)) (Fin (m+1)) ℚ := Matrix.of fun i j => A i j - c i * A 0 j with hB
  have hB0 : ∀ j, B 0 j = A 0 j := by intro j; simp [hB, hc]
  have h1 : A.det = B.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc])
    intro i j; rw [hB0]; simp [hB]
  rw [h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, B i.succ 0 = 0 := by
    intro i; simp only [hB, hc, Matrix.of_apply, Fin.cons_succ]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero, hB0]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, hB, hc, Matrix.of_apply, Fin.cons_succ]
  ring

theorem inv_piv {N m : ℕ} {A0 : Matrix (Fin N) (Fin N) ℚ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ}
    {s : ℕ} {σ : Fin s → Fin N} {e : Fin (m+1) → Fin N} {D : ℚ} (h : Inv A0 A s σ e D)
    (ha : A 0 0 ≠ 0) :
    Inv A0 (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) (s+1)
      (Fin.cons (e 0) σ) (e ∘ Fin.succ) (D * A 0 0) := by
  refine ⟨mul_ne_zero h.1 ha, fun r f g => ?_⟩
  have key := h.2 (r+1) (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))
  rw [← det_submatrix_equiv_self (pivEquiv s r)] at key
  have e1 : ((A0.submatrix (Sum.elim σ (e ∘ (Fin.cons 0 (Fin.succ ∘ f) : Fin (r+1) → Fin (m+1))))
      (Sum.elim σ (e ∘ (Fin.cons 0 (Fin.succ ∘ g) : Fin (r+1) → Fin (m+1))))).submatrix
      (pivEquiv s r) (pivEquiv s r)) =
      A0.submatrix (Sum.elim (Fin.cons (e 0) σ) ((e ∘ Fin.succ) ∘ f))
        (Sum.elim (Fin.cons (e 0) σ) ((e ∘ Fin.succ) ∘ g)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;> (try cases x using Fin.cases) <;>
      (try cases y using Fin.cases) <;> simp [pivEquiv]
  rw [e1] at key
  rw [key, det_schur _ (by simpa using ha), mul_assoc]
  congr 2

theorem inv_entry {N m : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (L H : ℕ) (hL : 1 ≤ L)
    (hA : ∀ i j, ∃ z : ℤ, A0 i j * L = z ∧ |z| ≤ H)
    {A : Matrix (Fin m) (Fin m) ℚ} {s : ℕ} {σ : Fin s → Fin N} {e : Fin m → Fin N} {D : ℚ}
    (h : Inv A0 A s σ e D) (hs : s + m ≤ N) (i j : Fin m) :
    Ht ((L*H+1) * N.factorial * (H+1)^N) (A i j) := by
  have hK1 : 1 ≤ (L*H+1) * N.factorial * (H+1)^N :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  by_cases h0 : A i j = 0
  · exact ⟨0, 1, one_ne_zero, by simp [h0], by simp; positivity, by rw [abs_one]; exact_mod_cast hK1⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact i.elim0)
  have h1 := h.2 1 ![i] ![j]
  have h0' := h.2 0 Fin.elim0 Fin.elim0
  rw [det_fin_one] at h1
  rw [show (A.submatrix (Fin.elim0 : Fin 0 → Fin m) Fin.elim0).det = 1 from det_isEmpty,
    mul_one] at h0'
  obtain ⟨z1, hz1, hz1b⟩ := minor_int A0 L H hA (Sum.elim σ (e ∘ ![i])) (Sum.elim σ (e ∘ ![j]))
  obtain ⟨z0, hz0, hz0b⟩ := minor_int A0 L H hA (Sum.elim σ (e ∘ (Fin.elim0 : Fin 0 → Fin m)))
    (Sum.elim σ (e ∘ Fin.elim0))
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero] at hz1 hz1b hz0 hz0b
  rw [h1] at hz1
  rw [h0'] at hz0
  simp only [submatrix_apply, Matrix.cons_val_zero] at hz1
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hz1ne : z1 ≠ 0 := by
    intro hc; rw [hc] at hz1; push_cast at hz1
    exact (mul_ne_zero (mul_ne_zero h.1 h0) (pow_ne_zero _ hLq)) hz1
  have hz0ne : z0 ≠ 0 := by
    intro hc; rw [hc] at hz0; push_cast at hz0
    exact (mul_ne_zero h.1 (pow_ne_zero _ hLq)) hz0
  have hH : 1 ≤ H := by
    by_contra hH
    have : H = 0 := by omega
    subst this
    rw [zero_pow (by omega), mul_zero] at hz1b
    push_cast at hz1b
    exact hz1ne (abs_nonpos_iff.mp hz1b)
  refine ⟨z1, L * z0, mul_ne_zero (by exact_mod_cast (show L ≠ 0 by omega)) hz0ne, ?_, ?_, ?_⟩
  · push_cast
    rw [← hz0, ← hz1]; ring
  · refine hz1b.trans ?_
    have : (s+1).factorial * H^(s+1) ≤ (L*H+1) * N.factorial * (H+1)^N := by
      calc (s+1).factorial * H^(s+1) ≤ N.factorial * (H+1)^N :=
            Nat.mul_le_mul (Nat.factorial_le (by omega))
              ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = 1 * N.factorial * (H+1)^N := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    exact_mod_cast this
  · rw [abs_mul]
    have h2 : |(L : ℤ)| = L := abs_of_nonneg (by positivity)
    rw [h2]
    have h3 : (L : ℤ) * |z0| ≤ L * ((s.factorial * H^s : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hz0b (by positivity)
    refine h3.trans ?_
    have : L * (s.factorial * H^s) ≤ (L*H+1) * N.factorial * (H+1)^N := by
      calc L * (s.factorial * H^s) ≤ (L*H+1) * (N.factorial * (H+1)^N) :=
            Nat.mul_le_mul (by nlinarith)
              (Nat.mul_le_mul (Nat.factorial_le (by omega))
                ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
        _ = _ := by ring
    exact_mod_cast this

theorem trace_ht {N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (K : ℕ)
    (hent : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} {s : ℕ} {σ : Fin s → Fin N}
      {e : Fin m → Fin N} {D : ℚ}, Inv A0 A s σ e D → s + m ≤ N → ∀ i j, Ht K (A i j)) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (s : ℕ) (σ : Fin s → Fin N) (e : Fin m → Fin N)
      (D : ℚ), Inv A0 A s σ e D → s + m ≤ N → TraceAll (Ht K) m A
  | 0, _, _, _, _, _, _, _ => trivial
  | m+1, A, s, σ, e, D, h, hs =>
    ⟨hent h hs, fun _ _ => trace_ht A0 K hent m _ s σ _ D (inv_del h) (by omega),
      fun ha => trace_ht A0 K hent m _ (s+1) _ _ _ (inv_piv h ha.ne') (by omega)⟩

theorem trace_mono {P Q : ℚ → Prop} (hPQ : ∀ q, P q → Q q) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), TraceAll P m A → TraceAll Q m A
  | 0, _, _ => trivial
  | m+1, _, h => ⟨fun i j => hPQ _ (h.1 i j), fun h1 h2 => trace_mono hPQ m _ (h.2.1 h1 h2),
      fun h1 => trace_mono hPQ m _ (h.2.2 h1)⟩

/-- Structure of the output of `psdWitness`. -/
def Struct (P : ℚ → Prop) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : Prop :=
  ∃ (s : ℕ) (σ : Fin s → Fin m) (r0 r1 : Fin m) (x0 x1 : ℚ), Function.Injective σ ∧
    (∀ i, σ i ≠ r0) ∧ (∀ i, σ i ≠ r1) ∧ (A.submatrix σ σ).det ≠ 0 ∧
    (∀ i, (A *ᵥ v) (σ i) = 0) ∧
    (∀ q, (∀ i, σ i ≠ q) → v q = (if q = r0 then x0 else 0) + (if q = r1 then x1 else 0)) ∧
    (x1 = 0 ∨ x1 = 1) ∧ (x0 = 1 ∨ ∃ e1 e2, P e1 ∧ P e2 ∧ e2 ≠ 0 ∧ x0 = -(e1 + 1) / (2 * e2))

theorem mulVec_cons {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (t : ℚ) (v : Fin m → ℚ)
    (p : Fin (m+1)) :
    (A *ᵥ (Fin.cons t v : Fin (m+1) → ℚ)) p = A p 0 * t + ∑ k, A p k.succ * v k := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

theorem schur_mulVec {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (ha : A 0 0 ≠ 0)
    (v : Fin m → ℚ) (p : Fin m) :
    (A *ᵥ (Fin.cons (-(∑ j, A 0 j.succ * v j) / A 0 0) v : Fin (m+1) → ℚ)) p.succ =
      ((fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 : Matrix (Fin m) (Fin m) ℚ)
        *ᵥ v) p := by
  rw [mulVec_cons]
  simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have : ∑ k, A p.succ 0 * A 0 k.succ / A 0 0 * v k =
      A p.succ 0 / A 0 0 * ∑ k, A 0 k.succ * v k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [this]; field_simp; ring

theorem struct (P : ℚ → Prop) : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ),
    TraceAll P m A → psdWitness m A = some v → Struct P A v
  | 0, A, v, _, hv => by simp [psdWitness] at hv
  | m+1, A, v, hT, hv => by
    rw [psdWitness] at hv
    split_ifs at hv with ha hb
    · -- a < 0
      obtain rfl := (Option.some_inj.mp hv).symm
      refine ⟨0, Fin.elim0, 0, 0, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        by rw [det_isEmpty]; exact one_ne_zero, fun i => i.elim0, ?_, Or.inl rfl, Or.inl rfl⟩
      intro q _
      cases q using Fin.cases <;> simp
    · rcases hf : List.find? (fun j => decide (A 0 j.succ ≠ 0)) (List.finRange m) with _ | j
      · rw [hf] at hv
        have hb0 : ∀ j : Fin m, A 0 j.succ = 0 := by
          intro j
          have := List.find?_eq_none.mp hf j (List.mem_finRange j)
          simpa using this
        obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
        obtain ⟨s, σ, r0, r1, x0, x1, hinj, h0, h1, hdet, hker, hoff, hx1, hx0⟩ :=
          struct P m _ v' (hT.2.1 hb hb0) hv'
        refine ⟨s, Fin.succ ∘ σ, r0.succ, r1.succ, x0, x1, (Fin.succ_injective _).comp hinj,
          fun i => by simpa using h0 i, fun i => by simpa using h1 i, hdet, ?_, ?_, hx1, hx0⟩
        · intro i
          rw [Function.comp_apply, mulVec_cons, mul_zero, zero_add]
          exact hker i
        · intro q hq
          cases q using Fin.cases with
          | zero => simp [(Fin.succ_ne_zero _).symm]
          | succ k =>
            simp only [Fin.cons_succ, Fin.succ_inj]
            exact hoff k (fun i hi => hq i (by simp [hi]))
      · rw [hf] at hv
        have hj := List.find?_some hf
        simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at hj
        obtain rfl := (Option.some_inj.mp hv).symm
        refine ⟨0, Fin.elim0, 0, j.succ, _, 1, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, by rw [det_isEmpty]; exact one_ne_zero, fun i => i.elim0, ?_,
          Or.inr rfl, Or.inr ⟨A j.succ j.succ, A 0 j.succ, hT.1 _ _, hT.1 _ _, hj, rfl⟩⟩
        intro q _
        cases q using Fin.cases with
        | zero => simp [(Fin.succ_ne_zero _).symm]
        | succ k => simp [Pi.single_apply]
    · have hpos : 0 < A 0 0 := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm hb)
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨s, σ, r0, r1, x0, x1, hinj, h0, h1, hdet, hker, hoff, hx1, hx0⟩ :=
        struct P m _ v' (hT.2.2 hpos) hv'
      refine ⟨s+1, Fin.cons 0 (Fin.succ ∘ σ), r0.succ, r1.succ, x0, x1,
        Fin.cons_injective_iff.mpr ⟨?_, (Fin.succ_injective _).comp hinj⟩, ?_, ?_, ?_, ?_, ?_,
        hx1, hx0⟩
      · rintro ⟨i, hi⟩; exact Fin.succ_ne_zero _ hi
      · intro i
        cases i using Fin.cases with
        | zero => exact (Fin.succ_ne_zero _).symm
        | succ i => simpa using h0 i
      · intro i
        cases i using Fin.cases with
        | zero => exact (Fin.succ_ne_zero _).symm
        | succ i => simpa using h1 i
      · rw [det_schur _ (by simpa using hb)]
        refine mul_ne_zero (by simpa using hb) ?_
        convert hdet using 2
        ext i j
        simp only [of_apply, submatrix_apply, Fin.cons_succ, Fin.cons_zero, Function.comp_apply]
        rfl
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          rw [mulVec_cons]; field_simp; ring
        | succ i =>
          simp only [Fin.cons_succ, Function.comp_apply]
          rw [schur_mulVec A hb]
          exact hker i
      · intro q hq
        cases q using Fin.cases with
        | zero => exact absurd rfl (hq 0)
        | succ k =>
          simp only [Fin.cons_succ, Fin.succ_inj]
          exact hoff k (fun i hi => hq i.succ (by simp [hi]))

theorem cramer_step {m s : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (σ : Fin s → Fin m)
    (hσ : Function.Injective σ) (r0 r1 : Fin m) (h0 : ∀ i, σ i ≠ r0) (h1 : ∀ i, σ i ≠ r1)
    (x0 x1 : ℚ) (v : Fin m → ℚ) (hv : ∀ i, (A *ᵥ v) (σ i) = 0)
    (hoff : ∀ q, (∀ i, σ i ≠ q) → v q = (if q = r0 then x0 else 0) + (if q = r1 then x1 else 0))
    (p : Fin s) :
    (A.submatrix σ σ).det * v (σ p) = -(x0 * (A.submatrix σ (Function.update σ p r0)).det +
      x1 * (A.submatrix σ (Function.update σ p r1)).det) := by
  set M := A.submatrix σ σ with hM
  set c : Fin s → ℚ := (-x0) • (fun i => A (σ i) r0) + (-x1) • (fun i => A (σ i) r1) with hcdef
  have hr0 : r0 ∈ (Finset.univ.image σ)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact h0
  have hr1 : r1 ∈ (Finset.univ.image σ)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact h1
  have hMx : M *ᵥ (v ∘ σ) = c := by
    ext i
    have := hv i
    simp only [mulVec, dotProduct] at this ⊢
    rw [← Finset.sum_add_sum_compl (Finset.univ.image σ),
      Finset.sum_image (fun a _ b _ h => hσ h)] at this
    have hc : ∑ q ∈ (Finset.univ.image σ)ᶜ, A (σ i) q * v q =
        x0 * A (σ i) r0 + x1 * A (σ i) r1 := by
      rw [Finset.sum_congr rfl (fun q hq => by
        rw [hoff q (by
          simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
            not_exists] at hq
          exact hq)])]
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', hr0, hr1,
        if_true]
      ring
    rw [hc] at this
    simp only [hM, submatrix_apply, Function.comp_apply, hcdef, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination this
  have h2 : M.det • (v ∘ σ) = M.cramer c := by
    rw [cramer_eq_adjugate_mulVec, ← hMx, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h3 := congrFun h2 p
  rw [cramer_apply] at h3
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h3
  rw [h3, hcdef, det_updateCol_add, det_updateCol_smul, det_updateCol_smul]
  have hu : ∀ r, M.updateCol p (fun i => A (σ i) r) = A.submatrix σ (Function.update σ p r) := by
    intro r
    ext i j
    by_cases hj : j = p
    · subst hj; simp [hM]
    · simp [hM, hj]
  rw [hu, hu]
  ring

theorem ht_x0 {K : ℕ} {x0 : ℚ} (hK : 1 ≤ K)
    (hx0 : x0 = 1 ∨ ∃ e1 e2, Ht K e1 ∧ Ht K e2 ∧ e2 ≠ 0 ∧ x0 = -(e1 + 1) / (2 * e2)) :
    Ht (2 * K ^ 2) x0 := by
  have hK2 : (1 : ℤ) ≤ ((2 * K ^ 2 : ℕ) : ℤ) := by
    have : 1 ≤ 2 * K ^ 2 := by nlinarith
    exact_mod_cast this
  rcases hx0 with rfl | ⟨e1, e2, ⟨n1, d1, hd1, he1, hn1b, hd1b⟩, ⟨n2, d2, hd2, he2, hn2b, hd2b⟩,
    he2ne, rfl⟩
  · exact ⟨1, 1, one_ne_zero, by simp, by simpa using hK2, by simpa using hK2⟩
  have hn2 : n2 ≠ 0 := by
    rintro rfl
    have : (d2 : ℚ) ≠ 0 := by exact_mod_cast hd2
    simp at he2
    tauto
  refine ⟨-(n1 + d1) * d2, 2 * n2 * d1, by positivity, ?_, ?_, ?_⟩
  · have hd1q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd1
    have hd2q : (d2 : ℚ) ≠ 0 := by exact_mod_cast hd2
    have hn2q : (n2 : ℚ) ≠ 0 := by exact_mod_cast hn2
    have he1' : e1 = n1 / d1 := by rw [← he1]; field_simp
    have he2' : e2 = n2 / d2 := by rw [← he2]; field_simp
    rw [he1', he2']
    push_cast
    field_simp
  · rw [abs_mul, abs_neg]
    have h1 : |n1 + d1| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
    have : |n1 + d1| * |d2| ≤ (2 * K) * K :=
      mul_le_mul h1 hd2b (abs_nonneg _) (by positivity)
    push_cast; nlinarith
  · rw [abs_mul, abs_mul]
    have : |n2| * |d1| ≤ K * K := mul_le_mul hn2b hd1b (abs_nonneg _) (by positivity)
    push_cast; simp only [abs_two]; nlinarith

theorem ht_zero {K : ℕ} (hK : 1 ≤ K) : Ht K 0 :=
  ⟨0, 1, one_ne_zero, by simp, by simp, by simpa using (by exact_mod_cast hK : (1 : ℤ) ≤ K)⟩

theorem ht_add_one {K : ℕ} {x : ℚ} (hx : Ht K x) : Ht (2 * K) (x + 1) := by
  obtain ⟨n, d, hd, hxd, hn, hdb⟩ := hx
  refine ⟨n + d, d, hd, by push_cast; rw [← hxd]; ring, ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (by linarith)
  · push_cast; linarith [abs_nonneg d]

theorem ht_cramer {K : ℕ} (hK : 1 ≤ K) {v x0 x1 F0 F1 F2 Ls : ℚ} {z0 z1 z2 : ℤ}
    (hz0 : z0 ≠ 0) (h : F0 * v = -(x0 * F1 + x1 * F2)) (h0 : F0 * Ls = z0) (h1 : F1 * Ls = z1)
    (h2 : F2 * Ls = z2) (hb0 : |z0| ≤ K) (hb1 : |z1| ≤ K) (hb2 : |z2| ≤ K)
    (hx : Ht (2 * K ^ 2) x0) (hx1 : x1 = 0 ∨ x1 = 1) : Ht (4 * K ^ 3) v := by
  obtain ⟨n, d, hd, hxd, hn, hdb⟩ := hx
  push_cast at hn hdb
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hnz1 : |n * z1| ≤ 2 * K ^ 2 * K := by
    rw [abs_mul]; exact mul_le_mul hn hb1 (abs_nonneg _) (by positivity)
  have hdz2 : |d * z2| ≤ 2 * K ^ 2 * K := by
    rw [abs_mul]; exact mul_le_mul hdb hb2 (abs_nonneg _) (by positivity)
  have hz0d : |z0 * d| ≤ K * (2 * K ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hb0 hdb (abs_nonneg _) hK0
  have hK3 : (K : ℤ) * (2 * K ^ 2) ≤ 4 * K ^ 3 := by nlinarith [pow_nonneg hK0 3]
  rcases hx1 with rfl | rfl
  · refine ⟨-(n * z1), z0 * d, mul_ne_zero hz0 hd, ?_, ?_, ?_⟩
    · push_cast
      rw [← hxd, ← h0, ← h1]
      linear_combination (Ls * d) * h
    · push_cast; rw [abs_neg]; nlinarith [pow_nonneg hK0 3]
    · push_cast; linarith
  · refine ⟨-(n * z1 + d * z2), z0 * d, mul_ne_zero hz0 hd, ?_, ?_, ?_⟩
    · push_cast
      rw [← hxd, ← h0, ← h1, ← h2]
      linear_combination (Ls * d) * h
    · push_cast; rw [abs_neg]
      exact (abs_add_le _ _).trans (by nlinarith [pow_nonneg hK0 3])
    · push_cast; linarith

theorem arith (m L H : ℕ) (hL : 1 ≤ L) :
    4 * ((L*H+1) * m.factorial * (H+1)^m) ^ 3 ≤ (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) := by
  have hHX : H + 1 ≤ L * H + 1 := by nlinarith
  have hf : m.factorial ≤ (m+2)^m := (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) m)
  have hK : (L*H+1) * m.factorial * (H+1)^m ≤ (L*H+1)^(m+1) * (m+2)^m := by
    calc (L*H+1) * m.factorial * (H+1)^m ≤ (L*H+1) * (m+2)^m * (L*H+1)^m :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hf) (Nat.pow_le_pow_left hHX m)
      _ = _ := by ring
  calc 4 * ((L*H+1) * m.factorial * (H+1)^m) ^ 3 ≤ (m+2)^2 * ((L*H+1)^(m+1) * (m+2)^m) ^ 3 :=
        Nat.mul_le_mul (show 4 ≤ (m+2)^2 from (show 4 = 2^2 by norm_num) ▸
          Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left hK 3)
    _ = (m+2)^(3*m+2) * (L*H+1)^(3*m+3) := by ring
    _ ≤ (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))

end SPT.Edm

namespace SPT

open Matrix

/-- Edmonds-type bound: for an integer-scaled matrix, all matrices met by the pivoting recursion
and its output have height at most `2^b`. -/
theorem psd_small (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (L H b : ℕ) (hL : 1 ≤ L)
    (hA : ∀ i j, ∃ z : ℤ, A i j * L = z ∧ |z| ≤ H)
    (hb : (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) ≤ 2 ^ b) :
    TraceAll (small b) m A ∧ ∀ v, psdWitness m A = some v → ∀ i, small b (v i) := by
  set K := (L*H+1) * m.factorial * (H+1)^m with hKdef
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK3 : K ≤ K^3 := Nat.le_self_pow (by norm_num) K
  have hK23 : K^2 ≤ K^3 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hKK : K ≤ 4 * K^3 := by omega
  have hbig : 4 * K^3 ≤ 2^b := (Edm.arith m L H hL).trans hb
  have htr : TraceAll (Edm.Ht K) m A :=
    Edm.trace_ht A K (fun h hs i j => Edm.inv_entry A L H hL hA h hs i j) m A 0 Fin.elim0 id 1
      (Edm.inv_init A) (by simp)
  refine ⟨Edm.trace_mono (fun q hq => (hq.mono hKK).small hbig) m A htr, ?_⟩
  intro v hv i
  refine Edm.Ht.small hbig ?_
  obtain ⟨s, σ, r0, r1, x0, x1, hinj, h0, h1, hdet, hker, hoff, hx1, hx0⟩ :=
    Edm.struct _ m A v htr hv
  have hx0' := Edm.ht_x0 hK1 hx0
  have hK2 : 2 * K^2 ≤ 4 * K^3 := by omega
  by_cases hi : ∃ p, σ p = i
  · obtain ⟨p, rfl⟩ := hi
    have hcr := Edm.cramer_step A σ hinj r0 r1 h0 h1 x0 x1 v hker hoff p
    have hsm : s ≤ m := Fin.le_of_injective σ hinj
    obtain ⟨z0, hz0, hb0⟩ := Edm.minor_int A L H hA σ σ
    obtain ⟨z1, hz1, hb1⟩ := Edm.minor_int A L H hA σ (Function.update σ p r0)
    obtain ⟨z2, hz2, hb2⟩ := Edm.minor_int A L H hA σ (Function.update σ p r1)
    simp only [Fintype.card_fin] at hz0 hb0 hz1 hb1 hz2 hb2
    have hsK : s.factorial * H^s ≤ K := by
      calc s.factorial * H^s ≤ m.factorial * (H+1)^m :=
            Nat.mul_le_mul (Nat.factorial_le hsm)
              ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hsm))
        _ = 1 * m.factorial * (H+1)^m := by ring
        _ ≤ K := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    have hsK' : ((s.factorial * H^s : ℕ) : ℤ) ≤ K := by exact_mod_cast hsK
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have hz0ne : z0 ≠ 0 := by
      intro hc; rw [hc] at hz0; push_cast at hz0
      exact (mul_ne_zero hdet (pow_ne_zero _ hLq)) hz0
    exact Edm.ht_cramer hK1 hz0ne hcr hz0 hz1 hz2 (hb0.trans hsK') (hb1.trans hsK')
      (hb2.trans hsK') hx0' hx1
  · push Not at hi
    rw [hoff i hi]
    have hx0'' := hx0'.mono hK2
    have hz := Edm.ht_zero (K := 4 * K^3) (by omega)
    have h1' : Edm.Ht (4 * K^3) 1 := ⟨1, 1, one_ne_zero, by simp, by simpa using
      (by exact_mod_cast (show 1 ≤ 4 * K^3 by omega) : (1 : ℤ) ≤ ((4 * K^3 : ℕ) : ℤ)),
      by simpa using
      (by exact_mod_cast (show 1 ≤ 4 * K^3 by omega) : (1 : ℤ) ≤ ((4 * K^3 : ℕ) : ℤ))⟩
    have hx01 : Edm.Ht (4 * K^3) (x0 + 1) :=
      (Edm.ht_add_one hx0').mono (by omega)
    rcases hx1 with rfl | rfl <;> split_ifs <;> (try simp only [add_zero, zero_add]) <;> assumption

end SPT

end

-- ===== Solutions/Sol_sdppt_Inst.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

variable {k : ℕ} (C : ConjInstance k) (τ : ℚ)

/-- An enumeration of the free coordinates matching the raw slot list. -/
def IsEnum (es : List (Slot C)) : Prop :=
  es.Nodup ∧ (∀ l, l ∈ es) ∧
    es.map (fun l => (posIdx l.1.1, posIdx l.1.2)) = slots k (rawConj C, τ)

namespace Inst

theorem sum_range_eq (k : ℕ) (f : ℕ → ℚ) : ((List.range k).map f).sum = ∑ j : Fin k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.sum_range_succ, Fin.sum_univ_castSucc, ih]; simp

theorem idxList_eq (n M : ℕ) :
    idxList n M = (List.finRange (n + 1 + M)).map finSumFinEquiv.symm := by
  apply List.ext_getElem
  · simp [idxList]
  · intro i h1 h2
    simp only [idxList, List.getElem_map, List.getElem_finRange]
    rw [List.getElem_append]
    split_ifs with h
    · simp only [List.getElem_map, List.getElem_finRange]
      rw [Equiv.eq_symm_apply]; ext; simp
    · simp only [List.getElem_map, List.getElem_finRange]
      rw [Equiv.eq_symm_apply]; simp at h ⊢; omega

theorem posIdx_symm {n M : ℕ} (p : Fin (n + 1 + M)) : posIdx (finSumFinEquiv.symm p) = p.val := by
  rcases h : finSumFinEquiv.symm p with a | c
  · have := congrArg finSumFinEquiv h; simp at this; subst this; simp [posIdx]
  · have := congrArg finSumFinEquiv h; simp at this; subst this; simp [posIdx]

theorem posIdx_eq {n M : ℕ} (i : Idx n M) : posIdx i = (finSumFinEquiv i).val := by
  rw [← posIdx_symm]; simp

theorem posIdx_lt {n M : ℕ} (i : Idx n M) : posIdx i < n + 1 + M := by
  rw [posIdx_eq]; exact Fin.isLt _

theorem posIdx_inj {n M : ℕ} {i j : Idx n M} (h : posIdx i = posIdx j) : i = j := by
  rw [posIdx_eq, posIdx_eq] at h; exact finSumFinEquiv.injective (Fin.ext h)

theorem map_posIdx (n M : ℕ) : (idxList n M).map posIdx = List.range (n + 1 + M) := by
  rw [idxList_eq, List.map_map]
  rw [show posIdx ∘ (finSumFinEquiv.symm : Fin (n+1+M) → Idx n M) = Fin.val from funext posIdx_symm]
  exact List.map_coe_finRange_eq_range

theorem idxList_nodup (n M : ℕ) : (idxList n M).Nodup := by
  rw [idxList_eq]; exact (List.nodup_finRange _).map finSumFinEquiv.symm.injective

theorem mem_idxList {n M : ℕ} (i : Idx n M) : i ∈ idxList n M := by
  rw [idxList_eq]; simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨_, finSumFinEquiv.symm_apply_apply i⟩



theorem nR_raw : nR (rawConj C, τ) = C.n := rfl
theorem MR_raw : MR (rawConj C, τ) = C.M := by simp [MR, rawConj]
theorem DR_raw : DR (rawConj C, τ) = C.n + 1 + C.M := by simp [DR, nR_raw, MR_raw]

theorem clR_raw (c : Fin C.M) : clR (rawConj C, τ) c.val =
    ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c) := by
  simp [clR, rawConj]

theorem wR_raw (c : Fin C.M) : wR (rawConj C, τ) c.val = C.w c := by
  simp [wR, clR_raw]

theorem linkR_raw (c : Fin C.M) (a : Fin (C.n + 1)) :
    linkR k (rawConj C, τ) c.val a.val = link C c a := by
  unfold linkR link
  rw [clR_raw, sum_range_eq]
  by_cases ha : a = 0
  · simp [ha]
  · have ha' : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
    simp only [ha', ha, if_false]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.ext_iff]

theorem linkedR_raw (c : Fin C.M) (a : Fin (C.n + 1)) :
    linkedR k (rawConj C, τ) c.val a.val = linked C c a := by
  unfold linkedR linked
  rw [clR_raw]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  refine or_congr (by rw [Fin.ext_iff, Fin.val_zero]) ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j, j.2, ?_⟩⟩
  · simp [hj, Fin.ext_iff] at h ⊢; omega
  · simp [Fin.ext_iff] at h ⊢; omega

theorem ipColR_raw (c : Fin C.M) (a : Fin (C.n + 1)) :
    ipColR k (rawConj C, τ) c.val a.val = ipCol C c a := by
  rw [ipColR, linkR_raw]; rfl

@[simp] theorem posIdx_inl {n M : ℕ} (a : Fin (n + 1)) : posIdx (Sum.inl a : Idx n M) = a.val := rfl
@[simp] theorem posIdx_inr {n M : ℕ} (c : Fin M) : posIdx (Sum.inr c : Idx n M) = n + 1 + c.val := rfl

theorem sub_pos_eq (n c : ℕ) : n + 1 + c - (n + 1) = c := by omega

theorem G0R_pos (i j : Idx C.n C.M) :
    G0R k (rawConj C, τ) (posIdx i) (posIdx j) = G0mat C i j := by
  rcases i with a | c <;> rcases j with b | c'
  · have ha := a.2; have hb := b.2
    have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : (b : ℕ) ≤ C.n := by omega
    simp [G0R, nR_raw, G0mat, Fin.ext_iff, h1, h2]
    split_ifs <;> simp_all
  · have ha := a.2
    have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [G0R, posIdx_inl, posIdx_inr, nR_raw, G0mat, h1, h2, if_true, if_false, sub_pos_eq,
      ipColR_raw]
  · have hb := b.2
    have h1 : (b : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    simp only [G0R, posIdx_inl, posIdx_inr, nR_raw, G0mat, h1, h2, if_true, if_false, sub_pos_eq,
      ipColR_raw]
  · have h1 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [G0R, posIdx_inr, nR_raw, G0mat, h1, h2, if_false, sub_pos_eq, sum_range_eq]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [ipColR_raw, ipColR_raw]
    · simp [Fin.ext_iff]


theorem slotR_pos (i j : Idx C.n C.M) :
    slotR k (rawConj C, τ) (posIdx i) (posIdx j) = slotB C (i, j) := by
  rcases i with a | c <;> rcases j with b | c'
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : (b : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inl, nR_raw, h1, h2, if_true, slotB, Fin.lt_def]
    exact decide_eq_decide.mpr Iff.rfl
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, sub_pos_eq,
      linkedR_raw, slotB]
  · have h1 : (b : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, slotB]
  · have h1 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inr, nR_raw, h1, h2, if_false, slotB, Fin.le_def]
    simp

theorem flatMap_filter_eq {α β : Type} (l1 : List α) (l2 : List β) (P : α → β → Bool) :
    l1.flatMap (fun i => (l2.filter (P i)).map (Prod.mk i)) =
      (l1 ×ˢ l2).filter (fun p => P p.1 p.2) := by
  show _ = (l1.flatMap fun a => l2.map (Prod.mk a)).filter _
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.filter_map]; rfl

/-- The slot list on the spec side. -/
def L : List (Idx C.n C.M × Idx C.n C.M) := (idxList C.n C.M ×ˢ idxList C.n C.M).filter (slotB C)

def pp {n M : ℕ} (p : Idx n M × Idx n M) : ℕ × ℕ := (posIdx p.1, posIdx p.2)

theorem product_map {α β : Type} (l1 l2 : List α) (f : α → β) :
    (l1.map f) ×ˢ (l2.map f) = (l1 ×ˢ l2).map (fun p => (f p.1, f p.2)) := by
  show (l1.map f).flatMap (fun a => (l2.map f).map (Prod.mk a)) =
    (l1.flatMap fun a => l2.map (Prod.mk a)).map _
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  simp [List.map_map, Function.comp_def]

theorem L_map : (L C).map pp = slots k (rawConj C, τ) := by
  unfold slots
  rw [DR_raw, ← map_posIdx, flatMap_filter_eq, product_map, List.filter_map, L]
  congr 1
  exact List.filter_congr fun p _ => (slotR_pos C τ p.1 p.2).symm

theorem L_nodup : (L C).Nodup := ((idxList_nodup _ _).product (idxList_nodup _ _)).filter _

theorem mem_L (p : Idx C.n C.M × Idx C.n C.M) : p ∈ L C ↔ slotB C p = true := by
  rcases p with ⟨i, j⟩
  simp [L, List.mem_product, mem_idxList]

def esL : List (Slot C) := (L C).pmap Subtype.mk (fun p hp => (mem_L C p).mp hp)

theorem esL_val : (esL C).map Subtype.val = L C := by
  rw [esL, List.map_pmap]; exact List.pmap_eq_self.mpr fun _ _ => rfl

theorem pp_inj {n M : ℕ} : Function.Injective (pp : Idx n M × Idx n M → ℕ × ℕ) := by
  intro p q h
  simp only [pp, Prod.mk.injEq] at h
  exact Prod.ext (posIdx_inj h.1) (posIdx_inj h.2)


theorem yAt_single (l : Slot C) (r : Idx C.n C.M × Idx C.n C.M) :
    yAt (Pi.single l (1 : ℚ)) r = if r = l.1 then 1 else 0 := by
  unfold yAt
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, if_neg]; intro e; exact h2 (congrArg Subtype.val e)
  · exact absurd (h2 ▸ l.2) h1
  · rfl

theorem delta_offdiag (l : Slot C) (hl : l.1.1 ≠ l.1.2) (i j : Idx C.n C.M) :
    delta C (Pi.single l (1 : ℚ)) i j =
      (if (i, j) = l.1 then 1 else 0) + (if (j, i) = l.1 then 1 else 0) := by
  obtain ⟨⟨p, q⟩, hs⟩ := l
  simp only at hl ⊢
  rcases p with a | c <;> rcases q with b | c' <;> simp [slotB] at hs <;>
    rcases i with a' | c'' <;> rcases j with b' | c''' <;>
    simp only [delta, yAt_single, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, and_false] <;> split_ifs <;> first | (simp_all; done) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega)


theorem cutVec_offdiag (l : Slot C) (hl : l.1.1 ≠ l.1.2) (w : Idx C.n C.M → ℚ) :
    cutVec C w l = 2 * w l.1.1 * w l.1.2 := by
  unfold cutVec
  simp only [dotProduct, Matrix.mulVec, delta_offdiag C l hl]
  obtain ⟨⟨p, q⟩, hs⟩ := l
  simp only [Prod.mk.injEq, ite_and, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_add, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]; ring

/-- The linked part of a clause column. -/
def gL (c : Fin C.M) : Idx C.n C.M → ℚ
  | Sum.inl a => if linked C c a then link C c a else 0
  | Sum.inr _ => 0

theorem delta_diag (c : Fin C.M) (hl : slotB C (Sum.inr c, Sum.inr c) = true) (i j : Idx C.n C.M) :
    delta C (Pi.single (⟨(Sum.inr c, Sum.inr c), hl⟩ : Slot C) (1 : ℚ)) i j =
      (if i = Sum.inr c ∧ j = Sum.inr c then 1 else 0) + (if j = Sum.inr c then gL C c i else 0) +
        (if i = Sum.inr c then gL C c j else 0) := by
  rcases i with a' | c1 <;> rcases j with b' | c2 <;>
    simp only [delta, yAt_single, gL, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, and_false] <;> split_ifs <;> simp_all

theorem cutVec_diag (c : Fin C.M) (hl : slotB C (Sum.inr c, Sum.inr c) = true) (w : Idx C.n C.M → ℚ) :
    cutVec C w ⟨(Sum.inr c, Sum.inr c), hl⟩ = w (Sum.inr c) * w (Sum.inr c) +
      2 * w (Sum.inr c) * ∑ a : Fin (C.n + 1),
        (if linked C c a then link C c a * w (Sum.inl a) else 0) := by
  unfold cutVec
  simp only [dotProduct, Matrix.mulVec, delta_diag C c hl]
  simp only [ite_and, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_add]
  have hg : ∀ u : Idx C.n C.M → ℚ, ∑ i, u i * gL C c i =
      ∑ a : Fin (C.n + 1), (if linked C c a then link C c a * u (Sum.inl a) else 0) := by
    intro u
    rw [Fintype.sum_sum_type]
    simp only [gL, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have e1 : ∑ x, w x * (gL C c x * w (Sum.inr c)) = (∑ x, w x * gL C c x) * w (Sum.inr c) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x, gL C c x * w x = ∑ x, w x * gL C c x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e1, e2, hg]
  ring

theorem getV_pos (v : Fin (C.n + 1 + C.M) → ℚ) (i : Idx C.n C.M) :
    getV (List.ofFn v) (posIdx i) = (v ∘ finSumFinEquiv) i := by
  unfold getV
  rw [List.getD_eq_getElem _ _ (by simpa using posIdx_lt i), List.getElem_ofFn]
  simp only [Function.comp_apply]
  congr 1
  exact Fin.ext (posIdx_eq i)

theorem getD_idxOf_map {α β γ : Type} [BEq β] [LawfulBEq β] (es : List α) (f : α → β)
    (hf : Function.Injective f) (y : α → γ) (d : γ) (a : α) (ha : a ∈ es) :
    (es.map y).getD ((es.map f).idxOf (f a)) d = y a := by
  induction es with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hb : b = a
    · subst hb; simp
    · have hne : (f b == f a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hb (hf h)
      rw [hne]
      simp only [cond_false, List.getD_cons_succ]
      exact ih (by simpa [Ne.symm hb] using ha)

theorem getD_idxOf_not {β γ : Type} [BEq β] [LawfulBEq β] (sl : List β) (ys : List γ)
    (hl : ys.length = sl.length) (d : γ) (b : β) (hb : b ∉ sl) :
    ys.getD (sl.idxOf b) d = d := by
  rw [List.idxOf_eq_length hb]
  exact List.getD_eq_default _ _ hl.le


end Inst

open Inst in
theorem exists_enum : ∃ es, IsEnum C τ es := by
  refine ⟨esL C, ?_, ?_, ?_⟩
  · exact List.Nodup.of_map Subtype.val (by rw [esL_val]; exact L_nodup C)
  · intro l
    have : l.1 ∈ L C := (mem_L C l.1).mpr l.2
    rw [← esL_val] at this
    obtain ⟨l', h, e⟩ := List.mem_map.mp this
    exact (Subtype.ext e : l' = l) ▸ h
  · rw [← L_map C τ, ← esL_val, List.map_map]; rfl

open Inst in
theorem DR_rawConj : DR (rawConj C, τ) = gramDim C := DR_raw C τ

open Inst in
theorem MR_rawConj : MR (rawConj C, τ) = C.M := MR_raw C τ

open Inst in
theorem rawGram_eq (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) : rawGram G = rawMat (finGram C G) := by
  simp [rawGram, rawMat, idxList_eq, List.ofFn_eq_map, finGram, List.map_map, Function.comp_def]

namespace Inst

theorem yAtR_pos (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    yAtR (slots k (rawConj C, τ)) (es.map y) (posIdx i) (posIdx j) = yAt y (i, j) := by
  rw [← h.2.2]
  unfold yAtR yAt
  have hinj : Function.Injective (fun l : Slot C => (posIdx l.1.1, posIdx l.1.2)) :=
    fun l l' e => Subtype.ext (pp_inj e)
  split_ifs with hs
  · exact getD_idxOf_map es _ hinj y 0 ⟨(i, j), hs⟩ (h.2.1 _)
  · refine getD_idxOf_not _ _ (by simp) _ _ ?_
    intro hm
    obtain ⟨l, _, e⟩ := List.mem_map.mp hm
    have : l.1 = (i, j) := pp_inj e
    exact hs (this ▸ l.2)

theorem deltaR_pos (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    deltaR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) (posIdx i) (posIdx j) =
      delta C y i j := by
  have hy := yAtR_pos C τ es h y
  rcases i with a | c <;> rcases j with b | c'
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : (b : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inl a) (Sum.inl b)
    have e2 := hy (Sum.inl b) (Sum.inl a)
    simp only [posIdx_inl] at e1 e2
    simp only [deltaR, posIdx_inl, nR_raw, h1, h2, if_true, delta, e1, e2, Fin.lt_def]
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inl a) (Sum.inr c')
    have e2 := hy (Sum.inr c') (Sum.inr c')
    simp only [posIdx_inl, posIdx_inr] at e1 e2
    simp only [deltaR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, delta, e1, e2,
      sub_pos_eq, linkedR_raw, linkR_raw, Rat.cast_id]
  · have h1 : (b : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inl b) (Sum.inr c)
    have e2 := hy (Sum.inr c) (Sum.inr c)
    simp only [posIdx_inl, posIdx_inr] at e1 e2
    simp only [deltaR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, delta, e1, e2,
      sub_pos_eq, linkedR_raw, linkR_raw, Rat.cast_id]
  · have h1 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inr c) (Sum.inr c')
    have e2 := hy (Sum.inr c') (Sum.inr c)
    simp only [posIdx_inr] at e1 e2
    simp only [deltaR, posIdx_inr, nR_raw, h1, h2, if_false, delta, e1, e2, Fin.le_def,
      Nat.add_le_add_iff_left]

theorem gramR_pos (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    gramR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) (posIdx i) (posIdx j) =
      gramOf C y i j := by
  rw [gramR, G0R_pos, deltaR_pos C τ es h]; rfl

end Inst

open Inst in
theorem gramM_eq (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) :
    gramM k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) = rawGram (gramOf C y) := by
  unfold gramM mk rawGram
  rw [DR_raw, ← map_posIdx C.n C.M, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  exact gramR_pos C τ es h y i j

open Inst in
theorem cutVecR_eq (es : List (Slot C)) (h : IsEnum C τ es) (v : Fin (C.n + 1 + C.M) → ℚ) :
    cutVecR k (rawConj C, τ) (slots k (rawConj C, τ)) (List.ofFn v) =
      es.map (cutVec C (v ∘ finSumFinEquiv)) := by
  rw [cutVecR, ← h.2.2, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨⟨p, q⟩, hl⟩ := l
  simp only [Function.comp_apply]
  by_cases hpq : p = q
  · subst hpq
    rcases p with a | c
    · simp [slotB] at hl
    · rw [if_pos rfl, cutVec_diag, getV_pos]
      simp only [posIdx_inr, nR_raw, sub_pos_eq, sum_range_eq]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [linkedR_raw, linkR_raw]
      have := getV_pos C v (Sum.inl a)
      simp only [posIdx_inl] at this
      rw [this]
  · rw [if_neg (fun e => hpq (posIdx_inj e)), cutVec_offdiag C _ hpq, getV_pos, getV_pos]

open Inst in
theorem objVecR_eq (es : List (Slot C)) (h : IsEnum C τ es) :
    objVecR (rawConj C, τ) (slots k (rawConj C, τ)) = es.map (objVec C) := by
  rw [objVecR, ← h.2.2, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨⟨p, q⟩, hl⟩ := l
  rcases p with a | c <;> rcases q with b | c'
  · have hab : (a : ℕ) < b := by simpa [slotB] using hl
    simp [objVec, show (a : ℕ) ≠ b by omega]
  · have := a.2
    simp [objVec, show (a : ℕ) ≠ C.n + 1 + c' by omega]
  · simp [slotB] at hl
  · simp only [Function.comp_apply, posIdx_inr, Nat.add_left_cancel_iff, objVec, Fin.ext_iff]
    split_ifs with hc
    · rw [nR_raw, sub_pos_eq, wR_raw]
    · rfl

open Inst in
theorem objQR_eq (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) :
    objQR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) = objQ C y := by
  rw [objQR, MR_raw, sum_range_eq, objQ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [wR_raw]
  congr 1
  exact gramR_pos C τ es h y (Sum.inr c) (Sum.inr c)

end SPT

end

-- ===== Solutions/Sol_sdppt_Bnd.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT.Bnd

open Matrix

/-! ## Generic linear algebra (copied from the correctness proof) -/

section Gen
variable {σ : Type} [Fintype σ]

def castV (v : σ → ℚ) : σ → ℝ := fun i => (v i : ℝ)
def castM (Q : Matrix σ σ ℚ) : Matrix σ σ ℝ := Q.map (fun q => (q : ℝ))

lemma castM_mulVec (Q : Matrix σ σ ℚ) (a : σ → ℚ) : castM Q *ᵥ castV a = castV (Q *ᵥ a) := by
  ext i; simp [castM, castV, mulVec, dotProduct]

lemma castV_dot (a b : σ → ℚ) : castV a ⬝ᵥ castV b = ((a ⬝ᵥ b : ℚ) : ℝ) := by
  simp [castV, dotProduct]

theorem dot_mulVec_comm {K : Type} [CommRing K] {Q : Matrix σ σ K} (hQ : Qᵀ = Q) (x a : σ → K) :
    a ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]

theorem quad_add_smul {K : Type} [CommRing K] {Q : Matrix σ σ K} (hQ : Qᵀ = Q) (x a : σ → K) (s : K) :
    (x + s • a) ⬝ᵥ Q *ᵥ (x + s • a) =
      x ⬝ᵥ Q *ᵥ x + 2 * s * (x ⬝ᵥ Q *ᵥ a) + s ^ 2 * (a ⬝ᵥ Q *ᵥ a) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_comm hQ x a]; ring

lemma cs_psd {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : Matrix σ σ K} (hQ : Qᵀ = Q) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ Q *ᵥ x) (x a : σ → K) :
    (x ⬝ᵥ Q *ᵥ a) ^ 2 ≤ (x ⬝ᵥ Q *ᵥ x) * (a ⬝ᵥ Q *ᵥ a) := by
  have h := discrim_le_zero (a := a ⬝ᵥ Q *ᵥ a) (b := 2 * (x ⬝ᵥ Q *ᵥ a)) (c := x ⬝ᵥ Q *ᵥ x) (by
    intro s
    have := hpsd (x + s • a)
    rw [quad_add_smul hQ] at this
    linarith)
  unfold discrim at h
  nlinarith

theorem quad_rank_one_update (Q : Matrix σ σ ℝ) (u x : σ → ℝ) (κ ρ n : ℝ) :
    x ⬝ᵥ (Matrix.of fun i j => κ * (Q i j - ρ * (u i * u j) / n)) *ᵥ x =
      κ * (x ⬝ᵥ Q *ᵥ x - ρ * (x ⬝ᵥ u) ^ 2 / n) := by
  have e : (x ⬝ᵥ u) ^ 2 = ∑ i, ∑ j, x i * (u i * u j) * x j := by
    rw [sq, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma l1_sq_le (x : σ → ℝ) : (∑ i, |x i|) ^ 2 ≤ Fintype.card σ * (x ⬝ᵥ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have e : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [e]; exact h

lemma quad_err (x : σ → ℝ) (R : Matrix σ σ ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, |R i j| ≤ e) :
    |x ⬝ᵥ R *ᵥ x| ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := by
  have e1 : x ⬝ᵥ R *ᵥ x = ∑ i, ∑ j, x i * R i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have e2 : (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, |x i| * |x j| := by rw [sq, Finset.sum_mul_sum]
  have h1 : |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := by
    rw [e1, e2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have := h i j
    have h0 : 0 ≤ |x i| * |x j| := by positivity
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  calc |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := h1
    _ ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (l1_sq_le x) he

theorem dyRound_le (p : ℕ) (x : ℚ) : dyRound p x ≤ x := by
  unfold dyRound
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_dyRound (p : ℕ) (x : ℚ) : x - 1 / 2 ^ p < dyRound p x := by
  unfold dyRound
  rw [lt_div_iff₀ (by positivity)]
  have := Int.lt_floor_add_one (x * 2 ^ p)
  have e : (x - 1 / 2 ^ p) * 2 ^ p = x * 2 ^ p - 1 := by field_simp
  rw [e]; linarith

theorem abs_dyRound_sub (p : ℕ) (x : ℚ) : |((dyRound p x : ℚ) : ℝ) - (x : ℝ)| ≤ 1 / 2 ^ p := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  rw [abs_le]
  constructor
  · have : ((x - 1 / 2 ^ p : ℚ) : ℝ) ≤ (dyRound p x : ℝ) := by exact_mod_cast h2.le
    push_cast at this; linarith
  · have : ((dyRound p x : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) ≤ 1 / 2 ^ p := by positivity
    linarith

lemma cutUpdate_eq (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) (hn : 0 < a ⬝ᵥ Q *ᵥ a) :
    cutUpdate p c Q a =
      (fun i => dyRound p (c i + (Q *ᵥ a) i /
          (((Fintype.card σ : ℚ) + 1) * sqrtLow p (a ⬝ᵥ Q *ᵥ a))),
        Matrix.of fun i j => dyRound p ((1 + 2 * slack (Fintype.card σ)) * qStar Q a i j)) := by
  simp only [cutUpdate]
  rw [if_neg (not_le.mpr hn)]

lemma cutUpdate_triv (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) (hn : a ⬝ᵥ Q *ᵥ a ≤ 0) :
    cutUpdate p c Q a = (c, Q) := by
  simp only [cutUpdate]
  rw [if_pos hn]

lemma castM_qStar (Q : Matrix σ σ ℚ) (a : σ → ℚ) :
    castM (qStar Q a) = Matrix.of fun i j => (Fintype.card σ : ℝ) ^ 2 / ((Fintype.card σ : ℝ) ^ 2 - 1) *
      (castM Q i j - 2 / ((Fintype.card σ : ℝ) + 1) * ((castM Q *ᵥ castV a) i * (castM Q *ᵥ castV a) j) /
        (castV a ⬝ᵥ castM Q *ᵥ castV a)) := by
  ext i j
  simp only [castM_mulVec, castV_dot]
  simp [castM, qStar, castV]

lemma qStar_symm {Q : Matrix σ σ ℚ} (hQ : Qᵀ = Q) (a : σ → ℚ) (i j : σ) :
    qStar Q a j i = qStar Q a i j := by
  have : Q j i = Q i j := by
    have := congrFun (congrFun hQ i) j; simpa [Matrix.transpose_apply] using this
  simp only [qStar, Matrix.of_apply, this, mul_comm ((Q *ᵥ a) j)]

end Gen

section Gen2
variable {σ : Type} [Fintype σ]

/-- The lower-eigenvalue part of one rounded central cut (any cut vector). -/
theorem cut_lower (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hd : 2 ≤ Fintype.card σ) (hQs : Qᵀ = Q) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hQℓ : ∀ x : σ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM Q *ᵥ x)
    (hA : (Fintype.card σ : ℝ) * (1 / 2 ^ p) ≤ (slack (Fintype.card σ) : ℝ) * (ℓ / 4)) :
    (cutUpdate p c Q a).2ᵀ = (cutUpdate p c Q a).2 ∧
    (∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (cutUpdate p c Q a).2 *ᵥ x) := by
  by_cases hn0 : a ⬝ᵥ Q *ᵥ a ≤ 0
  · rw [cutUpdate_triv p c Q a hn0]
    refine ⟨hQs, fun x => ?_⟩
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have := hQℓ x
    nlinarith
  have hn : 0 < a ⬝ᵥ Q *ᵥ a := lt_of_not_ge hn0
  set N := Fintype.card σ with hN
  set d : ℝ := (N : ℝ) with hd_def
  have hd2 : (2 : ℝ) ≤ d := by rw [hd_def]; exact_mod_cast hd
  set β : ℝ := (slack N : ℝ) with hβ
  have hβv : β = 1 / (12 * d ^ 2) := by rw [hβ]; simp [slack, hd_def]
  have hβ0 : 0 < β := by rw [hβv]; positivity
  set Qr := castM Q with hQr
  set ar := castV a with har
  have hQrs : Qrᵀ = Qr := by
    rw [hQr]; ext i j; simp [castM, Matrix.transpose_apply]
    have := congrFun (congrFun hQs i) j; simpa [Matrix.transpose_apply] using this
  have hQpsd : ∀ x, 0 ≤ x ⬝ᵥ Qr *ᵥ x := fun x =>
    le_trans (mul_nonneg hℓ.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hQℓ x)
  set nr := ar ⬝ᵥ Qr *ᵥ ar with hnr
  have hnq : nr = ((a ⬝ᵥ Q *ᵥ a : ℚ) : ℝ) := by rw [hnr, hQr, har, castM_mulVec, castV_dot]
  have hnr0 : 0 < nr := by rw [hnq]; exact_mod_cast hn
  rw [cutUpdate_eq p c Q a hn]
  simp only
  set ur := Qr *ᵥ ar with hur
  set Qs := castM (qStar Q a) with hQs_def
  have hQs_eq : Qs = Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) *
      (Qr i j - 2 / (d + 1) * (ur i * ur j) / nr) := castM_qStar Q a
  have hqs : ∀ x, x ⬝ᵥ Qs *ᵥ x = d ^ 2 / (d ^ 2 - 1) * (x ⬝ᵥ Qr *ᵥ x - 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr) := by
    intro x; rw [hQs_eq]
    have := quad_rank_one_update Qr ur x (d ^ 2 / (d ^ 2 - 1)) (2 / (d + 1)) nr
    simpa [mul_div_assoc] using this
  have hcs : ∀ x, (x ⬝ᵥ ur) ^ 2 ≤ (x ⬝ᵥ Qr *ᵥ x) * nr := fun x => cs_psd hQrs hQpsd x ar
  have hD1 : 0 < d ^ 2 - 1 := by nlinarith
  have hqs_lo : ∀ x, (d / (d + 1)) ^ 2 * (x ⬝ᵥ Qr *ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    rw [hqs]
    have h1 : (x ⬝ᵥ ur) ^ 2 / nr ≤ x ⬝ᵥ Qr *ᵥ x := by rw [div_le_iff₀ hnr0]; exact hcs x
    have e : (d / (d + 1)) ^ 2 = d ^ 2 / (d ^ 2 - 1) * (1 - 2 / (d + 1)) := by
      field_simp; ring
    rw [e]
    have h2 : 0 ≤ d ^ 2 / (d ^ 2 - 1) := by positivity
    have h3 : 0 ≤ 2 / (d + 1) := by positivity
    have : 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr ≤ 2 / (d + 1) * (x ⬝ᵥ Qr *ᵥ x) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  have hquarter : (1 : ℝ) / 4 ≤ (d / (d + 1)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  have hqs_ℓ : ∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    have h1 := hqs_lo x
    have h2 := hQℓ x
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h3 : 0 ≤ x ⬝ᵥ Qr *ᵥ x := hQpsd x
    nlinarith
  set Q2 : Matrix σ σ ℚ := Matrix.of fun i j => dyRound p ((1 + 2 * slack N) * qStar Q a i j) with hQ2
  set R : Matrix σ σ ℝ := castM Q2 - (1 + 2 * β) • Qs with hR
  have hRb : ∀ i j, |R i j| ≤ 1 / 2 ^ p := by
    intro i j
    have := abs_dyRound_sub p ((1 + 2 * slack N) * qStar Q a i j)
    simpa [hR, castM, hQ2, hQs_def, hβ] using this
  have hRq : ∀ x, |x ⬝ᵥ R *ᵥ x| ≤ β * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x
    have h1 : |x ⬝ᵥ R *ᵥ x| ≤ 1 / 2 ^ p * (d * (x ⬝ᵥ x)) := quad_err x R (by positivity) hRb
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h2 : 1 / 2 ^ p * (d * (x ⬝ᵥ x)) ≤ β * (ℓ / 4) * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_right hA hxx
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (hqs_ℓ x) hβ0.le
    nlinarith
  have hQ2q : ∀ x, x ⬝ᵥ castM Q2 *ᵥ x = (1 + 2 * β) * (x ⬝ᵥ Qs *ᵥ x) + x ⬝ᵥ R *ᵥ x := by
    intro x
    have : castM Q2 = (1 + 2 * β) • Qs + R := by rw [hR]; abel
    rw [this, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQ2lo : ∀ x, (1 + β) * (x ⬝ᵥ Qs *ᵥ x) ≤ x ⬝ᵥ castM Q2 *ᵥ x := by
    intro x; rw [hQ2q]; have := (abs_le.mp (hRq x)).1; linarith
  have hQs_nonneg : ∀ x, 0 ≤ x ⬝ᵥ Qs *ᵥ x := fun x =>
    le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hqs_ℓ x)
  have hQ2s : Q2ᵀ = Q2 := by
    ext i j
    simp only [hQ2, Matrix.transpose_apply, Matrix.of_apply, qStar_symm hQs]
  refine ⟨hQ2s, ?_⟩
  intro x
  have := hQ2lo x; have := hqs_ℓ x; have := hQs_nonneg x
  nlinarith

end Gen2

section Gen3
variable {σ : Type} [Fintype σ]

theorem sqrtLow_spec (p : ℕ) {x : ℚ} (hx : 0 < x) :
    0 < sqrtLow p x ∧ sqrtLow p x ^ 2 ≤ x ∧ x ≤ (sqrtLow p x * (1 + 1 / 2 ^ p)) ^ 2 := by
  unfold sqrtLow
  set N := x.num.toNat * x.den * 4 ^ p with hN
  set r := Nat.sqrt N
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hnumN : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
  have hnum1 : 1 ≤ x.num.toNat := by omega
  have hden : 1 ≤ x.den := x.den_pos
  have hN4 : 4 ^ p ≤ N := by
    rw [hN]
    calc 4 ^ p = 1 * 1 * 4 ^ p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnum1 hden)
  have hr : 2 ^ p ≤ r := by
    rw [Nat.le_sqrt]
    calc 2 ^ p * 2 ^ p = 4 ^ p := by rw [← mul_pow]; norm_num
      _ ≤ N := hN4
  have hr2 : r * r ≤ N := Nat.sqrt_le N
  have hr3 : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
  have hxq : x = (x.num.toNat : ℚ) / x.den := by
    rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast hnumN]
    exact (Rat.num_div_den x).symm
  have hrQ : (2 : ℚ) ^ p ≤ r := by exact_mod_cast hr
  have hr2Q : (r : ℚ) * r ≤ (x.num.toNat : ℚ) * x.den * 4 ^ p := by exact_mod_cast hr2
  have hr3Q : (x.num.toNat : ℚ) * x.den * 4 ^ p < ((r : ℚ) + 1) * ((r : ℚ) + 1) := by
    exact_mod_cast hr3
  have hd0 : (0 : ℚ) < x.den := by exact_mod_cast hden
  have h2p : (0 : ℚ) < 2 ^ p := by positivity
  have h4p : (4 : ℚ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  rw [h4p] at hr2Q hr3Q
  set Dd : ℚ := (x.den : ℚ) with hDd
  set A : ℚ := (x.num.toNat : ℚ) with hA
  clear_value Dd A
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hxq, div_pow, div_le_div_iff₀ (by positivity) hd0]
    have e : A * (2 ^ p * Dd) ^ 2 =
        ((A : ℚ) * Dd * (2 ^ p * 2 ^ p)) * Dd := by ring
    rw [e, sq]
    exact mul_le_mul_of_nonneg_right hr2Q hd0.le
  · rw [hxq, div_le_iff₀ hd0]
    have e : ((r : ℚ) / (2 ^ p * Dd) * (1 + 1 / 2 ^ p)) ^ 2 * Dd =
        ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 / (2 ^ p * 2 ^ p * Dd) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : (r : ℚ) + 1 ≤ r * (1 + 1 / 2 ^ p) := by
      have : (1 : ℚ) ≤ r * (1 / 2 ^ p) := by rw [mul_one_div, le_div_iff₀ h2p]; linarith
      linarith
    have h2 : ((r : ℚ) + 1) * ((r : ℚ) + 1) ≤ ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h1 (by positivity) (by positivity)
    have h3 : A * Dd * (2 ^ p * 2 ^ p) * Dd ≤
        ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd := mul_le_mul_of_nonneg_right hr3Q.le hd0.le
    calc A * (2 ^ p * 2 ^ p * Dd)
        = A * Dd * (2 ^ p * 2 ^ p) * Dd / Dd := by field_simp
      _ ≤ ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd / Dd := by
          exact div_le_div_of_nonneg_right h3 hd0.le
      _ = ((r : ℚ) + 1) * ((r : ℚ) + 1) := by field_simp
      _ ≤ _ := h2

lemma abs_dyRound_le (p : ℕ) (x : ℚ) : |dyRound p x| ≤ |x| + 1 := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  have h3 : (1 : ℚ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [abs_le]; constructor <;> [skip; skip] <;>
    cases abs_cases x <;> linarith

lemma quad_single [DecidableEq σ] (Q : Matrix σ σ ℚ) (i j : σ) :
    Pi.single i 1 ⬝ᵥ Q *ᵥ Pi.single j 1 = Q i j := by
  simp [mulVec_single, single_dotProduct]

lemma single_dot_mulVec [DecidableEq σ] (Q : Matrix σ σ ℚ) (i : σ) (a : σ → ℚ) :
    Pi.single i 1 ⬝ᵥ Q *ᵥ a = (Q *ᵥ a) i := by
  simp [single_dotProduct]

/-- Magnitude growth in one rounded central cut. -/
theorem cut_mag [DecidableEq σ] (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hd : 2 ≤ Fintype.card σ) (hQs : Qᵀ = Q) (hpsd : ∀ x : σ → ℚ, 0 ≤ x ⬝ᵥ Q *ᵥ x)
    {B : ℚ} (hB : 1 ≤ B) (hc : ∀ i, |c i| ≤ B) (hQd : ∀ i, Q i i ≤ B) :
    (∀ i, |(cutUpdate p c Q a).1 i| ≤ 4 * B) ∧ (∀ i, (cutUpdate p c Q a).2 i i ≤ 4 * B) := by
  by_cases hn0 : a ⬝ᵥ Q *ᵥ a ≤ 0
  · rw [cutUpdate_triv p c Q a hn0]
    exact ⟨fun i => by linarith [hc i], fun i => by linarith [hQd i]⟩
  have hn : 0 < a ⬝ᵥ Q *ᵥ a := lt_of_not_ge hn0
  rw [cutUpdate_eq p c Q a hn]
  set n := a ⬝ᵥ Q *ᵥ a with hn_def
  set d : ℚ := (Fintype.card σ : ℚ) with hd_def
  have hd2 : (2 : ℚ) ≤ d := by rw [hd_def]; exact_mod_cast hd
  have hQii : ∀ i, 0 ≤ Q i i := fun i => by
    have := hpsd (Pi.single i 1); rwa [quad_single] at this
  have hcs : ∀ i, (Q *ᵥ a) i ^ 2 ≤ Q i i * n := fun i => by
    have := cs_psd hQs hpsd (Pi.single i 1) a
    rwa [single_dot_mulVec, quad_single] at this
  obtain ⟨hs0, -, hs2⟩ := sqrtLow_spec p hn
  set s := sqrtLow p n with hs
  have h2p : (1 : ℚ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hn4 : n ≤ 4 * s ^ 2 := by
    have h0 : 0 ≤ 1 / (2 : ℚ) ^ p := by positivity
    have : (s * (1 + 1 / 2 ^ p)) ^ 2 ≤ (s * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hs0.le) 2
    nlinarith
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only
    set w := (Q *ᵥ a) i / ((d + 1) * s) with hw
    have hw2 : w ^ 2 ≤ Q i i := by
      rw [hw, div_pow, div_le_iff₀ (by positivity)]
      have h1 := hcs i
      have h3 : (9 : ℚ) ≤ (d + 1) ^ 2 := by nlinarith
      have h4 := hQii i
      have : Q i i * n ≤ Q i i * (4 * s ^ 2) := mul_le_mul_of_nonneg_left hn4 h4
      have : Q i i * (4 * s ^ 2) ≤ Q i i * ((d + 1) ^ 2 * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) h4
      nlinarith
    have hw3 : |w| ≤ 1 + Q i i := by
      have h1 : w ^ 2 ≤ (1 + Q i i) ^ 2 := by nlinarith [hQii i]
      have h2 := abs_le_of_sq_le_sq' h1 (by linarith [hQii i])
      exact abs_le.mpr h2
    have := abs_dyRound_le p (c i + w)
    have := abs_add_le (c i) w
    linarith [hc i, hQd i]
  · simp only [Matrix.of_apply]
    refine (dyRound_le p _).trans ?_
    have hβ : slack (Fintype.card σ) = 1 / (12 * d ^ 2) := by simp [slack, hd_def]
    rw [hβ]
    have hq : qStar Q a i i ≤ d ^ 2 / (d ^ 2 - 1) * Q i i := by
      simp only [qStar, Matrix.of_apply]
      rw [← hd_def, ← hn_def]
      have hD1 : 0 < d ^ 2 - 1 := by nlinarith
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ 2 / (d + 1) * ((Q *ᵥ a) i * (Q *ᵥ a) i) / n := by
        apply div_nonneg _ hn.le
        apply mul_nonneg (by positivity) (mul_self_nonneg _)
      linarith
    have hk : (1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1)) ≤ 2 := by
      have hD1 : 0 < d ^ 2 - 1 := by nlinarith
      rw [show (1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1)) =
        (6 * d ^ 2 + 1) / (6 * (d ^ 2 - 1)) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h0 : 0 ≤ 1 + 2 * (1 / (12 * d ^ 2)) := by positivity
    calc (1 + 2 * (1 / (12 * d ^ 2))) * qStar Q a i i
        ≤ (1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1) * Q i i) :=
          mul_le_mul_of_nonneg_left hq h0
      _ = ((1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1))) * Q i i := by ring
      _ ≤ 2 * Q i i := mul_le_mul_of_nonneg_right hk (hQii i)
      _ ≤ 4 * B := by linarith [hQd i, hQii i]

/-- Integers as a subring. -/
abbrev ZR : Subring ℚ := ⊥

lemma dyRound_int (p : ℕ) (x : ℚ) : dyRound p x * 2 ^ p ∈ ZR := by
  rw [Subring.mem_bot]
  exact ⟨⌊x * 2 ^ p⌋, by unfold dyRound; field_simp⟩

theorem cut_int (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hc : ∀ i, c i * 2 ^ p ∈ ZR) (hQ : ∀ i j, Q i j * 2 ^ p ∈ ZR) :
    (∀ i, (cutUpdate p c Q a).1 i * 2 ^ p ∈ ZR) ∧
    (∀ i j, (cutUpdate p c Q a).2 i j * 2 ^ p ∈ ZR) := by
  by_cases hn0 : a ⬝ᵥ Q *ᵥ a ≤ 0
  · rw [cutUpdate_triv p c Q a hn0]; exact ⟨hc, hQ⟩
  rw [cutUpdate_eq p c Q a (lt_of_not_ge hn0)]
  exact ⟨fun i => dyRound_int p _, fun i j => dyRound_int p _⟩

end Gen3

theorem prec_ok (N T t : ℕ) (hNpos : 1 ≤ N) (ht : t < T) {R2 : ℝ} (hR : 1 ≤ R2) :
    (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ≤ (1 / (12 * (N : ℝ) ^ 2)) * (R2 / 4 ^ t / 4) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h4T : (4 : ℝ) ^ (t + 1) ≤ 4 ^ T := pow_le_pow_right₀ (by norm_num) ht
  have hℓ : 1 / (4 : ℝ) ^ T ≤ R2 / 4 ^ t / 4 := by
    rw [div_div, ← pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) (t + 1)]
  have h22 : (2 : ℝ) ^ (2 * T + 16 + 5 * N) = 4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  have hpow : ∀ m : ℕ, (N : ℝ) ^ m ≤ (2 ^ N) ^ m := fun m => pow_le_pow_left₀ (by positivity) hN2 m
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hT : (0 : ℝ) < 4 ^ T := by positivity
  calc (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) = N / (4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5)) := by
        rw [h22]; ring
    _ ≤ (1 / (12 * (N : ℝ) ^ 2)) * (1 / 4 ^ T) := by
        rw [div_le_iff₀ (by positivity)]
        have h3 := hpow 3
        have : (12 : ℝ) * N ^ 3 ≤ 2 ^ 16 * (2 ^ N) ^ 5 := by
          have : ((2 : ℝ) ^ N) ^ 3 ≤ (2 ^ N) ^ 5 := pow_le_pow_right₀ h2N (by norm_num)
          nlinarith
        field_simp
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (by positivity)

section Inst
variable {k : ℕ} (C : ConjInstance k)

theorem dim_ge_two (hk : 2 ≤ k) (hC : C.Normalized) : 2 ≤ dim C := by
  have hM : 0 < C.M := by
    rcases Nat.eq_zero_or_pos C.M with h | h
    · exfalso; have := hC.2; rw [Finset.sum_eq_zero (fun c _ => (Fin.elim0 (h ▸ c)))] at this
      norm_num at this
    · exact h
  have hn : k ≤ C.n := by
    have := Fintype.card_le_of_injective _ (C.clause ⟨0, hM⟩).vars_inj
    simpa using this
  have h1 : (1 : ℕ) < C.n + 1 := by omega
  have h2 : (2 : ℕ) < C.n + 1 := by omega
  let a : Slot C := ⟨(Sum.inl 0, Sum.inl ⟨1, h1⟩), by simp [slotB, Fin.lt_def]⟩
  let b : Slot C := ⟨(Sum.inl 0, Sum.inl ⟨2, h2⟩), by simp [slotB, Fin.lt_def]⟩
  have hab : a ≠ b := by
    intro h; have := congrArg (fun l : Slot C => l.1.2) h; simp [a, b] at this
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩

lemma step_cases (p : ℕ) (st : State (Slot C)) : ∃ a,
    (step C p st).c = (cutUpdate p st.c st.Q a).1 ∧ (step C p st).Q = (cutUpdate p st.c st.Q a).2 ∧
    ((step C p st).best = st.best ∨ (step C p st).best = st.c) := by
  cases h : gramWitness C (gramOf C st.c) with
  | none =>
    refine ⟨objVec C, by simp [SDPSolver.step, h], by simp [SDPSolver.step, h], ?_⟩
    simp only [SDPSolver.step, h]; split_ifs <;> simp
  | some v => exact ⟨cutVec C v, by simp [SDPSolver.step, h], by simp [SDPSolver.step, h], Or.inl (by simp [SDPSolver.step, h])⟩

lemma initRadSq_ge (hN2 : 2 ≤ dim C) : (1 : ℚ) ≤ initRadSq C := by
  unfold initRadSq gramDim
  have h1 : (1 : ℚ) ≤ ((C.n + 1 + C.M : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ C.n + 1 + C.M)
  have h2 : (2 : ℚ) ≤ (dim C : ℚ) := by exact_mod_cast hN2
  have : (1 : ℚ) ≤ ((C.n + 1 + C.M : ℕ) : ℚ) ^ 2 := one_le_pow₀ h1
  nlinarith

/-- The invariant of the iteration (no correctness hypothesis needed). -/
theorem inv_all (hN2 : 2 ≤ dim C) (T p : ℕ) (hp : p = 2 * T + 16 + 5 * dim C) :
    ∀ t, t ≤ T →
    ((step C p)^[t] (initState C)).Qᵀ = ((step C p)^[t] (initState C)).Q ∧
    (∀ x : Slot C → ℝ, (initRadSq C : ℝ) / 4 ^ t * (x ⬝ᵥ x) ≤
      x ⬝ᵥ castM ((step C p)^[t] (initState C)).Q *ᵥ x) ∧
    (∀ i, |((step C p)^[t] (initState C)).c i| ≤ 4 ^ t * initRadSq C) ∧
    (∀ i, ((step C p)^[t] (initState C)).Q i i ≤ 4 ^ t * initRadSq C) ∧
    (∀ i, |((step C p)^[t] (initState C)).best i| ≤ 4 ^ t * initRadSq C) ∧
    (∀ i, ((step C p)^[t] (initState C)).c i * 2 ^ p ∈ ZR) ∧
    (∀ i j, ((step C p)^[t] (initState C)).Q i j * 2 ^ p ∈ ZR) ∧
    (∀ i, ((step C p)^[t] (initState C)).best i * 2 ^ p ∈ ZR) := by
  have hR1 := initRadSq_ge C hN2
  have hR0 : (0 : ℚ) ≤ initRadSq C := by linarith
  have hRint : initRadSq C * 2 ^ p ∈ ZR := by
    rw [Subring.mem_bot]
    exact ⟨4 * (gramDim C : ℤ) ^ 2 * dim C * 2 ^ p, by simp [initRadSq]⟩
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id, initState, pow_zero, one_mul, div_one]
    refine ⟨by simp, ?_, fun i => by simpa using hR0, fun i => by simp, fun i => by simpa using hR0,
      fun i => by simp, fun i j => ?_, fun i => by simp⟩
    · intro x
      have : castM (initRadSq C • (1 : Matrix (Slot C) (Slot C) ℚ)) =
          (initRadSq C : ℝ) • (1 : Matrix (Slot C) (Slot C) ℝ) := by
        ext i j; simp [castM, Matrix.one_apply]; split_ifs <;> simp
      rw [this]; simp [smul_mulVec, one_mulVec, dotProduct_smul]
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa using hRint
      · simp
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (step C p)^[t] (initState C) with hst
    obtain ⟨a, hca, hQa, hba⟩ := step_cases C p st
    rw [hca, hQa]
    have hN : Fintype.card (Slot C) = dim C := rfl
    have hA := prec_ok (dim C) T t (by omega) (by omega) (R2 := (initRadSq C : ℝ))
      (by exact_mod_cast hR1)
    rw [← hp] at hA
    have hA' : (Fintype.card (Slot C) : ℝ) * (1 / 2 ^ p) ≤
        (slack (Fintype.card (Slot C)) : ℝ) * ((initRadSq C : ℝ) / 4 ^ t / 4) := by
      rw [hN]; simpa [slack] using hA
    have hRpos : (0 : ℝ) < initRadSq C := by exact_mod_cast (lt_of_lt_of_le one_pos hR1)
    obtain ⟨g1, g2⟩ := cut_lower p st.c st.Q a (by rw [hN]; exact hN2) h1
      (ℓ := (initRadSq C : ℝ) / 4 ^ t) (by positivity) h2 hA'
    have hpsd : ∀ x : Slot C → ℚ, 0 ≤ x ⬝ᵥ st.Q *ᵥ x := by
      intro x
      have := h2 (castV x)
      rw [castM_mulVec, castV_dot, castV_dot] at this
      have h0 : (0 : ℝ) ≤ (initRadSq C : ℝ) / 4 ^ t * ((x ⬝ᵥ x : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
        have : (0 : ℝ) ≤ ((x ⬝ᵥ x : ℚ) : ℝ) := by exact_mod_cast this
        positivity
      exact_mod_cast h0.trans this
    have hB1 : (1 : ℚ) ≤ 4 ^ t * initRadSq C := by
      have : (1 : ℚ) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨m1, m2⟩ := cut_mag p st.c st.Q a (by rw [hN]; exact hN2) h1 hpsd hB1 h3 h4
    obtain ⟨i1, i2⟩ := cut_int p st.c st.Q a h6 h7
    have e4 : (4 : ℚ) ^ (t + 1) * initRadSq C = 4 * (4 ^ t * initRadSq C) := by ring
    have hmono : 4 ^ t * initRadSq C ≤ (4 : ℚ) ^ (t + 1) * initRadSq C := by rw [e4]; linarith
    refine ⟨g1, fun x => ?_, fun i => by rw [e4]; exact m1 i, fun i => by rw [e4]; exact m2 i,
      ?_, i1, i2, ?_⟩
    · have := g2 x
      rw [pow_succ, ← div_div]; exact this
    · rcases hba with hb | hb <;> rw [hb] <;> intro i
      · exact (h5 i).trans hmono
      · exact (h3 i).trans hmono
    · rcases hba with hb | hb <;> rw [hb]
      · exact h8
      · exact h6

end Inst

section Gram
variable {k : ℕ} (C : ConjInstance k)

lemma sgnQ_int (b : Bool) : sgnQ b ∈ ZR := by
  rw [Subring.mem_bot]; cases b
  · exact ⟨-1, by simp [sgnQ]⟩
  · exact ⟨1, by simp [sgnQ]⟩

lemma link_int (c : Fin C.M) (a : Fin (C.n + 1)) : link C c a ∈ ZR := by
  unfold link
  split_ifs
  · exact Subring.one_mem _
  · refine Subring.sum_mem _ fun j _ => ?_
    split_ifs
    · exact sgnQ_int _
    · exact Subring.zero_mem _

lemma ipCol_eq (c : Fin C.M) (a : Fin (C.n + 1)) :
    ipCol C c a = (1 / (2 * ((k : ℚ) + 1))) * link C c a := rfl

lemma G0_int (I J : Idx C.n C.M) : G0mat C I J * (4 * ((k : ℚ) + 1) ^ 2) ∈ ZR := by
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hcol : ∀ c a, ipCol C c a * (2 * ((k : ℚ) + 1)) ∈ ZR := fun c a => by
    rw [ipCol_eq]
    have : 1 / (2 * ((k : ℚ) + 1)) * link C c a * (2 * ((k : ℚ) + 1)) = link C c a := by
      field_simp
    rw [this]; exact link_int C c a
  have h2 : (2 * ((k : ℚ) + 1)) ∈ ZR := by
    rw [Subring.mem_bot]; exact ⟨2 * ((k : ℤ) + 1), by push_cast; ring⟩
  rcases I with a | c <;> rcases J with b | c'
  · simp only [G0mat]; split_ifs
    · rw [Subring.mem_bot]; exact ⟨4 * ((k : ℤ) + 1) ^ 2, by push_cast; ring⟩
    · simp
  · simp only [G0mat]
    rw [show ipCol C c' a * (4 * ((k : ℚ) + 1) ^ 2) =
      ipCol C c' a * (2 * ((k : ℚ) + 1)) * (2 * ((k : ℚ) + 1)) by ring]
    exact Subring.mul_mem _ (hcol c' a) h2
  · simp only [G0mat]
    rw [show ipCol C c b * (4 * ((k : ℚ) + 1) ^ 2) =
      ipCol C c b * (2 * ((k : ℚ) + 1)) * (2 * ((k : ℚ) + 1)) by ring]
    exact Subring.mul_mem _ (hcol c b) h2
  · simp only [G0mat]
    rw [add_mul, Finset.sum_mul]
    refine Subring.add_mem _ (Subring.sum_mem _ fun a _ => ?_) ?_
    · rw [show ipCol C c a * ipCol C c' a * (4 * ((k : ℚ) + 1) ^ 2) =
        (ipCol C c a * (2 * ((k : ℚ) + 1))) * (ipCol C c' a * (2 * ((k : ℚ) + 1))) by ring]
      exact Subring.mul_mem _ (hcol c a) (hcol c' a)
    · split_ifs
      · rw [Subring.mem_bot]; exact ⟨(k : ℤ) + 1, by push_cast; field_simp⟩
      · simp

lemma yAt_int {p : ℕ} (y : Slot C → ℚ) (hy : ∀ l, y l * 2 ^ p ∈ ZR)
    (q : Idx C.n C.M × Idx C.n C.M) : yAt y q * 2 ^ p ∈ ZR := by
  unfold yAt; split_ifs
  · exact hy _
  · simp

lemma delta_int {p : ℕ} (y : Slot C → ℚ) (hy : ∀ l, y l * 2 ^ p ∈ ZR) (I J : Idx C.n C.M) :
    delta C y I J * 2 ^ p ∈ ZR := by
  have hy' := yAt_int C y hy
  have hl : ∀ c a q, link C c a * yAt y q * 2 ^ p ∈ ZR := fun c a q => by
    rw [mul_assoc]; exact Subring.mul_mem _ (link_int C c a) (hy' q)
  rcases I with a | c <;> rcases J with b | c'
  · simp only [delta]; split_ifs
    · exact hy' _
    · exact hy' _
    · simp
  · simp only [delta]; split_ifs
    · exact hl _ _ _
    · exact hy' _
  · simp only [delta]; split_ifs
    · exact hl _ _ _
    · exact hy' _
  · simp only [delta]; split_ifs
    · exact hy' _
    · exact hy' _

lemma gram_int {p : ℕ} (y : Slot C → ℚ) (hy : ∀ l, y l * 2 ^ p ∈ ZR) (I J : Idx C.n C.M) :
    gramOf C y I J * ((4 * ((k : ℚ) + 1) ^ 2) * 2 ^ p) ∈ ZR := by
  simp only [gramOf, Rat.cast_id]
  rw [add_mul]
  refine Subring.add_mem _ ?_ ?_
  · rw [← mul_assoc]
    refine Subring.mul_mem _ (G0_int C I J) ?_
    rw [Subring.mem_bot]; exact ⟨2 ^ p, by push_cast; ring⟩
  · rw [show delta C y I J * (4 * ((k : ℚ) + 1) ^ 2 * 2 ^ p) =
      delta C y I J * 2 ^ p * (4 * ((k : ℚ) + 1) ^ 2) by ring]
    refine Subring.mul_mem _ (delta_int C y hy I J) ?_
    rw [Subring.mem_bot]; exact ⟨4 * ((k : ℤ) + 1) ^ 2, by push_cast; ring⟩

lemma abs_link_le (hk : 1 ≤ k) (c : Fin C.M) (a : Fin (C.n + 1)) : |link C c a| ≤ k := by
  unfold link
  split_ifs
  · simp; exact_mod_cast hk
  · calc |∑ j : Fin k, (if ((C.clause c).vars j).succ = a then sgnQ ((C.clause c).sign j) else 0)|
        ≤ ∑ j : Fin k, |(if ((C.clause c).vars j).succ = a then sgnQ ((C.clause c).sign j) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (1 : ℚ) := Finset.sum_le_sum fun j _ => by
          split_ifs <;> simp [sgnQ] <;> split_ifs <;> simp
      _ = k := by simp

lemma abs_yAt_le (y : Slot C → ℚ) {s : ℚ} (hs : 0 ≤ s) (hy : ∀ l, |y l| ≤ s) (q) :
    |yAt y q| ≤ s := by
  unfold yAt; split_ifs
  · exact hy _
  · simpa using hs

lemma abs_delta_le (hk : 1 ≤ k) (y : Slot C → ℚ) {s : ℚ} (hs : 0 ≤ s) (hy : ∀ l, |y l| ≤ s)
    (i j : Idx C.n C.M) : |delta C y i j| ≤ k * s := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hy' := abs_yAt_le C y hs hy
  have h1 : s ≤ k * s := by nlinarith
  have hl : ∀ c a q, |link C c a * yAt y q| ≤ k * s := fun c a q => by
    rw [abs_mul]; exact mul_le_mul (abs_link_le C hk _ _) (hy' _) (abs_nonneg _) (by positivity)
  rcases i with a | c <;> rcases j with b | c'
  · simp only [delta]; split_ifs
    · exact (hy' _).trans h1
    · exact (hy' _).trans h1
    · simp only [abs_zero]; positivity
  · simp only [delta]; split_ifs
    · exact hl _ _ _
    · exact (hy' _).trans h1
  · simp only [delta]; split_ifs
    · exact hl _ _ _
    · exact (hy' _).trans h1
  · simp only [delta]; split_ifs
    · exact (hy' _).trans h1
    · exact (hy' _).trans h1

lemma two_point {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {p q : ι} (hpq : p ≠ q) (a b : ℝ) :
    0 ≤ a * a * A p p + a * b * (A p q + A q p) + b * b * A q q := by
  have h := hA.dotProduct_mulVec_nonneg (Pi.single p a + Pi.single q b)
  simp [Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add, add_dotProduct,
    single_dotProduct, Pi.single_apply, hpq, hpq.symm] at h
  linarith

lemma feasible_entry_le (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hG : C.Feasible G)
    (p q : Idx C.n C.M) : |G p q| ≤ 1 := by
  obtain ⟨⟨hsym, hdiag, hez, _⟩, hpsd⟩ := hG
  have hd : ∀ p, G p p ≤ 1 := by
    intro p
    rcases p with a | c
    · rw [hdiag]
    · have hq0 : 0 ≤ G (Sum.inr c) (Sum.inr c) := hpsd.diag_nonneg
      have h := two_point hpsd (p := eIdx) (q := zIdx c) (by simp [eIdx, zIdx])
        (-G (Sum.inr c) (Sum.inr c)) 1
      have h1 : G eIdx eIdx = 1 := hdiag 0
      have h2 : G eIdx (zIdx c) = G (Sum.inr c) (Sum.inr c) := hez c
      have h3 : G (zIdx c) eIdx = G (Sum.inr c) (Sum.inr c) := by rw [hsym.apply]; exact h2
      rw [h1, h2, h3] at h
      simp only [zIdx] at h
      nlinarith
  by_cases hpq : p = q
  · subst hpq
    rw [abs_le]
    exact ⟨by linarith [hpsd.diag_nonneg (i := p)], hd p⟩
  · have hs : G q p = G p q := hsym.apply p q
    have h1 := two_point hpsd hpq 1 1
    have h2 := two_point hpsd hpq 1 (-1)
    rw [hs] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [hd p, hd q]

lemma abs_G0_le (hk : 5 ≤ k) (I J : Idx C.n C.M) : |G0mat C I J| ≤ 1 := by
  have h := feasible_entry_le C _ ((lemma_7_1_G0_props k hk).2 C).1 I J
  simp only [ratToReal, Matrix.map_apply] at h
  exact_mod_cast h

lemma abs_gram_le (hk : 5 ≤ k) (y : Slot C → ℚ) {s : ℚ} (hs : 0 ≤ s) (hy : ∀ l, |y l| ≤ s)
    (I J : Idx C.n C.M) : |gramOf C y I J| ≤ 1 + k * s := by
  simp only [gramOf, Rat.cast_id]
  exact (abs_add_le _ _).trans (add_le_add (abs_G0_le C hk I J) (abs_delta_le C (by omega) y hs hy I J))

end Gram

/-! ## Arithmetic -/

lemma sq_le_two_pow (D : ℕ) : D ^ 2 ≤ 2 ^ (2 * D) := by
  have h : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
  calc D ^ 2 ≤ (2 ^ D) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * D) := by rw [← pow_mul, mul_comm]

lemma big_bound (D N k T : ℕ) :
    k * 4 ^ T * (4 * D ^ 2 * N) ≤ 2 ^ (k + 2 * T + 2 + 2 * D + N) := by
  have hD := sq_le_two_pow D
  have hN : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  rw [show 2 ^ (k + 2 * T + 2 + 2 * D + N) = 2 ^ k * 4 ^ T * (4 * 2 ^ (2 * D) * 2 ^ N) by
    rw [pow_add, pow_add, pow_add, pow_add, pow_mul]; norm_num; ring]
  gcongr

lemma final_arith (D N k T p : ℕ) (hp : p = 2 * T + 16 + 5 * N) :
    (D + 2) ^ (4 * D + 8) *
      (4 * (k + 1) ^ 2 * 2 ^ p * (4 * (k + 1) ^ 2 * 2 ^ p * (1 + k * 4 ^ T * (4 * D ^ 2 * N))) + 1)
        ^ (8 * D + 16) ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) := by
  set L := 4 * (k + 1) ^ 2 * 2 ^ p with hL
  set X := 1 + k * 4 ^ T * (4 * D ^ 2 * N) with hX
  have hk1 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
    have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left h 2
      _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hLb : L ≤ 2 ^ (2 * k + p + 2) := by
    rw [hL, show 2 ^ (2 * k + p + 2) = 4 * 2 ^ (2 * k) * 2 ^ p by
      rw [pow_add, pow_add]; norm_num; ring]
    gcongr
  have hXb : X ≤ 2 ^ (k + 2 * T + 3 + 2 * D + N) := by
    have h := big_bound D N k T
    have h1 : 1 ≤ 2 ^ (k + 2 * T + 2 + 2 * D + N) := Nat.one_le_two_pow
    rw [show k + 2 * T + 3 + 2 * D + N = (k + 2 * T + 2 + 2 * D + N) + 1 by ring, pow_succ]
    omega
  have hL1 : 1 ≤ L := by rw [hL]; have := Nat.one_le_two_pow (n := p); exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX1 : 1 ≤ X := by omega
  set E := 5 * k + 3 * p + 2 * D + 8 with hE
  have hLH : L * (L * X) + 1 ≤ 2 ^ E := by
    have h1 : L * (L * X) + 1 ≤ 2 * (L * (L * X)) := by
      have : 1 ≤ L * (L * X) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have h2 : 2 * (L * (L * X)) ≤ 2 * (2 ^ (2 * k + p + 2) * (2 ^ (2 * k + p + 2) *
        2 ^ (k + 2 * T + 3 + 2 * D + N))) := by gcongr
    have h3 : 2 * (2 ^ (2 * k + p + 2) * (2 ^ (2 * k + p + 2) *
        2 ^ (k + 2 * T + 3 + 2 * D + N))) = 2 ^ (1 + (2 * k + p + 2) + (2 * k + p + 2) +
          (k + 2 * T + 3 + 2 * D + N)) := by
      rw [pow_add, pow_add, pow_add]; ring
    have h4 : 2 ^ (1 + (2 * k + p + 2) + (2 * k + p + 2) + (k + 2 * T + 3 + 2 * D + N)) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hD2 : D + 2 ≤ 2 ^ (D + 2) := Nat.lt_two_pow_self.le
  calc (D + 2) ^ (4 * D + 8) * (L * (L * X) + 1) ^ (8 * D + 16)
      ≤ (2 ^ (D + 2)) ^ (4 * D + 8) * (2 ^ E) ^ (8 * D + 16) := by gcongr
    _ = 2 ^ ((D + 2) * (4 * D + 8) + E * (8 * D + 16)) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hE]; nlinarith

lemma small_arith (D N k T p : ℕ) (hp : p = 2 * T + 16 + 5 * N) :
    4 ^ T * (4 * D ^ 2 * N) ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) ∧
    2 ^ p ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) := by
  constructor
  · have h := big_bound D N 1 T
    rw [one_mul] at h
    refine h.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  · exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)


lemma small_of {b p : ℕ} {q B : ℚ} (hB : |q| ≤ B) (hBb : B ≤ 2 ^ b) (hq : q * 2 ^ p ∈ ZR)
    (hpb : 2 ^ p ≤ 2 ^ b) : small b q := by
  refine ⟨hB.trans hBb, ?_⟩
  rw [Subring.mem_bot] at hq
  obtain ⟨z, hz⟩ := hq
  have hq' : q = Rat.divInt z (2 ^ p) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [hz]; field_simp
  have hd := Rat.den_dvd z (2 ^ p)
  rw [← hq'] at hd
  have hle : (q.den : ℤ) ≤ 2 ^ p := Int.le_of_dvd (by positivity) hd
  have hle' : (q.den : ℚ) ≤ 2 ^ p := by exact_mod_cast hle
  have hpb' : (2 : ℚ) ^ p ≤ 2 ^ b := by exact_mod_cast hpb
  linarith

lemma psd_of_lower {σ : Type} [Fintype σ] (Q : Matrix σ σ ℚ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ x : σ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM Q *ᵥ x) (x : σ → ℚ) : 0 ≤ x ⬝ᵥ Q *ᵥ x := by
  have := h (castV x)
  rw [castM_mulVec, castV_dot, castV_dot] at this
  have h0 : (0 : ℝ) ≤ ℓ * ((x ⬝ᵥ x : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have : (0 : ℝ) ≤ ((x ⬝ᵥ x : ℚ) : ℝ) := by exact_mod_cast this
    positivity
  exact_mod_cast h0.trans this

lemma abs_offdiag {σ : Type} [Fintype σ] [DecidableEq σ] (Q : Matrix σ σ ℚ) (hQs : Qᵀ = Q)
    (hpsd : ∀ x : σ → ℚ, 0 ≤ x ⬝ᵥ Q *ᵥ x) {B : ℚ} (hd : ∀ i, Q i i ≤ B) (i j : σ) :
    |Q i j| ≤ B := by
  have h := cs_psd hQs hpsd (Pi.single i 1) (Pi.single j 1)
  rw [quad_single, quad_single, quad_single] at h
  have hi : 0 ≤ Q i i := by have := hpsd (Pi.single i 1); rwa [quad_single] at this
  have hj : 0 ≤ Q j j := by have := hpsd (Pi.single j 1); rwa [quad_single] at this
  have hB : 0 ≤ B := hi.trans (hd i)
  have h2 : Q i j ^ 2 ≤ B ^ 2 := by
    calc Q i j ^ 2 ≤ Q i i * Q j j := h
      _ ≤ B * B := mul_le_mul (hd i) (hd j) hj hB
      _ = B ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' h2 hB)

end SPT.Bnd

namespace SPT

open SPT.Bnd in
/-- Height bounds along the ellipsoid iteration on valid inputs. -/
theorem iter_bounds {k : ℕ} (hk : 5 ≤ k) (C : ConjInstance k) (hC : C.Normalized) (τ : ℚ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (t : ℕ) (ht : t ≤ iters C τ) :
    (∀ l, small (bndS C τ) (((step C (prec C τ))^[t] (initState C)).c l)) ∧
    (∀ l, small (bndS C τ) (((step C (prec C τ))^[t] (initState C)).best l)) ∧
    (∀ l l', small (bndS C τ) (((step C (prec C τ))^[t] (initState C)).Q l l')) ∧
    ∃ L H : ℕ, 1 ≤ L ∧
      (∀ i j, ∃ z : ℤ,
        finGram C (gramOf C ((step C (prec C τ))^[t] (initState C)).c) i j * L = z ∧ |z| ≤ H) ∧
      (gramDim C + 2) ^ (4 * gramDim C + 8) * (L * H + 1) ^ (8 * gramDim C + 16) ≤
        2 ^ bndS C τ := by
  have hN2 := dim_ge_two C (by omega) hC
  have hb : bndS C τ = 64 * (gramDim C + 2) * (prec C τ + k + gramDim C + 10) := rfl
  have hp : prec C τ = 2 * iters C τ + 16 + 5 * dim C := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv_all C hN2 (iters C τ) (prec C τ) hp t ht
  have hR : initRadSq C = ((4 * gramDim C ^ 2 * dim C : ℕ) : ℚ) := by
    simp [initRadSq]
  set st := (step C (prec C τ))^[t] (initState C) with hst
  set p := prec C τ with hp_def
  set T := iters C τ with hT
  set D := gramDim C with hD
  set N := dim C with hN
  set b := bndS C τ with hb_def
  clear_value st p T D N b
  obtain ⟨sa1, sa2⟩ := small_arith D N k T p hp
  rw [← hb] at sa1 sa2
  set BT : ℕ := 4 ^ T * (4 * D ^ 2 * N) with hBT
  have hBq : 4 ^ t * initRadSq C ≤ (BT : ℚ) := by
    rw [hR, hBT]; push_cast
    have : (4 : ℚ) ^ t ≤ 4 ^ T := pow_le_pow_right₀ (by norm_num) ht
    have : (0 : ℚ) ≤ 4 * (D : ℚ) ^ 2 * N := by positivity
    nlinarith
  have hBb : (BT : ℚ) ≤ 2 ^ b := by exact_mod_cast sa1
  have hpb : 2 ^ p ≤ 2 ^ b := sa2
  have hR0 : (0 : ℝ) ≤ (initRadSq C : ℝ) / 4 ^ t := by
    rw [hR]; positivity
  have hpsd := psd_of_lower st.Q hR0 h2
  have hc : ∀ l, |st.c l| ≤ BT := fun l => (h3 l).trans hBq
  refine ⟨fun l => small_of (hc l) hBb (h6 l) hpb,
    fun l => small_of ((h5 l).trans hBq) hBb (h8 l) hpb,
    fun l l' => small_of ((abs_offdiag st.Q h1 hpsd h4 l l').trans hBq) hBb (h7 l l') hpb, ?_⟩
  refine ⟨4 * (k + 1) ^ 2 * 2 ^ p, 4 * (k + 1) ^ 2 * 2 ^ p * (1 + k * BT), ?_, ?_, ?_⟩
  · have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro i j
    have hi := gram_int C st.c h6 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    rw [Subring.mem_bot] at hi
    obtain ⟨z, hz⟩ := hi
    have hg : finGram C (gramOf C st.c) i j = gramOf C st.c (finSumFinEquiv.symm i)
        (finSumFinEquiv.symm j) := rfl
    refine ⟨z, ?_, ?_⟩
    · rw [hg, hz]; push_cast; ring
    · have hgb := abs_gram_le C hk st.c (by positivity) hc (finSumFinEquiv.symm i)
        (finSumFinEquiv.symm j)
      have hzq : |(z : ℚ)| ≤ ((4 * (k + 1) ^ 2 * 2 ^ p * (1 + k * BT) : ℕ) : ℚ) := by
        rw [hz, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 4 * ((k : ℚ) + 1) ^ 2 * 2 ^ p)]
        push_cast
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hgb (by positivity)
      exact_mod_cast hzq
  · rw [hb]
    have hfa := final_arith D N k T p hp
    rw [show k * 4 ^ T * (4 * D ^ 2 * N) = k * BT by rw [hBT]; ring] at hfa
    exact hfa

end SPT

end

-- ===== Solutions/Sol_sdppt_PT.lean =====
section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)

namespace SPT.PT

theorem encRat_length (q : ℚ) : (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have h : ∀ n, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h, h2]
  ring

theorem small_len {b : ℕ} {q : ℚ} (h : small b q) : (encRat q).length ≤ 5 * b + 6 := by
  obtain ⟨h1, h2⟩ := h
  have hden : q.den ≤ 2 ^ b := by exact_mod_cast h2
  have hnum : q.num.natAbs ≤ 2 ^ b * 2 ^ b := by
    have e : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
      simp
    have : (q.num.natAbs : ℚ) ≤ 2 ^ b * 2 ^ b := by
      rw [e]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast this
  have s1 : q.den.size ≤ b + 1 := by
    rw [Nat.size_le]; calc q.den ≤ 2 ^ b := hden
      _ < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have s2 : q.num.natAbs.size ≤ 2 * b + 1 := by
    rw [Nat.size_le]; calc q.num.natAbs ≤ 2 ^ b * 2 ^ b := hnum
      _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (2 * b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [encRat_length]; omega

theorem small_zero (b : ℕ) : small b 0 := by
  refine ⟨by simp, ?_⟩
  simp; exact one_le_pow₀ (by norm_num)

theorem small_one (b : ℕ) : small b 1 := by
  refine ⟨by simp; exact one_le_pow₀ (by norm_num), ?_⟩
  simp; exact one_le_pow₀ (by norm_num)

theorem small_clip (b : ℕ) (q : ℚ) : small b (clip b q) := by
  unfold clip
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  · exact small_zero b

/-- list bounded in length and entries. -/
def SL (b N : ℕ) (l : List ℚ) : Prop := l.length ≤ N ∧ ∀ q ∈ l, small b q
def SM (b N : ℕ) (B : RawMat) : Prop := B.length ≤ N ∧ ∀ r ∈ B, SL b N r

theorem getV_small {b N : ℕ} {l : List ℚ} (h : SL b N l) (i : ℕ) : small b (getV l i) := by
  unfold getV
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact small_zero b
  | some q => exact h.2 q (List.mem_of_getElem? hi)

theorem row_SL {b N : ℕ} {B : RawMat} (h : SM b N B) (i : ℕ) : SL b N (B.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : B[i]? with
  | none => exact ⟨by simp, by simp⟩
  | some r => exact h.2 r (List.mem_of_getElem? hi)

theorem getE_small {b N : ℕ} {B : RawMat} (h : SM b N B) (i j : ℕ) : small b (getE B i j) :=
  getV_small (row_SL h i) j

theorem mkV_SL {b N n : ℕ} {g : ℕ → ℚ} (hn : n ≤ N) (hg : ∀ i, small b (g i)) :
    SL b N (mkV n g) := by
  refine ⟨by simp [mkV]; exact hn, fun q hq => ?_⟩
  simp only [mkV, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq; exact hg i

theorem mk_SM {b N n : ℕ} {g : ℕ → ℕ → ℚ} (hn : n ≤ N) (hg : ∀ i j, small b (g i j)) :
    SM b N (mk n g) := by
  refine ⟨by simp [mk]; exact hn, fun r hr => ?_⟩
  simp only [mk, List.mem_map] at hr
  obtain ⟨i, -, rfl⟩ := hr
  exact mkV_SL hn (hg i)

def Inv (b N i : ℕ) (st : PState) : Prop :=
  st.1 ≤ N ∧ SM b N st.2.1 ∧ st.2.2.1.length ≤ i ∧
    (∀ e ∈ st.2.2.1, small b e.1 ∧ SL b N e.2) ∧ SL b N st.2.2.2.2

theorem fwd_inv {b N i : ℕ} {st : PState} (h : Inv b N i st) : Inv b N (i + 1) (fwd b st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold fwd
  split_ifs
  · exact ⟨h1, h2, by omega, h4, h5⟩
  · refine ⟨h1, h2, by first | omega | (dsimp only; omega), h4, mkV_SL h1 fun i => ?_⟩
    split_ifs
    · exact small_one b
    · exact small_zero b
  · refine ⟨h1, h2, by first | omega | (dsimp only; omega), h4, mkV_SL h1 fun i => ?_⟩
    split_ifs
    · exact small_clip _ _
    · exact small_one b
    · exact small_zero b
  · refine ⟨by simp; omega, mk_SM (by omega) fun i j => getE_small h2 _ _, by simp; omega,
      ?_, ⟨by simp, by simp⟩⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨small_zero b, by simp [SL]⟩
    · exact h4 e he
  · refine ⟨by simp; omega, mk_SM (by omega) fun i j => small_clip _ _, by simp; omega,
      ?_, ⟨by simp, by simp⟩⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨getE_small h2 _ _, mkV_SL (by omega) fun j => getE_small h2 _ _⟩
    · exact h4 e he


abbrev encM : RawMat ↪ List Bool := encList (encList encRat)

theorem clip_pt : ComputableInPolyTime (fun p : ℕ × ℚ => clip p.1 p.2) (encPair encUnary encRat) encRat := by
  unfold clip
  fun_prop

@[fun_prop] theorem clip_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => clip (f a) (g a)) input encRat :=
  clip_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem getE_pt : ComputableInPolyTime (fun p : RawMat × ℕ × ℕ => getE p.1 p.2.1 p.2.2)
    (encPair encM (encPair encUnary encUnary)) encRat := by
  unfold getE
  fun_prop

@[fun_prop] theorem getE_pt' {α : Type} {input : α ↪ List Bool} {M : α → RawMat} {f g : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => getE (M a) (f a) (g a)) input encRat :=
  getE_pt.comp (g := fun a => (M a, f a, g a)) (hM.prod (hf.prod hg))

theorem getV_pt : ComputableInPolyTime (fun p : List ℚ × ℕ => getV p.1 p.2)
    (encPair (encList encRat) encUnary) encRat := by
  unfold getV
  fun_prop

@[fun_prop] theorem getV_pt' {α : Type} {input : α ↪ List Bool} {M : α → List ℚ} {f : α → ℕ}
    (hM : ComputableInPolyTime M input (encList encRat))
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => getV (M a) (f a)) input encRat :=
  getV_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)

theorem pivIdx_pt : ComputableInPolyTime (fun p : RawMat × ℕ => pivIdx p.1 p.2)
    (encPair encM encUnary) encUnary := by
  unfold pivIdx
  fun_prop

@[fun_prop] theorem pivIdx_pt' {α : Type} {input : α ↪ List Bool} {M : α → RawMat} {f : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => pivIdx (M a) (f a)) input encUnary :=
  pivIdx_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)

abbrev encPS : PState ↪ List Bool :=
  encPair encUnary (encPair encM (encPair (encList (encPair encRat (encList encRat)))
    (encPair encBool (encList encRat))))

theorem fwd_pt : ComputableInPolyTime (fun p : ℕ × PState => fwd p.1 p.2)
    (encPair encUnary encPS) encPS := by
  unfold fwd mk mkV
  fun_prop


theorem inv_init (b : ℕ) (A : RawMat) : Inv b A.length 0 (psdInit b A) :=
  ⟨le_rfl, mk_SM le_rfl fun _ _ => small_clip _ _, by simp [psdInit], by simp [psdInit],
    ⟨by simp [psdInit], by simp [psdInit]⟩⟩

def sizeP (b N : ℕ) : ℕ :=
  2 * N + 1 + (2 * (N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
    (2 * (N * (2 * (2 * (5 * b + 6) + 1 + N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
      (2 * 1 + 1 + N * (2 * (5 * b + 6) + 1))))

theorem SL_len {b N : ℕ} {l : List ℚ} (h : SL b N l) :
    (encList encRat l).length ≤ N * (2 * (5 * b + 6) + 1) :=
  (length_encList_le _ _ (fun q hq => small_len (h.2 q hq))).trans (Nat.mul_le_mul_right _ h.1)

theorem inv_size {b N i : ℕ} {st : PState} (h : Inv b N i st) (hi : i ≤ N) :
    (encPS st).length ≤ sizeP b N := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hB : (encM st.2.1).length ≤ N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1) :=
    (length_encList_le _ _ (fun r hr => SL_len (h2.2 r hr))).trans (Nat.mul_le_mul_right _ h2.1)
  have hL : (encList (encPair encRat (encList encRat)) st.2.2.1).length ≤
      N * (2 * (2 * (5 * b + 6) + 1 + N * (2 * (5 * b + 6) + 1)) + 1) := by
    refine (length_encList_le _ _ (fun e he => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rw [length_encPair]
    have := small_len (h4 e he).1
    have := SL_len (h4 e he).2
    omega
  have hv := SL_len h5
  simp only [encPS, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
    List.length_singleton, sizeP]
  omega

theorem sizeP_pb : PolyBounded (fun z : ℕ × RawMat => (encPair encUnary encM z).length)
    (fun z => sizeP z.1 z.2.length) := by
  have h : ComputableInPolyTime (fun z : ℕ × RawMat => sizeP z.1 z.2.length)
      (encPair encUnary encM) encUnary := by
    unfold sizeP; fun_prop
  exact h.polyBounded

theorem iterP_pt : ComputableInPolyTime (fun z : ℕ × RawMat => (fwd z.1)^[z.2.length] (psdInit z.1 z.2))
    (encPair encUnary encM) encPS := by
  have hinit : ComputableInPolyTime (fun z : ℕ × RawMat => psdInit z.1 z.2)
      (encPair encUnary encM) encPS := by
    unfold psdInit mk; fun_prop
  exact (iterateWith_spec (par := fun z : ℕ × RawMat => z.1) (fst _ _) (by fun_prop) hinit fwd_pt
    (fun z i st => Inv z.1 z.2.length i st) (fun z => inv_init z.1 z.2)
    (fun z i st _ h => fwd_inv h) sizeP_pb (fun z i st hi h => inv_size h hi)).1

theorem liftStep_pt : ComputableInPolyTime (fun p : (ℕ × List ℚ) × (ℚ × List ℚ) => liftStep p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encRat)) (encPair encRat (encList encRat))) (encList encRat) := by
  unfold liftStep; fun_prop

def psdPost (b : ℕ) (st : PState) : Option (List ℚ) :=
  if st.2.2.2.1 = true then some (st.2.2.1.foldl (liftStep b) st.2.2.2.2) else none

theorem liftStep_growth (b : ℕ) (v : List ℚ) (e : ℚ × List ℚ) :
    (encList encRat (liftStep b v e)).length ≤ (encList encRat v).length + (2 * (5 * b + 6) + 1) := by
  unfold liftStep
  split_ifs
  · simp only [encList_cons, List.length_append, length_frame]
    have := small_len (small_zero b); omega
  · simp only [encList_cons, List.length_append, length_frame]
    have := small_len (small_clip b (-((List.range e.2.length).map fun j => getV e.2 j * getV v j).sum / e.1))
    omega

theorem psdPost_pt : ComputableInPolyTime (fun y : ℕ × PState => psdPost y.1 y.2)
    (encPair encUnary encPS) (encOption (encList encRat)) := by
  have hf : ComputableInPolyTime (fun y : ℕ × PState => y.2.2.2.1.foldl (liftStep y.1) y.2.2.2.2.2)
      (encPair encUnary encPS) (encList encRat) := by
    refine foldlWith_of_bounded_growth (par := fun y : ℕ × PState => y.1)
      (list := fun y => y.2.2.2.1) (init := fun y => y.2.2.2.2.2) (step := liftStep)
      (by fun_prop) (by fun_prop) (by fun_prop) liftStep_pt
      (growth := fun y => 2 * (5 * y.1 + 6) + 1) ?_ (fun y st v _ => liftStep_growth _ _ _)
    have h : ComputableInPolyTime (fun y : ℕ × PState => 2 * (5 * y.1 + 6) + 1)
        (encPair encUnary encPS) encUnary := by fun_prop
    exact h.polyBounded
  unfold psdPost
  exact ite' (by fun_prop) ((optionSome _).comp hf) (const none)

end SPT.PT

namespace SPT

theorem psdRaw_pt : ComputableInPolyTime (fun z : ℕ × RawMat => psdRaw z.1 z.2)
    (encPair encUnary encRawMat) (encOption (encList Encoding.encRat)) := by
  have h := PT.psdPost_pt.comp (g := fun z : ℕ × RawMat => (z.1, (fwd z.1)^[z.2.length] (psdInit z.1 z.2)))
    ((fst _ _).prod PT.iterP_pt)
  exact h

end SPT

namespace SPT.PT

abbrev encX : RIn ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair (encPair (encList encNat) encBits) encRat))) encRat

theorem nR_pt : ComputableInPolyTime nR encX encUnary := by unfold nR; fun_prop
theorem MR_pt : ComputableInPolyTime MR encX encUnary := by unfold MR; fun_prop
theorem DR_pt : ComputableInPolyTime DR encX encUnary := by unfold DR nR MR; fun_prop

@[fun_prop] theorem nR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => nR (f a)) input encUnary :=
  nR_pt.comp hf
@[fun_prop] theorem MR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => MR (f a)) input encUnary :=
  MR_pt.comp hf
@[fun_prop] theorem DR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => DR (f a)) input encUnary :=
  DR_pt.comp hf

theorem clR_pt : ComputableInPolyTime (fun p : RIn × ℕ => clR p.1 p.2) (encPair encX encUnary)
    (encPair (encPair (encList encNat) encBits) encRat) := by unfold clR; fun_prop

@[fun_prop] theorem clR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => clR (f a) (g a)) input (encPair (encPair (encList encNat) encBits) encRat) :=
  clR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem wR_pt : ComputableInPolyTime (fun p : RIn × ℕ => wR p.1 p.2) (encPair encX encUnary) encRat := by
  unfold wR; fun_prop

theorem sgnQ_pt : ComputableInPolyTime sgnQ encBool encRat := by unfold sgnQ; fun_prop

@[fun_prop] theorem sgnQ_pt' {α : Type} {input : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f input encBool) : ComputableInPolyTime (fun a => sgnQ (f a)) input encRat :=
  sgnQ_pt.comp hf

theorem eqU_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 + 1 = p.2)) (encPair encNat encUnary)
    encBool := by
  have h1 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 + 1) (encPair encNat encUnary) encNat :=
    ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.fst _ _)
      (ComputableTidilyInPolyTime.const 1)
  have h2 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encUnary) encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _)
  exact .of_tidy (ComputableTidilyInPolyTime.decide_eq' h1 h2)

@[fun_prop] theorem eqU_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => decide (f a + 1 = g a)) input encBool :=
  eqU_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem linkR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => linkR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encRat := by
  unfold linkR; fun_prop


@[fun_prop] theorem wR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => wR (f a) (g a)) input encRat :=
  wR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem linkR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => linkR k (f a) (g a) (h a)) input encRat :=
  (linkR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

@[fun_prop] theorem anyConst' {γ ι : Type} {encIn : γ ↪ List Bool} (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.any (f x)) encIn encBool := by
  induction l with
  | nil => simpa using (const false : ComputableInPolyTime (fun _ : γ => false) encIn encBool)
  | cons a l ih =>
    simp only [List.any_cons]
    exact bool_or.comp (g := fun x => (f x a, l.any (f x)))
      ((hf a List.mem_cons_self).prod (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))

theorem linkedR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => linkedR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encBool := by
  unfold linkedR; fun_prop

@[fun_prop] theorem linkedR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => linkedR k (f a) (g a) (h a)) input encBool :=
  (linkedR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem ipColR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => ipColR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encRat := by
  unfold ipColR; fun_prop

@[fun_prop] theorem ipColR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => ipColR k (f a) (g a) (h a)) input encRat :=
  (ipColR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem G0R_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => G0R k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encRat := by
  unfold G0R; fun_prop

@[fun_prop] theorem G0R_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => G0R k (f a) (g a) (h a)) input encRat :=
  (G0R_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem slotR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => slotR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encBool := by
  unfold slotR; fun_prop

@[fun_prop] theorem slotR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => slotR k (f a) (g a) (h a)) input encBool :=
  (slotR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

abbrev encSl : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)

theorem slots_pt (k : ℕ) : ComputableInPolyTime (slots k) encX encSl := by
  unfold slots; fun_prop


@[fun_prop] theorem slots_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => slots k (f a)) input encSl :=
  (slots_pt k).comp hf

theorem beqProd_eq : (instBEqProd : BEq (ℕ × ℕ)) = instBEqOfDecidableEq := by
  have : ∀ a b : ℕ × ℕ, (instBEqProd.beq a b) = (instBEqOfDecidableEq.beq a b) := by
    intro a b
    rw [show (instBEqOfDecidableEq.beq a b) = decide (a = b) from rfl]
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    show (a1 == b1 && a2 == b2) = _
    simp [Prod.ext_iff]; rfl
  cases h1 : (instBEqProd : BEq (ℕ × ℕ)) with
  | mk f =>
    cases h2 : (instBEqOfDecidableEq : BEq (ℕ × ℕ)) with
    | mk g =>
      congr; funext a b; have := this a b; rw [h1, h2] at this; exact this

theorem yAtR_pt : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => yAtR p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encRat := by
  unfold yAtR
  have hi : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => p.1.1.idxOf (p.2.1, p.2.2))
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encUnary := by
    have h1 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => p.1.1)
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encSl := by fun_prop
    have h2 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => (p.2.1, p.2.2))
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
      fun_prop
    rw [beqProd_eq]
    exact .of_tidy (ComputableTidilyInPolyTime.idxOfWithInput h1.tidy h2.tidy)
  fun_prop

@[fun_prop] theorem yAtR_pt' {α : Type} {input : α ↪ List Bool} {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    {g h : α → ℕ} (hsl : ComputableInPolyTime sl input encSl) (hy : ComputableInPolyTime y input (encList encRat))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => yAtR (sl a) (y a) (g a) (h a)) input encRat :=
  yAtR_pt.comp (g := fun a => ((sl a, y a), g a, h a)) ((hsl.prod hy).prod (hg.prod hh))

abbrev encG : RIn × List (ℕ × ℕ) × List ℚ ↪ List Bool := encPair encX (encPair encSl (encList encRat))

theorem gramR_pt (k : ℕ) : ComputableInPolyTime
    (fun p : (RIn × List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => gramR k p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair encG (encPair encUnary encUnary)) encRat := by
  unfold gramR deltaR; fun_prop

@[fun_prop] theorem gramR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    {g h : α → ℕ} (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => gramR k (x a) (sl a) (y a) (g a) (h a)) input encRat :=
  (gramR_pt k).comp (g := fun a => ((x a, sl a, y a), g a, h a)) ((hx.prod (hsl.prod hy)).prod (hg.prod hh))

theorem gramM_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) × List ℚ => gramM k p.1 p.2.1 p.2.2)
    encG encM := by
  unfold gramM mk; fun_prop

@[fun_prop] theorem gramM_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => gramM k (x a) (sl a) (y a)) input encM :=
  (gramM_pt k).comp (g := fun a => (x a, sl a, y a)) (hx.prod (hsl.prod hy))

theorem cutVecR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) × List ℚ => cutVecR k p.1 p.2.1 p.2.2)
    encG (encList encRat) := by
  unfold cutVecR
  refine mapWithInput (encA := encPair encUnary encUnary) (by fun_prop) ?_
  fun_prop

@[fun_prop] theorem cutVecR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => cutVecR k (x a) (sl a) (y a)) input (encList encRat) :=
  (cutVecR_pt k).comp (g := fun a => (x a, sl a, y a)) (hx.prod (hsl.prod hy))

theorem objVecR_pt : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) => objVecR p.1 p.2)
    (encPair encX encSl) (encList encRat) := by
  unfold objVecR; fun_prop

@[fun_prop] theorem objVecR_pt' {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl) :
    ComputableInPolyTime (fun a => objVecR (x a) (sl a)) input (encList encRat) :=
  objVecR_pt.comp (g := fun a => (x a, sl a)) (hx.prod hsl)

theorem objQR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) × List ℚ => objQR k p.1 p.2.1 p.2.2)
    encG encRat := by
  unfold objQR; fun_prop

@[fun_prop] theorem objQR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => objQR k (x a) (sl a) (y a)) input encRat :=
  (objQR_pt k).comp (g := fun a => (x a, sl a, y a)) (hx.prod (hsl.prod hy))


theorem dR_pt (k : ℕ) : ComputableInPolyTime (dR k) encX encUnary := by unfold dR; fun_prop

@[fun_prop] theorem dR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => dR k (f a)) input encUnary :=
  (dR_pt k).comp hf

@[fun_prop] theorem unaryCast_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => (f a : ℚ)) input encRat :=
  rat_natCast' ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hf)

theorem volR_pt (k : ℕ) : ComputableInPolyTime (volR k) encX encRat := by unfold volR; fun_prop

theorem natCeil_pt : ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) encRat encNat := by
  have h : ComputableInPolyTime (fun q : ℚ => (-⌊-q⌋).toNat) encRat encNat :=
    intBin_toNat.comp (.of_tidy (ComputableTidilyInPolyTime.intBin_neg.comp (rat_floor' (rat_neg' id')).tidy))
  refine h.of_enc_eq fun q => ?_
  rw [Int.floor_neg, neg_neg, Int.ceil_toNat]

theorem logv_pt (k : ℕ) : ComputableInPolyTime (fun x => Nat.log 2 ⌈volR k x⌉₊) encX encUnary :=
  binary_log_two.comp (natCeil_pt.comp (volR_pt k))

theorem itersR_pt (k : ℕ) : ComputableInPolyTime (itersR k) encX encUnary := by
  have := logv_pt k
  unfold itersR; fun_prop

theorem precR_pt (k : ℕ) : ComputableInPolyTime (precR k) encX encUnary := by
  have := itersR_pt k
  unfold precR; fun_prop

theorem bndR_pt (k : ℕ) : ComputableInPolyTime (bndR k) encX encUnary := by
  have := precR_pt k
  unfold bndR; fun_prop

abbrev encRS : RState ↪ List Bool := encPair (encList encRat) (encPair encM (encList encRat))

theorem initR_pt (k : ℕ) : ComputableInPolyTime (initR k) encX encRS := by
  unfold initR mk mkV; fun_prop


@[fun_prop] theorem psdRaw_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → RawMat}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encM) :
    ComputableInPolyTime (fun a => psdRaw (f a) (g a)) input (encOption (encList encRat)) :=
  SPT.psdRaw_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem cutR_pt' {α : Type} {input : α ↪ List Bool} {p d : α → ℕ} {c a : α → List ℚ}
    {Q : α → RawMat}
    (hp : ComputableInPolyTime p input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hc : ComputableInPolyTime c input (encList encRat)) (hQ : ComputableInPolyTime Q input encM)
    (ha : ComputableInPolyTime a input (encList encRat)) :
    ComputableInPolyTime (fun x => cutR (p x) (d x) (c x) (Q x) (a x)) input
      (encPair (encList encRat) encM) :=
  cutR_pt.comp (g := fun x => ((p x, d x), c x, Q x, a x)) ((hp.prod hd).prod (hc.prod (hQ.prod ha)))

abbrev encP : RIn × List (ℕ × ℕ) × ℕ × ℕ ↪ List Bool :=
  encPair encX (encPair encSl (encPair encUnary encUnary))

theorem stepR_pt (k : ℕ) : ComputableInPolyTime
    (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => stepR k q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (encPair encP encRS) encRS := by
  have hg : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => psdRaw q.1.2.2.1 (gramM k q.1.1 q.1.2.1 q.2.1))
      (encPair encP encRS) (encOption (encList encRat)) := by fun_prop
  have hd : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.1.2.1.length)
    (encPair encP encRS) encUnary := (length_list _).comp (by fun_prop)
  have hp : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.1.2.2.2)
    (encPair encP encRS) encUnary := by fun_prop
  have hc0 : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.2.1)
    (encPair encP encRS) (encList encRat) := by fun_prop
  have hQ : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.2.2.1)
    (encPair encP encRS) encM := by fun_prop
  have hA : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => cutR q.1.2.2.2 q.1.2.1.length q.2.1 q.2.2.1
        (cutVecR k q.1.1 q.1.2.1 ((psdRaw q.1.2.2.1 (gramM k q.1.1 q.1.2.1 q.2.1)).getD [])))
      (encPair encP encRS) (encPair (encList encRat) encM) := by
    have hv := optionGetDWithInput hg (const (encIn := encPair encP encRS) ([] : List ℚ))
    have hc : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => cutVecR k q.1.1 q.1.2.1 ((psdRaw q.1.2.2.1 (gramM k q.1.1 q.1.2.1 q.2.1)).getD []))
      (encPair encP encRS) (encList encRat) := cutVecR_pt' k (by fun_prop) (by fun_prop) hv
    exact cutR_pt' hp hd hc0 hQ hc
  have hB : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => cutR q.1.2.2.2 q.1.2.1.length q.2.1 q.2.2.1
        (objVecR q.1.1 q.1.2.1))
      (encPair encP encRS) (encPair (encList encRat) encM) :=
    cutR_pt' hp hd hc0 hQ (by fun_prop)
  have hpost : ComputableInPolyTime (fun r : ℕ × (List ℚ × RawMat) × List ℚ =>
      ((r.2.1.1.map (clip r.1), r.2.1.2.map (List.map (clip r.1)), r.2.2) : RState))
      (encPair encUnary (encPair (encPair (encList encRat) encM) (encList encRat))) encRS := by fun_prop
  have hb : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.1.2.2.1)
      (encPair encP encRS) encUnary := by fun_prop
  have hc2 : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.2.2.2)
      (encPair encP encRS) (encList encRat) := by fun_prop
  have hbest : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState =>
      if decide (objQR k q.1.1 q.1.2.1 q.2.2.2 < objQR k q.1.1 q.1.2.1 q.2.1) = true then q.2.1 else q.2.2.2)
      (encPair encP encRS) (encList encRat) := by fun_prop
  have hA' := hpost.comp (hb.prod (hA.prod hc2))
  have hB' := hpost.comp (hb.prod (hB.prod hbest))
  have h := ite' (optionIsSome hg) hA' hB'
  refine h.of_enc_eq fun q => ?_
  simp only [stepR, Function.comp_apply, decide_eq_true_eq]



/-! ### The main loop -/

def BL (d E : ℕ) (l : List ℚ) : Prop := l.length ≤ d ∧ ∀ q ∈ l, (encRat q).length ≤ E
def BM (d E : ℕ) (M : RawMat) : Prop := M.length ≤ d ∧ ∀ r ∈ M, BL d E r

theorem BL_len {d E : ℕ} {l : List ℚ} (h : BL d E l) : (encList encRat l).length ≤ d * (2 * E + 1) :=
  (length_encList_le _ _ h.2).trans (Nat.mul_le_mul_right _ h.1)

theorem BM_len {d E : ℕ} {M : RawMat} (h : BM d E M) :
    (encM M).length ≤ d * (2 * (d * (2 * E + 1)) + 1) :=
  (length_encList_le _ _ (fun r hr => BL_len (h.2 r hr))).trans (Nat.mul_le_mul_right _ h.1)

def ER (k : ℕ) (x : RIn) : ℕ :=
  5 * bndR k x + 6 + (encRat (4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ))).length

theorem ER_pt (k : ℕ) : ComputableInPolyTime (ER k) encX encUnary := by
  have h1 := bndR_pt k
  have h2 : ComputableInPolyTime (fun x => (encRat (4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ))).length) encX encUnary :=
    (encoding_length encRat).comp (by fun_prop)
  unfold ER; fun_prop

def RInv (k : ℕ) (x : RIn) (st : RState) : Prop :=
  BL (dR k x) (ER k x) st.1 ∧ BM (dR k x) (ER k x) st.2.1 ∧ BL (dR k x) (ER k x) st.2.2

theorem clip_le (k : ℕ) (x : RIn) (q : ℚ) : (encRat (clip (bndR k x) q)).length ≤ ER k x := by
  have := small_len (small_clip (bndR k x) q); unfold ER; omega

theorem RInv_init (k : ℕ) (x : RIn) : RInv k x (initR k x) := by
  have h0 : (encRat 0).length ≤ ER k x := by
    have := small_len (small_zero (bndR k x)); unfold ER; omega
  have hz : BL (dR k x) (ER k x) (mkV (dR k x) fun _ => 0) :=
    ⟨by simp [mkV], fun q hq => by simp only [mkV, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; exact h0⟩
  unfold RInv initR
  refine ⟨hz, ⟨by simp [mk], fun r hr => ?_⟩, hz⟩
  simp only [mk, List.mem_map] at hr
  obtain ⟨i, _, rfl⟩ := hr
  refine ⟨by simp, fun q hq => ?_⟩
  simp only [List.mem_map] at hq
  obtain ⟨j, _, rfl⟩ := hq
  split_ifs
  · unfold ER; omega
  · exact h0

theorem cutR_fst {p d : ℕ} {c : List ℚ} {Q : RawMat} {a : List ℚ} (hc : c.length ≤ d) :
    (cutR p d c Q a).1.length ≤ d := by
  unfold cutR; split_ifs
  · exact hc
  · simp [mkV]

theorem cutR_snd {p d : ℕ} {c : List ℚ} {Q : RawMat} {a : List ℚ}
    (hQ : Q.length ≤ d ∧ ∀ r ∈ Q, r.length ≤ d) :
    (cutR p d c Q a).2.length ≤ d ∧ ∀ r ∈ (cutR p d c Q a).2, r.length ≤ d := by
  unfold cutR; split_ifs
  · exact hQ
  · refine ⟨by simp [mk], fun r hr => ?_⟩
    simp only [mk, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp

theorem post_inv (k : ℕ) (x : RIn) (st : RState) (h : RInv k x st) (a : List ℚ) :
    BL (dR k x) (ER k x) ((cutR (precR k x) (slots k x).length st.1 st.2.1 a).1.map (clip (bndR k x))) ∧
    BM (dR k x) (ER k x) ((cutR (precR k x) (slots k x).length st.1 st.2.1 a).2.map
      (List.map (clip (bndR k x)))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs := cutR_snd (p := precR k x) (c := st.1) (a := a)
    (d := (slots k x).length) ⟨h2.1, fun r hr => (h2.2 r hr).1⟩
  refine ⟨⟨by rw [List.length_map]; exact cutR_fst h1.1, fun q hq => ?_⟩,
    ⟨by rw [List.length_map]; exact hs.1, fun r hr => ?_⟩⟩
  · simp only [List.mem_map] at hq
    obtain ⟨q, _, rfl⟩ := hq
    exact clip_le k x q
  · simp only [List.mem_map] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    refine ⟨by rw [List.length_map]; exact hs.2 r hr, fun q hq => ?_⟩
    simp only [List.mem_map] at hq
    obtain ⟨q, _, rfl⟩ := hq
    exact clip_le k x q

theorem RInv_step (k : ℕ) (x : RIn) (st : RState) (h : RInv k x st) :
    RInv k x (stepR k x (slots k x) (bndR k x) (precR k x) st) := by
  unfold stepR
  split_ifs
  · have := post_inv k x st h (cutVecR k x (slots k x) ((psdRaw (bndR k x) (gramM k x (slots k x) st.1)).getD []))
    exact ⟨this.1, this.2, h.2.2⟩
  · have := post_inv k x st h (objVecR x (slots k x))
    exact ⟨this.1, this.2, h.1⟩
  · have := post_inv k x st h (objVecR x (slots k x))
    exact ⟨this.1, this.2, h.2.2⟩

def SR (k : ℕ) (x : RIn) : ℕ :=
  2 * (dR k x * (2 * ER k x + 1)) + 1 +
    (2 * (dR k x * (2 * (dR k x * (2 * ER k x + 1)) + 1)) + 1 + dR k x * (2 * ER k x + 1))

theorem RInv_size (k : ℕ) (x : RIn) (st : RState) (h : RInv k x st) : (encRS st).length ≤ SR k x := by
  have h1 := BL_len h.1
  have h2 := BM_len h.2.1
  have h3 := BL_len h.2.2
  simp only [encRS, length_encPair, SR]
  omega

theorem SR_pb (k : ℕ) : PolyBounded (fun x => (encX x).length) (SR k) := by
  have h1 := ER_pt k
  have h : ComputableInPolyTime (SR k) encX encUnary := by
    have h2 : ComputableInPolyTime (fun x => ER k x) encX encUnary := h1
    unfold SR; fun_prop
  exact h.polyBounded

theorem par_pt (k : ℕ) : ComputableInPolyTime (fun x : RIn => (x, slots k x, bndR k x, precR k x)) encX encP :=
  id'.prod ((slots_pt k).prod ((bndR_pt k).prod (precR_pt k)))

theorem iterR_pt (k : ℕ) : ComputableInPolyTime
    (fun x => (stepR k x (slots k x) (bndR k x) (precR k x))^[itersR k x] (initR k x)) encX encRS :=
  (iterateWith_spec (par := fun x : RIn => (x, slots k x, bndR k x, precR k x))
    (step := fun q st => stepR k q.1 q.2.1 q.2.2.1 q.2.2.2 st)
    (par_pt k) (itersR_pt k) (initR_pt k) (stepR_pt k)
    (fun x _ st => RInv k x st) (fun x => RInv_init k x) (fun x _ st _ h => RInv_step k x st h)
    (SR_pb k) (fun x _ st _ h => RInv_size k x st h)).1

end SPT.PT

namespace SPT

theorem fR_pt (k : ℕ) : ComputableInPolyTime (fR k) (encPair encRawInst Encoding.encRat) encRawMat := by
  have h : ComputableInPolyTime (fun x : RIn => gramM k x (slots k x)
      ((stepR k x (slots k x) (bndR k x) (precR k x))^[itersR k x] (initR k x)).2.2) PT.encX PT.encM :=
    PT.gramM_pt' k id' (PT.slots_pt k) ((snd _ _).comp ((snd _ _).comp (PT.iterR_pt k)))
  exact h

end SPT

end

-- ===== Solutions/Sol_sdppt_Top.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT.Top

theorem clip_of_small {b : ℕ} {q : ℚ} (h : small b q) : clip b q = q := by
  unfold clip; simp [h.1, h.2]

theorem map_clip {b : ℕ} {σ : Type} (es : List σ) (f : σ → ℚ) (h : ∀ l, small b (f l)) :
    (es.map f).map (clip b) = es.map f := by
  rw [List.map_map]; congr 1; funext l; exact clip_of_small (h l)

theorem rmE_clip {b : ℕ} {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) (h : ∀ l l', small b (Q l l')) :
    (rmE es Q).map (List.map (clip b)) = rmE es Q := by
  unfold rmE; rw [List.map_map]; congr 1; funext l
  simp only [Function.comp_apply]; rw [List.map_map]; congr 1; funext l'; exact clip_of_small (h l l')

theorem length_card {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup) (hall : ∀ i, i ∈ es) :
    es.length = Fintype.card σ := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp [hall i]

theorem mkV_eq_map {σ : Type} (es : List σ) (f : σ → ℚ) (g : ℕ → ℚ)
    (h : ∀ i (hi : i < es.length), g i = f es[i]) : mkV es.length g = es.map f := by
  apply List.ext_get <;> simp [mkV]
  intro n h1; exact h n h1

theorem mk_eq_rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) (g : ℕ → ℕ → ℚ)
    (h : ∀ i j (hi : i < es.length) (hj : j < es.length), g i j = Q es[i] es[j]) :
    mk es.length g = rmE es Q := by
  apply List.ext_get <;> simp [mk, rmE]
  intro n h1
  apply List.ext_get <;> simp
  intro m h2; exact h n m h1 h2

variable {k : ℕ} (C : ConjInstance k) (τ : ℚ)

/-- Raw form of a spec state. -/
def rS (es : List (Slot C)) (st : State (Slot C)) : RState :=
  (es.map st.c, rmE es st.Q, es.map st.best)

theorem slots_length (es : List (Slot C)) (h : IsEnum C τ es) :
    (slots k (rawConj C, τ)).length = es.length := by
  rw [← h.2.2, List.length_map]

theorem dR_eq (es : List (Slot C)) (h : IsEnum C τ es) : dR k (rawConj C, τ) = dim C := by
  unfold dR dim; rw [slots_length C τ es h, length_card es h.1 h.2.1]

theorem volR_eq (es : List (Slot C)) (h : IsEnum C τ es) : volR k (rawConj C, τ) = volRatio C τ := by
  unfold volR volRatio initRadSq boxRad lam
  rw [dR_eq C τ es h, DR_rawConj, MR_rawConj]

theorem itersR_eq (es : List (Slot C)) (h : IsEnum C τ es) : itersR k (rawConj C, τ) = iters C τ := by
  unfold itersR iters halvings; rw [dR_eq C τ es h, volR_eq C τ es h]

theorem precR_eq (es : List (Slot C)) (h : IsEnum C τ es) : precR k (rawConj C, τ) = prec C τ := by
  unfold precR prec; rw [itersR_eq C τ es h, dR_eq C τ es h]

theorem bndR_eq (es : List (Slot C)) (h : IsEnum C τ es) : bndR k (rawConj C, τ) = bndS C τ := by
  unfold bndR bndS; rw [precR_eq C τ es h, DR_rawConj]

theorem initR_eq (es : List (Slot C)) (h : IsEnum C τ es) :
    initR k (rawConj C, τ) = rS C es (initState C) := by
  have hd : dR k (rawConj C, τ) = es.length := by unfold dR; exact slots_length C τ es h
  unfold initR rS initState
  rw [hd]
  have hD := DR_rawConj C τ
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact mkV_eq_map es _ _ (fun i hi => by simp)
  · apply mk_eq_rmE
    intro i j hi hj
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hinj : es[i] = es[j] ↔ i = j := (List.Nodup.getElem_inj_iff h.1)
    by_cases hij : i = j
    · subst hij; simp [initRadSq, hD, dim, ← length_card es h.1 h.2.1]
    · rw [if_neg hij, if_neg (fun e => hij (hinj.1 e))]; simp
  · exact mkV_eq_map es _ _ (fun i hi => by simp)

/-- One raw step refines one spec step, provided the guards do not fire. -/
theorem stepR_eq (es : List (Slot C)) (h : IsEnum C τ es) (b p : ℕ) (st : State (Slot C))
    (hT : TraceAll (small b) (C.n + 1 + C.M) (finGram C (gramOf C st.c)))
    (hv : ∀ v, psdWitness (C.n + 1 + C.M) (finGram C (gramOf C st.c)) = some v → ∀ i, small b (v i))
    (hc : ∀ l, small b ((SDPSolver.step C p st).c l)) (hQ : ∀ l l', small b ((SDPSolver.step C p st).Q l l')) :
    stepR k (rawConj C, τ) (slots k (rawConj C, τ)) b p (rS C es st) = rS C es (SDPSolver.step C p st) := by
  have hsl := slots_length C τ es h
  have hG : gramM k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map st.c) =
      rawMat (finGram C (gramOf C st.c)) := by
    rw [gramM_eq C τ es h, rawGram_eq]
  have hP := psdRaw_rawMat b _ _ hT hv
  have hW : gramWitness C (gramOf C st.c) =
      (psdWitness (C.n + 1 + C.M) (finGram C (gramOf C st.c))).map (fun v => v ∘ finSumFinEquiv) :=
    rfl
  unfold stepR rS
  simp only
  rw [hG, hP, hsl]
  rcases hw : psdWitness (C.n + 1 + C.M) (finGram C (gramOf C st.c)) with _ | v
  · -- no witness: objective cut
    have hstep : SDPSolver.step C p st = ⟨(cutUpdate p st.c st.Q (objVec C)).1,
        (cutUpdate p st.c st.Q (objVec C)).2,
        if objQ C st.best < objQ C st.c then st.c else st.best⟩ := by
      unfold SDPSolver.step; rw [hW, hw]; rfl
    rw [hstep] at hc hQ ⊢
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [objVecR_eq C τ es h, cutR_eq es h.1 h.2.1, objQR_eq C τ es h, objQR_eq C τ es h]
    refine Prod.ext (map_clip es _ hc) (Prod.ext (rmE_clip es _ hQ) ?_)
    simp only
    split_ifs <;> rfl
  · have hstep : SDPSolver.step C p st = ⟨(cutUpdate p st.c st.Q (cutVec C (v ∘ finSumFinEquiv))).1,
        (cutUpdate p st.c st.Q (cutVec C (v ∘ finSumFinEquiv))).2, st.best⟩ := by
      unfold SDPSolver.step; rw [hW, hw]; rfl
    rw [hstep] at hc hQ ⊢
    simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [cutVecR_eq C τ es h, cutR_eq es h.1 h.2.1]
    exact Prod.ext (map_clip es _ hc) (Prod.ext (rmE_clip es _ hQ) rfl)

/-- The raw solver computes the spec solver on valid inputs. -/
theorem fR_eq (hk : 5 ≤ k) (hC : C.Normalized) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    fR k (rawConj C, τ) = rawGram (sdpSolve C τ) := by
  obtain ⟨es, h⟩ := exists_enum C τ
  set p := prec C τ
  set b := bndS C τ
  have hiter : ∀ t, t ≤ iters C τ →
      (stepR k (rawConj C, τ) (slots k (rawConj C, τ)) b p)^[t] (initR k (rawConj C, τ)) =
        rS C es ((SDPSolver.step C p)^[t] (initState C)) := by
    intro t
    induction t with
    | zero => intro _; exact initR_eq C τ es h
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨_, _, _, L, H, hL, hA, hb⟩ := iter_bounds hk C hC τ hτ hτ1 t (by omega)
      obtain ⟨hT, hv⟩ := psd_small _ _ L H b hL hA hb
      obtain ⟨hc1, _, hQ1, _⟩ := iter_bounds hk C hC τ hτ hτ1 (t + 1) ht
      rw [Function.iterate_succ_apply'] at hc1 hQ1
      exact stepR_eq C τ es h b p _ hT hv hc1 hQ1
  unfold fR
  rw [bndR_eq C τ es h, precR_eq C τ es h, itersR_eq C τ es h, hiter _ le_rfl]
  unfold rS
  simp only
  rw [gramM_eq C τ es h]
  rfl

end SPT.Top

end

-- ===== Solutions/Sol_sdppt_Final.lean =====
section

open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw Turing.MultiTapeTM

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : RawInst × ℚ → RawMat,
      ComputableInPolyTime f (encPair encRawInst Encoding.encRat) encRawMat ∧
      ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
        f (rawConj C, τ) = rawGram (SDPSolver.sdpSolve C τ) :=
  ⟨SPT.fR k, SPT.fR_pt k, fun C hC τ hτ hτ1 => SPT.Top.fR_eq C τ hk hC hτ hτ1⟩

end
