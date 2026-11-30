-- Prove2me | solution 1 for SparseRatInterp.radix_grid_scan
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T17:40:11.231546+00:00
-- url     : https://prove2.me/submissions/4b9f9077-dc3e-409a-a075-f2b2eef8dbeb

import Mathlib
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open SparseLowFactors.BoundedDeg

section -- SparseGridCoordinate


namespace SparseRatInterp

open SparseLowFactors.BoundedDeg

/-- Consume one least-significant radix digit from word register 0,
using the radix in register 1. Store its enumeration value at the field
address supplied by register 2. Word cell −1 and field cell −5 are scratch. -/
def gridCoordinateInstructions : List BInstr :=
  [.base (.umod (-1) 0 1), .base (.udiv 0 0 1),
    .base (.elem (-5) (-1)), .base (.fstore 2 (-5))]

theorem bexec_gridCoordinate_at {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K) :
    let P := prior ++ (gridCoordinateInstructions ++ rest)
    ∃ wm' fm',
      bexec P fac e bb (fuel + 4) (prior.length + 0) calls md qs wm fm =
        bexec P fac e bb fuel (prior.length + 4) calls md qs wm' fm' ∧
      (wm' 0).toNat = (wm 0).toNat / (wm 1).toNat ∧
      (wm' (-1)).toNat = (wm 0).toNat % (wm 1).toNat ∧
      (∀ i : ℤ, i ≠ 0 → i ≠ -1 → wm' i = wm i) ∧
      ∀ addr : ℤ, 0 ≤ addr → fm' addr = if addr = (wm 2).toInt then
        e ((wm 0).toNat % (wm 1).toNat) else fm addr := by
  classical
  dsimp only
  let digit := wm 0 % wm 1
  let quotient := wm 0 / wm 1
  let wm' : ℤ → BitVec w := fun i =>
    if i = 0 then quotient else if i = -1 then digit else wm i
  let fm' : ℤ → K := fun i =>
    if i = (wm 2).toInt then e digit.toNat else if i = -5 then e digit.toNat else fm i
  have hget (i : ℕ) :
      (prior ++ (gridCoordinateInstructions ++ rest)).getD (prior.length+i) (.base .halt) =
        (gridCoordinateInstructions ++ rest).getD i (.base .halt) := by
    unfold List.getD
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp only [gridCoordinateInstructions,List.cons_append,List.nil_append] at hget ⊢
  refine ⟨wm',fm',?_,?_,?_,?_,?_⟩
  · conv_lhs =>
      simp only [Nat.add_assoc,bexec.eq_2,hget,
        List.getD_cons_zero,List.getD_cons_succ, Int.reduceNeg,Int.reduceEq,if_true,if_false]
  · simpa [wm',quotient] using (BitVec.toNat_udiv (x := wm 0) (y := wm 1))
  · simpa [wm',digit] using (BitVec.toNat_umod (x := wm 0) (y := wm 1))
  · intro i h₀ h₁
    simp [wm',h₀,h₁]
  · intro addr ha
    have ha' : addr ≠ -5 := by omega
    simp [fm',digit,ha',BitVec.toNat_umod]

end SparseRatInterp

end

section -- SparseRadixGrid


namespace SparseRatInterp

private def consRadixEquiv (b n : ℕ) :
    (Fin n → Fin b) × Fin b ≃ (Fin (n+1) → Fin b) where
  toFun x := Fin.cons x.2 x.1
  invFun x := (Fin.tail x, x 0)
  left_inv := by
    rintro ⟨tail,head⟩
    ext i <;> simp [Fin.tail]
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.tail]

/-- Quotient/remainder enumeration of the whole radix box, with the
least-significant digit stored as the first coordinate. -/
def radixGridEquiv (b : ℕ) : (n : ℕ) → Fin (b^n) ≃ (Fin n → Fin b)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      left_inv := fun x => Fin.ext (by
        change 0 = x.val
        have h := x.isLt
        change x.val < 1 at h
        omega)
      right_inv := fun x => funext (fun i => Fin.elim0 i) }
  | n+1 =>
    (finCongr (pow_succ b n)).trans
      ((finProdFinEquiv (m := b^n) (n := b)).symm.trans
        ((Equiv.prodCongr (radixGridEquiv b n) (Equiv.refl _)).trans (consRadixEquiv b n)))

theorem radixGrid_head (b n : ℕ) (i : Fin (b^(n+1))) :
    ((radixGridEquiv b (n+1) i) 0).val = i.val % b := by
  rfl

theorem radixGrid_tail {b : ℕ} (hb : 0 < b) (n : ℕ) (i : Fin (b^(n+1))) :
    Fin.tail (radixGridEquiv b (n+1) i) =
      radixGridEquiv b n ⟨i.val/b,(Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using i.isLt)⟩ := by
  funext j
  simp [radixGridEquiv,consRadixEquiv,Fin.tail]
  rfl

def enumeratedRadixPoint {K : Type} (enumerate : ℕ → K) {b n : ℕ} (j : Fin (b^n)) :
    Fin n → K := fun i => enumerate ((radixGridEquiv b n j) i).val

theorem enumeratedRadixPoint_exact {K : Type} [DecidableEq K]
    (enumerate : ℕ → K) (b n : ℕ) (x : Fin n → K) :
    (∀ i, x i ∈ (Finset.range b).image enumerate) ↔
      ∃ j : Fin (b^n), enumeratedRadixPoint enumerate j = x := by
  constructor
  · intro h
    have he (i : Fin n) : ∃ t : Fin b, enumerate t.val = x i := by
      obtain ⟨t,ht,heq⟩ := Finset.mem_image.mp (h i)
      exact ⟨⟨t,Finset.mem_range.mp ht⟩,heq⟩
    choose v hv using he
    refine ⟨(radixGridEquiv b n).symm v, ?_⟩
    funext i
    simp [enumeratedRadixPoint,hv]
  · rintro ⟨j,rfl⟩ i
    apply Finset.mem_image.mpr
    exact ⟨_,Finset.mem_range.mpr ((radixGridEquiv b n j) i).isLt,rfl⟩

theorem enumeratedRadixPoint_injective {K : Type} (enumerate : ℕ → K) (b n : ℕ)
    (he : Set.InjOn enumerate (Set.Iio b)) :
    Function.Injective (@enumeratedRadixPoint K enumerate b n) := by
  intro i j hij
  apply (radixGridEquiv b n).injective
  funext k
  apply Fin.ext
  exact he ((radixGridEquiv b n i) k).isLt ((radixGridEquiv b n j) k).isLt
    (congrFun hij k)

end SparseRatInterp

end

section -- SparseGridLoop


namespace SparseRatInterp
open SparseLowFactors.BoundedDeg

/-- The caller supplies a digit count in word −4, 1 in word −2 and a
negative word in −3. The digit loop reuses the positioned coordinate block. -/
def gridPointInstructions (start : ℕ) : List BInstr :=
  [.base (.sub (-6) (-4) (-2)), .base (.bltz (-6) (start+9))] ++
  gridCoordinateInstructions ++
  [.base (.add 2 2 (-2)), .base (.sub (-4) (-4) (-2)), .base (.bltz (-3) start)]

private def gridTestWords {w : ℕ} (wm : ℤ → BitVec w) : ℤ → BitVec w :=
  fun x => if x = -6 then wm (-4) - wm (-2) else wm x

private def gridStepWords {w : ℕ} (wm : ℤ → BitVec w) : ℤ → BitVec w :=
  fun x => if x = -4 then wm (-4) - wm (-2) else
    if x = 2 then wm 2 + wm (-2) else
    if x = 0 then wm 0 / wm 1 else
    if x = -1 then wm 0 % wm 1 else gridTestWords wm x

private def gridStepFields {K : Type} {w : ℕ} (e : ℕ → K)
    (wm : ℤ → BitVec w) (fm : ℤ → K) : ℤ → K :=
  fun x => if x = (wm 2).toInt then e (wm 0 % wm 1).toNat else
    if x = -5 then e (wm 0 % wm 1).toNat else fm x

private theorem grid_getD (prior rest : List BInstr) (i : ℕ) :
    (prior ++ (gridPointInstructions prior.length ++ rest)).getD (prior.length + i) (.base .halt) =
      (gridPointInstructions prior.length ++ rest).getD i (.base .halt) := by
  unfold List.getD
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem bexec_gridPoint_step {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (ha : ¬ (wm (-4) - wm (-2)).toInt < 0) (hj : (wm (-3)).toInt < 0) :
    let P := prior ++ (gridPointInstructions prior.length ++ rest)
    bexec P fac e bb (fuel+9) (prior.length+0) calls md qs wm fm =
      bexec P fac e bb fuel prior.length calls md qs (gridStepWords wm) (gridStepFields e wm fm) := by
  dsimp only
  have hget := grid_getD prior rest
  simp only [gridPointInstructions, gridCoordinateInstructions, List.cons_append,List.nil_append] at hget ⊢
  conv_lhs =>
    simp only [Nat.add_assoc,bexec.eq_2,hget,List.getD_cons_zero,List.getD_cons_succ,
      Int.reduceNeg,Int.reduceEq,ha,hj,if_true,if_false]
  rfl

theorem bexec_gridPoint_exit {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (ha : (wm (-4) - wm (-2)).toInt < 0) :
    let P := prior ++ (gridPointInstructions prior.length ++ rest)
    bexec P fac e bb (fuel+2) (prior.length+0) calls md qs wm fm =
      bexec P fac e bb fuel (prior.length+9) calls md qs (gridTestWords wm) fm := by
  dsimp only
  have hget := grid_getD prior rest
  simp only [gridPointInstructions, gridCoordinateInstructions, List.cons_append,List.nil_append] at hget ⊢
  conv_lhs =>
    simp only [Nat.add_assoc,bexec.eq_2,hget,List.getD_cons_zero,List.getD_cons_succ,
      Int.reduceNeg,Int.reduceEq,ha,if_true,if_false]
  rfl

theorem gridSignedIndex {w a : ℕ} (hw : 0 < w) (ha : a < 2^(w-1)) :
    (BitVec.ofNat w a).toInt = (a : ℤ) := by
  rw [← BitVec.ofInt_natCast]
  apply BitVec.toInt_ofInt_eq_self hw
  · have h : (0 : ℤ) ≤ 2^(w-1) := by positivity
    omega
  · exact_mod_cast ha

private theorem signedMinusOne {w : ℕ} (hw : 0 < w) :
    (-(1 : BitVec w)).toInt = -1 := by
  change (-(BitVec.ofNat w 1)).toInt = -1
  rw [BitVec.neg_ofNat_eq_ofInt_neg]
  have h : (0 : ℤ) < 2^(w-1) := by positivity
  exact BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)

/-- On the actual interpreter, a fixed instruction list stores all digits of a
radix-grid point with exactly nine operations per coordinate and two on exit.
The program reaches an arbitrary continuation with its oracle state intact. -/
theorem bexec_gridPoint_at {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (b : ℕ) (hb : 0 < b) (hw : 0 < w)
    (k a : ℕ) (j : Fin (b^k)) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (ha : a+k < 2^(w-1)) (hrow : (wm 0).toNat = j.val) (hradix : (wm 1).toNat = b)
    (hptr : wm 2 = BitVec.ofNat w a) (hcount : wm (-4) = BitVec.ofNat w k)
    (hone : wm (-2) = 1) (hjump : (wm (-3)).toInt < 0) :
    let P := prior ++ (gridPointInstructions prior.length ++ rest)
    ∃ wm' fm',
      bexec P fac e bb (fuel+(9*k+2)) (prior.length+0) calls md qs wm fm =
        bexec P fac e bb fuel (prior.length+9) calls md qs wm' fm' ∧
      wm' 2 = BitVec.ofNat w (a+k) ∧
      (∀ i : ℤ, i ≠ 0 → i ≠ 2 → i ≠ -1 → i ≠ -4 → i ≠ -6 → wm' i = wm i) ∧
      (∀ i : Fin k, fm' ((a : ℤ) + i.val) = enumeratedRadixPoint e j i) ∧
      ∀ addr : ℤ, 0 ≤ addr → (addr < a ∨ ((a+k : ℕ) : ℤ) ≤ addr) → fm' addr = fm addr := by
  dsimp only
  induction k generalizing a wm fm with
  | zero =>
    have ht : (wm (-4) - wm (-2)).toInt < 0 := by
      rw [hcount,hone]
      change ((0 : BitVec w) - 1).toInt < 0
      rw [show (0 : BitVec w) - 1 = -(1 : BitVec w) from BitVec.zero_sub _,signedMinusOne hw]
      omega
    refine ⟨gridTestWords wm,fm,?_,?_,?_,(fun i => i.elim0),fun _ _ _ => rfl⟩
    · simpa only [Nat.mul_zero,Nat.zero_add] using
        bexec_gridPoint_exit prior rest fac e bb fuel calls md qs wm fm ht
    · simpa [gridTestWords] using hptr
    · intro i _ _ _ _ hi
      simp [gridTestWords,hi]
  | succ k ih =>
    have hdec : wm (-4) - wm (-2) = BitVec.ofNat w k := by
      rw [hcount,hone,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have ht : ¬ (wm (-4) - wm (-2)).toInt < 0 := by
      rw [hdec,gridSignedIndex hw (show k < 2^(w-1) by omega)]
      omega
    let v := gridStepWords wm
    let m := gridStepFields e wm fm
    let q : Fin (b^k) := ⟨j.val/b,(Nat.div_lt_iff_lt_mul hb).mpr
      (by simpa only [pow_succ] using j.isLt)⟩
    have hv0 : (v 0).toNat = q.val := by
      simpa [v,gridStepWords,BitVec.toNat_udiv,hrow,hradix,q]
    have hv1 : (v 1).toNat = b := by simpa [v,gridStepWords,gridTestWords] using hradix
    have hv2 : v 2 = BitVec.ofNat w (a+1) := by
      simp only [v,gridStepWords,Int.reduceEq,if_true,if_false,hptr,hone]
      exact (BitVec.ofNat_add a 1).symm
    have hv4 : v (-4) = BitVec.ofNat w k := by simpa [v,gridStepWords] using hdec
    have hvone : v (-2) = 1 := by simpa [v,gridStepWords,gridTestWords] using hone
    have hvjump : (v (-3)).toInt < 0 := by simpa [v,gridStepWords,gridTestWords] using hjump
    have step := bexec_gridPoint_step prior rest fac e bb
      (fuel+(9*k+2)) calls md qs wm fm ht hjump
    obtain ⟨v',m',hr,hptr',hwmem,hdigits,hfields⟩ :=
      ih (a+1) q v m (by omega) hv0 hv1 hv2 hv4 hvone hvjump
    have hp : (wm 2).toInt = a := hptr ▸ gridSignedIndex hw (show a < 2^(w-1) by omega)
    refine ⟨v',m',?_,?_,?_,?_,?_⟩
    · rw [show fuel + (9 * (k+1) + 2) = fuel+(9*k+2)+9 by omega,step]
      simpa only [Nat.add_zero] using hr
    · rw [hptr']
      congr 1
      omega
    · intro i h0 h2 h1 h4 h6
      rw [hwmem i h0 h2 h1 h4 h6]
      simp [v,gridStepWords,gridTestWords,h0,h2,h1,h4,h6]
    · intro i
      refine Fin.cases ?_ (fun t => ?_) i
      · change m' ((a : ℤ) + 0) = enumeratedRadixPoint e j 0
        rw [add_zero,hfields _ (by omega) (Or.inl (by omega))]
        simp [m,gridStepFields,hp,enumeratedRadixPoint,radixGrid_head,BitVec.toNat_umod,hrow,hradix]
      · have htail := radixGrid_tail hb k j
        change m' ((a : ℤ) + (t.val + 1 : ℕ)) = e ((radixGridEquiv b (k+1) j) t.succ).val
        rw [show (a : ℤ) + (t.val + 1 : ℕ) = ((a+1 : ℕ) : ℤ)+t.val by omega,hdigits t]
        have he := congrFun htail t
        exact congrArg (fun x : Fin b => e x.val) he.symm
    · intro addr haddr hout
      rw [hfields addr haddr (by
        rcases hout with h | h
        · left
          omega
        · right
          omega)]
      have hne : addr ≠ (wm 2).toInt := by rw [hp]; rcases hout with h | h <;> omega
      have hneg : addr ≠ -5 := by omega
      simp [m,gridStepFields,hne,hneg]

#print axioms bexec_gridPoint_at

end SparseRatInterp

end

section -- SparseGridRow


namespace SparseRatInterp
open SparseLowFactors.BoundedDeg

def gridRowHead (start : ℕ) : List BInstr :=
  [.base (.sub (-13) (-7) (-9)), .base (.bltz (-13) (start+3)),
    .base (.bltz (-3) (start+22)), .base (.add 0 (-7) (-10)),
    .base (.add 2 (-10) (-10)), .base (.add (-4) (-8) (-10))]

def gridRowTail (start : ℕ) : List BInstr :=
  [.query (-10) (-10) (-11) (-12), .base (.fstore (-14) (-11)), .base (.store (-15) (-12)),
    .base (.add (-7) (-7) (-2)), .base (.add (-14) (-14) (-2)),
    .base (.add (-15) (-15) (-2)), .base (.bltz (-3) start)]

/-- The outer loop visits each row, generates its coordinates, queries the
oracle and records the flag and value in separate banks. -/
def gridRowsProgram (start : ℕ) : List BInstr :=
  gridRowHead start ++ (gridPointInstructions (start+6) ++ gridRowTail start)

def rowTest {w : ℕ} (wm : ℤ → BitVec w) : ℤ → BitVec w :=
  fun z => if z = -13 then wm (-7) - wm (-9) else wm z

private def rowPrepare {w : ℕ} (wm : ℤ → BitVec w) : ℤ → BitVec w :=
  fun z => if z = -4 then wm (-8) + wm (-10) else
    if z = 2 then wm (-10) + wm (-10) else
    if z = 0 then wm (-7) + wm (-10) else rowTest wm z

private theorem rowHead_getD (prior rest : List BInstr) (i : ℕ) :
    (prior ++ (gridRowsProgram prior.length ++ rest)).getD (prior.length+i) (.base .halt) =
      (gridRowsProgram prior.length ++ rest).getD i (.base .halt) := by
  unfold List.getD
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem bexec_rowPrepare {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (hr : (wm (-7) - wm (-9)).toInt < 0) :
    let P := prior ++ (gridRowsProgram prior.length ++ rest)
    bexec P fac e bb (fuel+5) (prior.length+0) calls md qs wm fm =
      bexec P fac e bb fuel (prior.length+6) calls md qs (rowPrepare wm) fm := by
  dsimp only
  have hget := rowHead_getD prior rest
  simp only [gridRowsProgram,gridRowHead,List.cons_append,List.nil_append] at hget ⊢
  conv_lhs =>
    simp only [Nat.add_assoc,bexec.eq_2,hget,List.getD_cons_zero,List.getD_cons_succ,
      Int.reduceNeg,Int.reduceEq,hr,if_true,if_false]
  rfl

theorem bexec_gridRows_exit {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (hr : ¬ (wm (-7) - wm (-9)).toInt < 0) (hj : (wm (-3)).toInt < 0) :
    let P := prior ++ (gridRowsProgram prior.length ++ rest)
    bexec P fac e bb (fuel+3) (prior.length+0) calls md qs wm fm =
      bexec P fac e bb fuel (prior.length+22) calls md qs (rowTest wm) fm := by
  dsimp only
  have hget := rowHead_getD prior rest
  simp only [gridRowsProgram,gridRowHead,List.cons_append,List.nil_append] at hget ⊢
  conv_lhs =>
    simp only [Nat.add_assoc,bexec.eq_2,hget,List.getD_cons_zero,List.getD_cons_succ,
      Int.reduceNeg,Int.reduceEq,hr,hj,if_true,if_false]
  rfl

private def rowRecordWords {w : ℕ} (wm : ℤ → BitVec w) (flag : BitVec w) : ℤ → BitVec w :=
  fun z => if z = -15 then wm (-15) + wm (-2) else
    if z = -14 then wm (-14) + wm (-2) else
    if z = -7 then wm (-7) + wm (-2) else
    if z = (wm (-15)).toInt then flag else
    if z = -12 then flag else wm z

private def rowRecordFields {K : Type} {w : ℕ} (wm : ℤ → BitVec w) (fm : ℤ → K) (out : K) : ℤ → K :=
  fun z => if z = (wm (-14)).toInt then out else if z = -11 then out else fm z

private theorem bexec_rowRecord {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (start : ℕ) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (hf : 16 ≤ (wm (-15)).toInt) (hj : (wm (-3)).toInt < 0) :
    let P := prior ++ (gridRowTail start ++ rest)
    let pt : ℕ → K := fun i => fm ((wm (-10)).toInt+i)
    let ans := bb (wm (-10)).toNat pt
    bexec P fac e bb (fuel+7) (prior.length+0) calls md qs wm fm =
      bexec P fac e bb fuel start calls md (qs ++ [((wm (-10)).toNat,pt)])
        (rowRecordWords wm (if ans.isSome then 1 else 0)) (rowRecordFields wm fm (ans.getD 0)) := by
  dsimp only
  have hget (i : ℕ) : (prior ++ (gridRowTail start ++ rest)).getD (prior.length+i) (.base .halt) =
      (gridRowTail start ++ rest).getD i (.base .halt) := by
    unfold List.getD
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have h₁ : (-7 : ℤ) ≠ (wm (-15)).toInt := by omega
  have h₂ : (-2 : ℤ) ≠ (wm (-15)).toInt := by omega
  have h₃ : (-14 : ℤ) ≠ (wm (-15)).toInt := by omega
  have h₄ : (-15 : ℤ) ≠ (wm (-15)).toInt := by omega
  have h₅ : (-3 : ℤ) ≠ (wm (-15)).toInt := by omega
  simp only [gridRowTail,List.cons_append,List.nil_append] at hget ⊢
  conv_lhs =>
    simp only [Nat.add_assoc,bexec.eq_2,hget,List.getD_cons_zero,List.getD_cons_succ,
      Int.reduceNeg,Int.reduceEq,h₁,h₂,h₃,h₄,h₅,hj,if_true,if_false]
  rfl

private theorem gridSignedDiff {w x y : ℕ} (hw : 0 < w)
    (hx : x < 2^(w-1)) (hy : y < 2^(w-1)) :
    (BitVec.ofNat w x - BitVec.ofNat w y).toInt = (x : ℤ) - y := by
  rw [BitVec.toInt_sub, gridSignedIndex hw hx, gridSignedIndex hw hy, ← BitVec.toInt_ofInt]
  have hx' : (x : ℤ) < 2^(w-1) := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2^(w-1) := by exact_mod_cast hy
  apply BitVec.toInt_ofInt_eq_self hw <;> omega

private theorem gridNat {w k : ℕ} (hw : 0 < w) (hk : k < 2^(w-1)) :
    (BitVec.ofNat w k).toNat = k := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Register contract at the head of the outer row loop. Other cells can
contain data from the surrounding algorithm. -/
structure GridRowReady {w : ℕ} (wm : ℤ → BitVec w) (n b i R : ℕ) : Prop where
  one : wm (-2) = 1
  jump : (wm (-3)).toInt < 0
  index : wm (-7) = BitVec.ofNat w i
  dims : wm (-8) = BitVec.ofNat w n
  limit : wm (-9) = BitVec.ofNat w R
  z : wm (-10) = 0
  valuePtr : wm (-14) = BitVec.ofNat w (n+i)
  flagPtr : wm (-15) = BitVec.ofNat w (16+i)
  radix : (wm 1).toNat = b

/-- One outer loop iteration evaluates the blackbox on row i, with the
full query log and all earlier result and flag cells preserved. -/
theorem bexec_gridRows_step {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) {n b i : ℕ}
    (hb : 0 < b) (hw : 0 < w) (hi : i < b^n)
    (hsize : n+b^n+16 < 2^(w-1)) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (ready : GridRowReady wm n b i (b^n))
    (answer : (Fin n → K) → Option K) (agree : ∀ pt, bb 0 pt = answer (ptOf n pt)) :
    let P := prior ++ (gridRowsProgram prior.length ++ rest)
    let pt : Fin n → K := enumeratedRadixPoint e (⟨i,hi⟩ : Fin (b^n))
    let value := answer pt
    ∃ wm' fm' query,
      bexec P fac e bb (fuel+(9*n+14)) (prior.length+0) calls md qs wm fm =
        bexec P fac e bb fuel prior.length calls md (qs ++ [(0,query)]) wm' fm' ∧
      ptOf n query = pt ∧ GridRowReady wm' n b (i+1) (b^n) ∧
      (∀ k : ℕ, wm' (16+k) = if k = i then (if value.isSome then 1 else 0) else wm (16+k)) ∧
      ∀ k : ℕ, fm' ((n : ℤ)+k) = if k = i then value.getD 0 else fm ((n : ℤ)+k) := by
  dsimp only
  have ht : (wm (-7) - wm (-9)).toInt < 0 := by
    rw [ready.index,ready.limit,gridSignedDiff hw (by omega : i < 2^(w-1)) (by omega)]
    exact sub_neg.mpr (by exact_mod_cast hi)
  let beginCode := prior ++ gridRowHead prior.length
  let doneCode := gridRowTail prior.length ++ rest
  let v := rowPrepare wm
  have hbegin : beginCode.length = prior.length+6 := by simp [beginCode,gridRowHead]
  have hv0 : (v 0).toNat = i := by
    simpa [v,rowPrepare,ready.index,ready.z] using gridNat hw (show i < 2^(w-1) by omega)
  have hv1 : (v 1).toNat = b := by simpa [v,rowPrepare,rowTest] using ready.radix
  have hv2 : v 2 = BitVec.ofNat w 0 := by simp [v,rowPrepare,ready.z]
  have hv4 : v (-4) = BitVec.ofNat w n := by simp [v,rowPrepare,ready.dims,ready.z]
  have hvone : v (-2) = 1 := by simpa [v,rowPrepare,rowTest] using ready.one
  have hvjump : (v (-3)).toInt < 0 := by simpa [v,rowPrepare,rowTest] using ready.jump
  obtain ⟨u,g,hInner,_,hpersist,hpoint,houtside⟩ :=
    bexec_gridPoint_at beginCode doneCode fac e bb (fuel+7) calls md qs b hb hw n 0 ⟨i,hi⟩ v fm
      (by omega) hv0 hv1 hv2 hv4 hvone hvjump
  have keep (z : ℤ) (h0 : z ≠ 0) (h2 : z ≠ 2) (h1 : z ≠ -1) (h4 : z ≠ -4)
      (h6 : z ≠ -6) (h13 : z ≠ -13) : u z = wm z := by
    rw [hpersist z h0 h2 h1 h4 h6]
    simp [v,rowPrepare,rowTest,h0,h2,h4,h13]
  have u7 : u (-7) = BitVec.ofNat w i := (keep _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ready.index
  have u14 : u (-14) = BitVec.ofNat w (n+i) := (keep _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ready.valuePtr
  have u15 : u (-15) = BitVec.ofNat w (16+i) := (keep _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ready.flagPtr
  have uOne : u (-2) = 1 := (keep _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ready.one
  have uZero : u (-10) = 0 := (keep _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ready.z
  have ujump : (u (-3)).toInt < 0 := by rw [keep _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]; exact ready.jump
  have hs14 : (u (-14)).toInt = (n : ℤ)+i := by
    rw [u14,gridSignedIndex hw (show n+i < 2^(w-1) by omega)]
    push_cast
    rfl
  have hs15 : (u (-15)).toInt = 16+(i : ℤ) := by
    rw [u15,gridSignedIndex hw (show 16+i < 2^(w-1) by omega)]
    push_cast
    rfl
  let rawPoint : ℕ → K := fun k => g ((k : ℕ) : ℤ)
  have hpt : ptOf n rawPoint = enumeratedRadixPoint e (⟨i,hi⟩ : Fin (b^n)) := by
    funext j
    simpa [ptOf,rawPoint] using hpoint j
  let ans := answer (enumeratedRadixPoint e (⟨i,hi⟩ : Fin (b^n)))
  let flag : BitVec w := if ans.isSome then 1 else 0
  let u' := rowRecordWords u flag
  let g' := rowRecordFields u g (ans.getD 0)
  let priorQuery := beginCode ++ gridPointInstructions (prior.length+6)
  have hqueryLen : priorQuery.length = prior.length+15 := by
    simp [priorQuery,hbegin,gridPointInstructions,gridCoordinateInstructions]
  have hNext := bexec_rowRecord priorQuery rest prior.length fac e bb fuel calls md qs u g
    (show 16 ≤ (u (-15)).toInt by rw [hs15]; omega) ujump
  have hNext' := hNext
  dsimp only at hNext'
  rw [uZero,hqueryLen] at hNext'
  have hn0 : (0 : BitVec w).toNat = 0 := by
    change (0#w).toNat = 0
    simp
  have hi0 : (0 : BitVec w).toInt = 0 := by
    change (0#w).toInt = 0
    simp
  have hraw : (fun k : ℕ => g ((0 : BitVec w).toInt + (k : ℤ))) = rawPoint := by
    funext k
    rw [hi0,zero_add]
  rw [hn0,hraw,agree,hpt] at hNext'
  refine ⟨u',g',rawPoint,?_,hpt,?_,?_,?_⟩
  · have hStart := bexec_rowPrepare prior rest fac e bb (fuel+7+(9*n+2)) calls md qs wm fm ht
    rw [show fuel+(9*n+14)=fuel+7+(9*n+2)+5 by omega,hStart]
    have he : bexec (prior ++ (gridRowsProgram prior.length ++ rest)) fac e bb
        (fuel+7+(9*n+2)) (prior.length+6) calls md qs v fm =
      bexec (prior ++ (gridRowsProgram prior.length ++ rest)) fac e bb
        (fuel+7) (prior.length+15) calls md qs u g := by
      simpa only [beginCode,doneCode,hbegin,gridRowsProgram,List.append_assoc,Nat.add_zero,Nat.add_assoc,
        show 6+9=15 by decide] using hInner
    rw [he]
    simpa only [priorQuery,beginCode,hqueryLen,gridRowsProgram,List.append_assoc,Nat.add_zero] using hNext'
  · have hSame (z : ℤ) (hz : z < 0 ∨ z = 1) (h15 : z ≠ -15) (h14 : z ≠ -14)
        (h7 : z ≠ -7) (h12 : z ≠ -12) :
        u' z = u z := by
      have hh : z ≠ (u (-15)).toInt := by rw [hs15]; rcases hz with h | h <;> omega
      simp [u',rowRecordWords,h15,h14,h7,h12,hh]
    constructor
    · rw [hSame _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide),uOne]
    · rw [hSame _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)]
      exact ujump
    · simp [u',rowRecordWords,u7,uOne,BitVec.ofNat_add]
    · rw [hSame _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)]
      exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.dims
    · rw [hSame _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)]
      exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.limit
    · rw [hSame _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide),uZero]
    · simpa [u',rowRecordWords,u14,uOne,BitVec.ofNat_add,Nat.add_assoc,BitVec.add_assoc]
    · simpa [u',rowRecordWords,u15,uOne,BitVec.ofNat_add,Nat.add_assoc,BitVec.add_assoc]
    · rw [hSame _ (Or.inr rfl) (by decide) (by decide) (by decide) (by decide),
        keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ready.radix
  · intro k
    have hbase : 16 ≤ (16 : ℤ)+(k : ℤ) := by omega
    have he : ((16 : ℤ)+(k : ℤ) = (u (-15)).toInt) ↔ k = i := by rw [hs15]; omega
    have hold : u (16+(k : ℤ)) = wm (16+(k : ℤ)) := keep _ (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    simp [u',rowRecordWords,he,hold,flag,ans,show (16 : ℤ)+(k:ℤ) ≠ -15 by omega,
      show (16 : ℤ)+(k:ℤ) ≠ -14 by omega,show (16 : ℤ)+(k:ℤ) ≠ -7 by omega,
      show (16 : ℤ)+(k:ℤ) ≠ -12 by omega]
  · intro k
    have he : ((n : ℤ)+(k : ℤ) = (u (-14)).toInt) ↔ k = i := by rw [hs14]; omega
    have hold := houtside ((n : ℤ)+(k : ℤ)) (by omega) (Or.inr (by omega))
    simp [g',rowRecordFields,he,hold,ans,show (n : ℤ)+(k:ℤ) ≠ -11 by omega]

#print axioms bexec_gridRows_step

end SparseRatInterp

end

section -- SparseGridRows


namespace SparseRatInterp
open SparseLowFactors.BoundedDeg

/-- The program only visits indices less than the grid cardinality.
Using a total expression here makes the transcript independent of proof casts. -/
def gridPointAt {K : Type} (e : ℕ → K) (b n : ℕ) (hb : 0 < b) (i : ℕ) : Fin n → K :=
  enumeratedRadixPoint e (⟨i % b^n,Nat.mod_lt _ (pow_pos hb _)⟩ : Fin (b^n))

theorem gridPointAt_eq {K : Type} (e : ℕ → K) (b n : ℕ) (hb : 0 < b) {i : ℕ}
    (hi : i < b^n) :
    gridPointAt e b n hb i = enumeratedRadixPoint e (⟨i,hi⟩ : Fin (b^n)) := by
  unfold gridPointAt
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hi)

/-- Replay all remaining rows and reach the supplied continuation. Only the
interval of scanned rows is overwritten in the two result banks. -/
theorem bexec_gridRows_at {K : Type} [Field K] {w : ℕ}
    (prior rest : List BInstr) (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
    (fuel calls md : ℕ) (qs : List (ℕ × (ℕ → K))) (n b : ℕ)
    (hb : 0 < b) (hw : 0 < w) (hsize : n+b^n+16 < 2^(w-1))
    (answer : (Fin n → K) → Option K) (agree : ∀ pt, bb 0 pt = answer (ptOf n pt))
    (k i : ℕ) (remaining : i+k=b^n) (wm : ℤ → BitVec w) (fm : ℤ → K)
    (ready : GridRowReady wm n b i (b^n)) :
    let P := prior ++ (gridRowsProgram prior.length ++ rest)
    let baseResult := fun j => answer (gridPointAt e b n hb j)
    let project := fun q : ℕ × (ℕ → K) => (q.1,ptOf n q.2)
    ∃ wm' fm' log,
      bexec P fac e bb (fuel+((9*n+14)*k+3)) (prior.length+0) calls md qs wm fm =
        bexec P fac e bb fuel (prior.length+22) calls md log wm' fm' ∧
      log.map project = qs.map project ++
        List.ofFn (fun t : Fin k => (0,gridPointAt e b n hb (i+t.val))) ∧
      (∀ j : ℕ, wm' (16+j) = if i ≤ j ∧ j < i+k then
        (if (baseResult j).isSome then 1 else 0) else wm (16+j)) ∧
      ∀ j : ℕ, fm' ((n : ℤ)+j) = if i ≤ j ∧ j < i+k then
        (baseResult j).getD 0 else fm ((n : ℤ)+j) := by
  dsimp only
  induction k generalizing i qs wm fm with
  | zero =>
    have hr : ¬ (wm (-7)-wm (-9)).toInt < 0 := by
      rw [ready.index,ready.limit,show i=b^n by omega]
      simp
    refine ⟨rowTest wm,fm,qs,?_,?_,?_,?_⟩
    · simpa only [Nat.mul_zero,Nat.zero_add] using
        bexec_gridRows_exit prior rest fac e bb fuel calls md qs wm fm hr ready.jump
    · simp
    · intro j
      have h : ¬ (i ≤ j ∧ j < i+0) := by omega
      have hcell : (16 : ℤ)+(j : ℤ) ≠ -13 := by omega
      simp [h,rowTest,hcell]
    · intro j
      have h : ¬ (i ≤ j ∧ j < i+0) := by omega
      simp [h]
  | succ k ih =>
    have hi : i < b^n := by omega
    have hp := gridPointAt_eq e b n hb hi
    obtain ⟨u,g,pt,hStep,hPoint,hReady,hFlag,hValue⟩ := bexec_gridRows_step
      prior rest fac e bb (fuel+((9*n+14)*k+3)) calls md qs hb hw hi hsize wm fm ready answer agree
    obtain ⟨u',g',log,hRun,hLog,hFlags,hValues⟩ :=
      ih (qs++[(0,pt)]) (i+1) (by omega) u g hReady
    refine ⟨u',g',log,?_,?_,?_,?_⟩
    · rw [show fuel+((9*n+14)*(k+1)+3) = fuel+((9*n+14)*k+3)+(9*n+14) by ring,hStep]
      simpa only [Nat.add_zero] using hRun
    · rw [hLog,List.map_append,List.map_singleton,List.ofFn_succ]
      simp only [hPoint,←hp,Nat.add_zero,List.append_assoc,List.singleton_append]
      congr 2
      apply congrArg (fun f : Fin k → ℕ × (Fin n → K) => List.ofFn f)
      funext t
      have ht : i + 1 + t.val = i + t.succ.val := by simp [Fin.val_succ]; omega
      rw [ht]
    · intro j
      rw [hFlags j,hFlag j]
      by_cases he : j=i
      · subst j
        rw [if_neg (by omega),if_pos (by omega : i ≤ i ∧ i < i+(k+1)),if_pos rfl]
        simp only [hp]
      · rw [if_neg he]
        have H : ((i+1 ≤ j) ∧ j < i+1+k) ↔ (i ≤ j ∧ j < i+(k+1)) := by omega
        by_cases hj : i ≤ j ∧ j < i+(k+1)
        · rw [if_pos (H.mpr hj),if_pos hj]
        · rw [if_neg (mt H.mp hj),if_neg hj]
    · intro j
      rw [hValues j,hValue j]
      by_cases he : j=i
      · subst j
        rw [if_neg (by omega),if_pos (by omega : i ≤ i ∧ i < i+(k+1)),if_pos rfl]
        simp only [hp]
      · rw [if_neg he]
        have H : ((i+1 ≤ j) ∧ j < i+1+k) ↔ (i ≤ j ∧ j < i+(k+1)) := by omega
        by_cases hj : i ≤ j ∧ j < i+(k+1)
        · rw [if_pos (H.mpr hj),if_pos hj]
        · rw [if_neg (mt H.mp hj),if_neg hj]

/-- With its control registers prepared, the actual RAM scans the full grid
and halts after at most the stated number of charged instructions. -/
theorem gridRows_brun {K : Type} [Field K] {w : ℕ}
    (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K) (n b : ℕ)
    (hb : 0 < b) (hw : 0 < w) (hsize : n+b^n+16 < 2^(w-1))
    (answer : (Fin n → K) → Option K) (agree : ∀ pt, bb 0 pt = answer (ptOf n pt))
    (wm : ℤ → BitVec w) (fm : ℤ → K) (ready : GridRowReady wm n b 0 (b^n)) :
    ∃ res,
      brun (gridRowsProgram 0 ++ [.base .halt]) fac e bb
        ((9*n+14)*(b^n)+4) wm fm = some res ∧ res.facCalls = 0 ∧
      res.queries.map (fun q => (q.1,ptOf n q.2)) =
        List.ofFn (fun i : Fin (b^n) => (0,enumeratedRadixPoint e i)) ∧
      (∀ i : Fin (b^n), res.wm (16+i.val) =
        if (answer (enumeratedRadixPoint e i)).isSome then 1 else 0) ∧
      ∀ i : Fin (b^n), res.fm ((n : ℤ)+i.val) = (answer (enumeratedRadixPoint e i)).getD 0 := by
  obtain ⟨u,g,log,he,hl,hwmem,hfmem⟩ := bexec_gridRows_at [] [.base .halt] fac e bb
    1 0 0 [] n b hb hw hsize answer agree (b^n) 0 (Nat.zero_add _) wm fm ready
  have hlen : (gridRowsProgram 0).length = 22 := by
    simp [gridRowsProgram,gridRowHead,gridPointInstructions,gridCoordinateInstructions,gridRowTail]
  have hget : (gridRowsProgram 0 ++ [BInstr.base Instr.halt]).getD 22 (.base .halt) = .base .halt := by
    unfold List.getD
    rw [List.getElem?_append_right (by omega),hlen]
    rfl
  refine ⟨⟨u,g,0,0,log⟩,?_,rfl,?_,?_,?_⟩
  · simp only [List.length_nil,Nat.zero_add,List.nil_append] at he
    rw [show 1+((9*n+14)*b^n+3) = (9*n+14)*b^n+4 by omega] at he
    have hhalt : bexec (gridRowsProgram 0 ++ [BInstr.base Instr.halt]) fac e bb
        (0+1) 22 0 0 log u g = some ⟨u,g,0,0,log⟩ := by
      rw [bexec.eq_2,hget]
    exact he.trans hhalt
  · simp only [List.map_nil,List.nil_append,Nat.zero_add] at hl
    rw [hl]
    congr 1
    funext i
    rw [gridPointAt_eq e b n hb i.isLt]
  · intro i
    change u (16+i.val) = _
    simp only [hwmem i.val,Nat.zero_le,Nat.zero_add,true_and,if_pos i.isLt,gridPointAt_eq e b n hb i.isLt]
  · intro i
    change g ((n : ℤ)+i.val) = _
    simp only [hfmem i.val,Nat.zero_le,Nat.zero_add,true_and,if_pos i.isLt,gridPointAt_eq e b n hb i.isLt]

#print axioms bexec_gridRows_at
#print axioms gridRows_brun

end SparseRatInterp

end

section -- SparseGridDelivery


namespace SparseRatInterp
open SparseLowFactors.BoundedDeg

theorem radixGrid_digit (b : ℕ) (hb : 0 < b) (n : ℕ) (i : Fin (b^n)) (j : Fin n) :
    ((radixGridEquiv b n i) j).val = i.val / b^j.val % b := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun t => ?_) j
    · simpa only [Fin.val_zero,pow_zero,Nat.div_one] using radixGrid_head b n i
    · let q : Fin (b^n) := ⟨i.val/b,(Nat.div_lt_iff_lt_mul hb).mpr
        (by simpa only [pow_succ] using i.isLt)⟩
      have ht : (radixGridEquiv b (n+1) i) t.succ = (radixGridEquiv b n q) t :=
        congrFun (radixGrid_tail hb n i) t
      rw [ht,ih q t]
      simp only [q,Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ]
      rw [Nat.mul_comm b (b^t.val)]

theorem radix_grid_scan_checked :
    ∃ P : List BInstr,
      ∀ (K : Type) [Field K] (w n b : ℕ), 0 < b → 0 < w →
        n+b^n+16 < 2^(w-1) →
        ∀ (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
          (answer : (Fin n → K) → Option K),
          (∀ pt, bb 0 pt = answer (ptOf n pt)) →
          ∀ (wm : ℤ → BitVec w) (fm : ℤ → K),
            (wm (-2) = 1 ∧ (wm (-3)).toInt < 0 ∧ wm (-7) = 0 ∧
              wm (-8) = BitVec.ofNat w n ∧ wm (-9) = BitVec.ofNat w (b^n) ∧
              wm (-10) = 0 ∧ wm (-14) = BitVec.ofNat w n ∧
              wm (-15) = BitVec.ofNat w 16 ∧ (wm 1).toNat = b) →
            let point := fun (i : Fin (b^n)) (j : Fin n) => e (i.val / b^j.val % b)
            ∃ res,
              brun P fac e bb ((9*n+14)*b^n+4) wm fm = some res ∧ res.facCalls = 0 ∧
              res.queries.map (fun q => (q.1,ptOf n q.2)) =
                List.ofFn (fun i : Fin (b^n) => (0,point i)) ∧
              (∀ i : Fin (b^n), res.wm (16+i.val) =
                if (answer (point i)).isSome then 1 else 0) ∧
              ∀ i : Fin (b^n), res.fm ((n : ℤ)+i.val) = (answer (point i)).getD 0 := by
  refine ⟨gridRowsProgram 0 ++ [.base .halt],?_⟩
  intro K _ w n b hb hw hsize fac e bb answer agree wm fm hready
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hready
  have ready : GridRowReady wm n b 0 (b^n) := ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  obtain ⟨res,hRun,hCalls,hLog,hFlags,hValues⟩ :=
    gridRows_brun fac e bb n b hb hw hsize answer agree wm fm ready
  have hPt (i : Fin (b^n)) : enumeratedRadixPoint e i =
      (fun j : Fin n => e (i.val / b^j.val % b)) := by
    funext j
    exact congrArg e (radixGrid_digit b hb n i j)
  exact ⟨res,hRun,hCalls,by simpa only [hPt] using hLog,by simpa only [hPt] using hFlags,
    by simpa only [hPt] using hValues⟩

#print axioms radix_grid_scan_checked

end SparseRatInterp

end

namespace SparseRatInterp

theorem _root_.solution :
    ∃ P : List BInstr,
      ∀ (K : Type) [Field K] (w n b : ℕ), 0 < b → 0 < w →
        n+b^n+16 < 2^(w-1) →
        ∀ (fac : FactorOracle K) (e : ℕ → K) (bb : BlackBox K)
          (answer : (Fin n → K) → Option K),
          (∀ pt, bb 0 pt = answer (ptOf n pt)) →
          ∀ (wm : ℤ → BitVec w) (fm : ℤ → K),
            (wm (-2) = 1 ∧ (wm (-3)).toInt < 0 ∧ wm (-7) = 0 ∧
              wm (-8) = BitVec.ofNat w n ∧ wm (-9) = BitVec.ofNat w (b^n) ∧
              wm (-10) = 0 ∧ wm (-14) = BitVec.ofNat w n ∧
              wm (-15) = BitVec.ofNat w 16 ∧ (wm 1).toNat = b) →
            let point := fun (i : Fin (b^n)) (j : Fin n) => e (i.val / b^j.val % b)
            ∃ res,
              brun P fac e bb ((9*n+14)*b^n+4) wm fm = some res ∧ res.facCalls = 0 ∧
              res.queries.map (fun q => (q.1,ptOf n q.2)) =
                List.ofFn (fun i : Fin (b^n) => (0,point i)) ∧
              (∀ i : Fin (b^n), res.wm (16+i.val) =
                if (answer (point i)).isSome then 1 else 0) ∧
              ∀ i : Fin (b^n), res.fm ((n : ℤ)+i.val) = (answer (point i)).getD 0 := radix_grid_scan_checked

end SparseRatInterp
