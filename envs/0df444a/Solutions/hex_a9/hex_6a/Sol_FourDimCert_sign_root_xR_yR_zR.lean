-- Prove2me | solution 1 for FourDimCert.sign_root_xR_yR_zR
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:15:57.465268+00:00
-- url     : https://prove2.me/submissions/97a02835-40fc-47d9-89d6-68d28762a8ac

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset

namespace FourDimBranch_root_xR_yR_zR

open _root_.Bernstein _root_.FourDimCert

namespace CheckCore

theorem halfSum_add_shift (n : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    halfSum n (fun r => a r + a (r + 1)) i = halfSum (n + 1) a i := by
  simp only [halfSum, ← Nat.choose_eq_fast_choose]
  have hpad : (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * a (i + (k + 1))) =
      ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * a (i + (k + 1)) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  calc
    _ = (∑ k ∈ range (n + 1), (n.choose k : ℤ) * a (i + k)) +
        ∑ k ∈ range (n + 1), (n.choose k : ℤ) * a (i + (k + 1)) := by
      simp only [← sum_add_distrib, ← Nat.add_assoc, mul_add]
    _ = (∑ k ∈ range (n + 1), ((n.choose (k + 1) : ℤ) + (n.choose k : ℤ)) * a (i + (k + 1))) +
        (n.choose 0 : ℤ) * a (i + 0) := by
      rw [sum_range_succ' (f := fun k => (n.choose k : ℤ) * a (i + k)), ← hpad]
      simp only [add_mul, sum_add_distrib]
      abel
    _ = _ := by
      rw [sum_range_succ' (f := fun k => ((n + 1).choose k : ℤ) * a (i + k))]
      congr 1
      · apply sum_congr rfl
        intro k hk
        rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
      · simp

@[simp] theorem coefficient_tabulate (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ)
    (hi : i ≤ n₁) (hj : j ≤ n₂) (hk : k ≤ n₃) : coefficient (tabulate n₁ n₂ n₃ f) i j k = f i j k := by
  simp [coefficient, tabulate, hi, hj, hk, getElem?_pos]

end CheckCore

namespace FastOuterSupport

open CheckCore _root_.Bernstein

abbrev Plane := List (List ℤ)
abbrev Tensor := List Plane

def toPlanes (a : IntTensor) : Tensor :=
  a.toList.map (fun p => p.toList.map Array.toList)

def ofPlanes (a : Tensor) : IntTensor :=
  (a.map fun p => (p.map List.toArray).toArray).toArray

def addPlane (a b : Plane) : Plane :=
  a.zipWith (fun x y => x.zipWith Int.add y) b

def scalePlane (n : ℤ) (a : Plane) : Plane :=
  a.map (fun x => x.map (Int.mul n))

def nextLevel (a : Tensor) : Tensor := a.zipWith addPlane (a.drop 1)

def rightDiagonal : ℕ → Tensor → Tensor → Tensor
  | 0, _, acc => acc
  | n + 1, a, acc => rightDiagonal n (nextLevel a) (a.getLastD [] :: acc)

def leftDiagonal : ℕ → Tensor → Tensor
  | 0, _ => []
  | n + 1, a => a.headD [] :: leftDiagonal n (nextLevel a)

def indexedList {α : Type*} (n : ℕ) (f : ℕ → α) : List α :=
  List.ofFn (fun i : Fin n => f i.val)

def planeOf (ny nz : ℕ) (f : ℕ → ℕ → ℤ) : Plane :=
  indexedList ny fun j => indexedList nz fun k => f j k

def planesOf (nx ny nz : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : Tensor :=
  indexedList nx fun i => planeOf ny nz (f i)

def outerSplit (n : ℕ) (right : Bool) (a : Tensor) : Tensor :=
  let diagonal := if right then rightDiagonal (n + 1) a [] else leftDiagonal (n + 1) a
  let weights := indexedList (n + 1) fun i => (2 : ℤ) ^ (if right then i else n - i)
  weights.zipWith scalePlane diagonal

private theorem map_prefix {α β : Type*} (n : ℕ) (f : ℕ → α) (g : α → β) :
    (indexedList n f).map g = indexedList n (fun i => g (f i)) := by
  simp only [indexedList, List.map_ofFn, Function.comp_def]

private theorem zip_prefix {α β γ : Type*} (comb : α → β → γ) (n m : ℕ)
    (a : ℕ → α) (b : ℕ → β) :
    (indexedList n a).zipWith comb (indexedList m b) = indexedList (min n m) (fun i => comb (a i) (b i)) := by
  induction n generalizing m a b with
  | zero => simp [indexedList]
  | succ n ih =>
    cases m with
    | zero => simp [indexedList]
    | succ m =>
      simp only [indexedList, Nat.succ_min_succ, List.ofFn_succ, List.zipWith_cons_cons,
        Fin.val_zero, Fin.val_succ]
      congr 1
      exact ih m (fun i => a (i + 1)) (fun i => b (i + 1))

private theorem prefix_drop {α : Type*} (n : ℕ) (a : ℕ → α) :
    (indexedList (n + 1) a).drop 1 = indexedList n (fun i => a (i + 1)) := by
  simp [indexedList]

private theorem prefix_head {α : Type*} (n : ℕ) (a : ℕ → α) (fallback : α) :
    (indexedList (n + 1) a).headD fallback = a 0 := by simp [indexedList]

private theorem prefix_last {α : Type*} (n : ℕ) (a : ℕ → α) (fallback : α) :
    (indexedList (n + 1) a).getLastD fallback = a n := by
  unfold indexedList
  rw [List.ofFn_succ_last, List.getLastD_concat]
  rfl

private theorem addPlane_eq (ny nz : ℕ) (a b : ℕ → ℕ → ℤ) :
    addPlane (planeOf ny nz a) (planeOf ny nz b) = planeOf ny nz (fun j k => a j k + b j k) := by
  simp only [addPlane, planeOf, zip_prefix, min_self]
  rfl

private theorem scalePlane_eq (c : ℤ) (ny nz : ℕ) (a : ℕ → ℕ → ℤ) :
    scalePlane c (planeOf ny nz a) = planeOf ny nz (fun j k => c * a j k) := by
  simp only [scalePlane, planeOf, map_prefix]
  rfl

private theorem nextLevel_eq (n ny nz : ℕ) (a : ℕ → ℕ → ℕ → ℤ) :
    nextLevel (planesOf (n + 1) ny nz a) = planesOf n ny nz (fun i j k => a i j k + a (i + 1) j k) := by
  unfold nextLevel planesOf
  rw [prefix_drop, zip_prefix, Nat.min_eq_right (Nat.le_succ n)]
  simp only [addPlane_eq]

private theorem halfSum_zero (a : ℕ → ℤ) (i : ℕ) : halfSum 0 a i = a i := by
  simp [halfSum, ← Nat.choose_eq_fast_choose]

private theorem halfSum_step (n : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    halfSum n (fun r => a r + a (r + 1)) i = halfSum (n + 1) a i :=
  CheckCore.halfSum_add_shift n a i

private theorem rightDiagonal_eq (n ny nz : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (acc : Tensor) :
    rightDiagonal (n + 1) (planesOf (n + 1) ny nz a) acc =
      planesOf (n + 1) ny nz (fun i j k => halfSum (n - i) (fun r => a r j k) i) ++ acc := by
  induction n generalizing a acc with
  | zero => simp [rightDiagonal, planesOf, indexedList, halfSum_zero]
  | succ n ih =>
    rw [rightDiagonal, nextLevel_eq, show (planesOf (n + 1 + 1) ny nz a).getLastD [] =
        planeOf ny nz (a (n + 1)) by exact prefix_last _ _ _]
    rw [ih]
    unfold planesOf indexedList
    conv_rhs => lhs; rw [List.ofFn_succ_last]
    simp only [List.append_assoc, List.singleton_append, Fin.val_last, Nat.sub_self, halfSum_zero]
    congr 2
    funext i
    apply congrArg (planeOf ny nz)
    funext j k
    rw [halfSum_step, Fin.val_castSucc]
    congr 1
    have hi := i.isLt
    omega

private theorem leftDiagonal_eq (n ny nz : ℕ) (a : ℕ → ℕ → ℕ → ℤ) :
    leftDiagonal (n + 1) (planesOf (n + 1) ny nz a) =
      planesOf (n + 1) ny nz (fun i j k => halfSum i (fun r => a r j k) 0) := by
  induction n generalizing a with
  | zero => simp [leftDiagonal, planesOf, indexedList, halfSum_zero]
  | succ n ih =>
    rw [leftDiagonal, nextLevel_eq, show (planesOf (n + 1 + 1) ny nz a).headD [] =
        planeOf ny nz (a 0) by exact prefix_head _ _ _, ih]
    unfold planesOf indexedList
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.val_zero, halfSum_zero, Fin.val_succ]
    congr 2
    funext i
    apply congrArg (planeOf ny nz)
    funext j k
    rw [halfSum_step]

theorem outerSplit_eq (n ny nz : ℕ) (right : Bool) (a : ℕ → ℕ → ℕ → ℤ) :
    outerSplit n right (planesOf (n + 1) ny nz a) =
      planesOf (n + 1) ny nz (fun i j k => if right then rightHalf n (fun r => a r j k) i
        else leftHalf n (fun r => a r j k) i) := by
  cases right
  · simp only [outerSplit, Bool.false_eq_true, ↓reduceIte, leftDiagonal_eq]
    simp only [planesOf, zip_prefix, min_self, scalePlane_eq, leftHalf]
  · simp only [outerSplit, ↓reduceIte, rightDiagonal_eq, List.append_nil]
    simp only [planesOf, zip_prefix, min_self, scalePlane_eq, rightHalf]

end FastOuterSupport

namespace CheckCore

abbrev Planes := List (List (List ℤ))
abbrev OuterSplit := ℕ → Bool → Planes → Planes

def axisPlanes (nx ny nz : ℕ) (a : ℕ → ℕ → ℕ → ℤ) : Planes :=
  List.ofFn fun i : Fin nx => List.ofFn fun j : Fin ny => List.ofFn fun k : Fin nz => a i j k

def planeCoefficient (a : Planes) (i j k : ℕ) : ℤ :=
  (((a[i]?).getD [])[j]?.getD [])[k]?.getD 0

def along (n : ℕ) (right : Bool) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  if right then rightHalf n a i else leftHalf n a i

def ModelsOuterSplit (outer : OuterSplit) : Prop :=
  ∀ (n ny nz : ℕ) (right : Bool) (a : ℕ → ℕ → ℕ → ℤ),
    outer n right (axisPlanes (n + 1) ny nz a) =
      axisPlanes (n + 1) ny nz (fun i j k => along n right (fun r => a r j k) i)

def listTensor (d : Degrees) (a : IntTensor) : Planes :=
  axisPlanes (d.x + 1) (d.y + 1) (d.z + 1) (coefficient a)

def swapDegrees12 (d : Degrees) : Degrees := ⟨d.y, d.x, d.z⟩

def swapDegrees13 (d : Degrees) : Degrees := ⟨d.z, d.y, d.x⟩

theorem axisPlanes_congr (nx ny nz : ℕ) (a b : ℕ → ℕ → ℕ → ℤ)
    (h : ∀ i j k, i < nx → j < ny → k < nz → a i j k = b i j k) :
    axisPlanes nx ny nz a = axisPlanes nx ny nz b := by
  unfold axisPlanes
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  exact h i j k i.isLt j.isLt k.isLt

def checkPlanes (a : Planes) (p : ℤ → Bool) : Bool :=
  a.all fun rows => rows.all fun row => row.all p

theorem checkPlanes_eq (d : Degrees) (a : IntTensor) (p : ℤ → Bool) :
    checkPlanes (listTensor d a) p = checkCoefficients d a p := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkPlanes, listTensor, axisPlanes, checkCoefficients, List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi j hj k hk
    exact h _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩) _ (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩) _
      (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)
  · intro h x hx y hy z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
    exact h i i.isLt j j.isLt k k.isLt

/-- Transpose a rectangular list of rows one column at a time. -/
def transposeRows {α : Type*} (fallback : α) : ℕ → List (List α) → List (List α)
  | 0, _ => []
  | n + 1, rows => rows.map (fun row => row.headD fallback) :: transposeRows fallback n (rows.map List.tail)

theorem transposeRows_ofFn {α : Type*} (fallback : α) (nr nc : ℕ) (f : ℕ → ℕ → α) :
    transposeRows fallback nc (List.ofFn fun i : Fin nr => List.ofFn fun j : Fin nc => f i j) =
      List.ofFn fun j : Fin nc => List.ofFn fun i : Fin nr => f i j := by
  induction nc generalizing f with
  | zero => rfl
  | succ nc ih =>
    have hhead : (List.ofFn (fun i : Fin nr => List.ofFn fun j : Fin (nc + 1) => f i j)).map
        (fun row => row.headD fallback) = List.ofFn (fun i : Fin nr => f i 0) := by
      rw [List.map_ofFn]
      congr 1
      funext i
      change (List.ofFn (fun j : Fin (nc + 1) => f i j)).headD fallback = f i 0
      rw [List.ofFn_succ]
      rfl
    have htail : (List.ofFn (fun i : Fin nr => List.ofFn fun j : Fin (nc + 1) => f i j)).map
        List.tail = List.ofFn (fun i : Fin nr => List.ofFn fun j : Fin nc => f i (j + 1)) := by
      rw [List.map_ofFn]
      congr 1
      funext i
      change (List.ofFn (fun j : Fin (nc + 1) => f i j)).tail = _
      rw [List.ofFn_succ]
      rfl
    rw [transposeRows, hhead, htail, ih (fun i j => f i (j + 1)), List.ofFn_succ]
    rfl

def swap12Fast (d : Degrees) (a : Planes) : Planes := transposeRows [] (d.y + 1) a

def swap13Fast (d : Degrees) (a : Planes) : Planes :=
  (transposeRows [] (d.z + 1) (a.map (transposeRows 0 (d.z + 1)))).map (transposeRows 0 (d.y + 1))

theorem swap12Fast_axisPlanes (d : Degrees) (a : ℕ → ℕ → ℕ → ℤ) :
    swap12Fast d (axisPlanes (d.x + 1) (d.y + 1) (d.z + 1) a) =
      axisPlanes (d.y + 1) (d.x + 1) (d.z + 1) (fun j i k => a i j k) := by
  unfold swap12Fast axisPlanes
  exact transposeRows_ofFn [] (d.x + 1) (d.y + 1)
    (fun i j => List.ofFn fun k : Fin (d.z + 1) => a i j k)

theorem swap13Fast_axisPlanes (d : Degrees) (a : ℕ → ℕ → ℕ → ℤ) :
    swap13Fast d (axisPlanes (d.x + 1) (d.y + 1) (d.z + 1) a) =
      axisPlanes (d.z + 1) (d.y + 1) (d.x + 1) (fun k j i => a i j k) := by
  unfold swap13Fast axisPlanes
  have hinner : (List.ofFn (fun i : Fin (d.x + 1) => List.ofFn fun j : Fin (d.y + 1) =>
        List.ofFn fun k : Fin (d.z + 1) => a i j k)).map (transposeRows 0 (d.z + 1)) =
      List.ofFn (fun i : Fin (d.x + 1) => List.ofFn fun k : Fin (d.z + 1) =>
        List.ofFn fun j : Fin (d.y + 1) => a i j k) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact transposeRows_ofFn 0 (d.y + 1) (d.z + 1) (fun j k => a i j k)
  rw [hinner, transposeRows_ofFn [] (d.x + 1) (d.z + 1)
    (fun i k => List.ofFn fun j : Fin (d.y + 1) => a i j k), List.map_ofFn]
  congr 1
  funext k
  exact transposeRows_ofFn 0 (d.x + 1) (d.y + 1) (fun i j => a i j k)

def bisectTranspose (outer : OuterSplit) (d : Degrees) (a : Planes) (axis : Axis) (right : Bool) : Planes :=
  match axis with
  | .x => outer d.x right a
  | .y => swap12Fast (swapDegrees12 d) (outer d.y right (swap12Fast d a))
  | .z => swap13Fast (swapDegrees13 d) (outer d.z right (swap13Fast d a))

theorem bisectTranspose_eq (outer : OuterSplit) (sound : ModelsOuterSplit outer) (d : Degrees)
    (a : IntTensor) (axis : Axis) (right : Bool) :
    bisectTranspose outer d (listTensor d a) axis right = listTensor d (bisectCoefficients d a axis right) := by
  unfold ModelsOuterSplit at sound
  cases axis
  all_goals
    simp only [bisectTranspose, listTensor, swap12Fast_axisPlanes, swap13Fast_axisPlanes,
      swapDegrees12, swapDegrees13, sound]
    apply axisPlanes_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    rfl

def checkTransposeTree (outer : OuterSplit) (polyDegree gramDegree : Degrees) (b : Box)
    (poly gram : Planes) : SignTree → Bool
  | .polynomial => checkPlanes poly (fun z => decide (z ≤ 0))
  | .outsideGram => checkPlanes gram (fun z => decide (z < 0))
  | .outsideOrder => decide (b.y.upper < b.x.lower ∨ b.z.upper < b.y.lower)
  | .split axis left right =>
      checkTransposeTree outer polyDegree gramDegree (b.half axis false)
        (bisectTranspose outer polyDegree poly axis false) (bisectTranspose outer gramDegree gram axis false) left &&
      checkTransposeTree outer polyDegree gramDegree (b.half axis true)
        (bisectTranspose outer polyDegree poly axis true) (bisectTranspose outer gramDegree gram axis true) right

theorem checkTransposeTree_eq (outer : OuterSplit) (sound : ModelsOuterSplit outer) (polyDegree gramDegree : Degrees)
    (b : Box) (poly gram : IntTensor) (tree : SignTree) :
    checkTransposeTree outer polyDegree gramDegree b (listTensor polyDegree poly) (listTensor gramDegree gram) tree =
      checkTree polyDegree gramDegree b poly gram tree := by
  induction tree generalizing b poly gram with
  | polynomial | outsideGram => simp only [checkTransposeTree, checkTree, checkPlanes_eq]
  | outsideOrder => rfl
  | split axis left right ihLeft ihRight =>
    simp only [checkTransposeTree, checkTree, bisectTranspose_eq outer sound, ihLeft, ihRight]

end CheckCore

open CheckCore _root_.Bernstein FourDimCert

private theorem outer_models : ModelsOuterSplit FastOuterSupport.outerSplit := by
  intro n ny nz side a
  exact FastOuterSupport.outerSplit_eq n ny nz side a


set_option autoImplicit false

namespace FastOuterSupport

/-- Both boundary diagonals of the same de Casteljau triangle. -/
def bothDiagonals : ℕ → Tensor → Tensor × Tensor
  | 0, _ => ([], [])
  | n + 1, a =>
    let tail := bothDiagonals n (nextLevel a)
    (a.headD [] :: tail.1, tail.2 ++ [a.getLastD []])

theorem bothDiagonals_left (n : ℕ) (a : Tensor) : (bothDiagonals n a).1 = leftDiagonal n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [bothDiagonals, leftDiagonal, ih]

theorem bothDiagonals_right (n : ℕ) (a acc : Tensor) :
    (bothDiagonals n a).2 ++ acc = rightDiagonal n a acc := by
  induction n generalizing a acc with
  | zero => rfl
  | succ n ih =>
    change ((bothDiagonals n (nextLevel a)).2 ++ [a.getLastD []]) ++ acc =
      rightDiagonal n (nextLevel a) (a.getLastD [] :: acc)
    rw [List.append_assoc, List.singleton_append]
    exact ih _ _

def bothSplits (n : ℕ) (a : Tensor) : Tensor × Tensor :=
  let diagonals := bothDiagonals (n + 1) a
  let leftWeights := indexedList (n + 1) fun i => (2 : ℤ) ^ (n - i)
  let rightWeights := indexedList (n + 1) fun i => (2 : ℤ) ^ i
  (leftWeights.zipWith scalePlane diagonals.1, rightWeights.zipWith scalePlane diagonals.2)

theorem bothSplits_left (n : ℕ) (a : Tensor) : (bothSplits n a).1 = outerSplit n false a := by
  simp only [bothSplits, outerSplit, Bool.false_eq_true, ↓reduceIte, bothDiagonals_left]

theorem bothSplits_right (n : ℕ) (a : Tensor) : (bothSplits n a).2 = outerSplit n true a := by
  have h := bothDiagonals_right (n + 1) a []
  rw [List.append_nil] at h
  simp only [bothSplits, outerSplit, ↓reduceIte, h]

end FastOuterSupport

namespace CheckCore

def bisectPair (d : Degrees) (a : Planes) (axis : Axis) : Planes × Planes :=
  match axis with
  | .x => FastOuterSupport.bothSplits d.x a
  | .y =>
    let parts := FastOuterSupport.bothSplits d.y (swap12Fast d a)
    (swap12Fast (swapDegrees12 d) parts.1, swap12Fast (swapDegrees12 d) parts.2)
  | .z =>
    let parts := FastOuterSupport.bothSplits d.z (swap13Fast d a)
    (swap13Fast (swapDegrees13 d) parts.1, swap13Fast (swapDegrees13 d) parts.2)

theorem bisectPair_left (d : Degrees) (a : Planes) (axis : Axis) :
    (bisectPair d a axis).1 = bisectTranspose FastOuterSupport.outerSplit d a axis false := by
  cases axis <;> simp only [bisectPair, bisectTranspose, FastOuterSupport.bothSplits_left]

theorem bisectPair_right (d : Degrees) (a : Planes) (axis : Axis) :
    (bisectPair d a axis).2 = bisectTranspose FastOuterSupport.outerSplit d a axis true := by
  cases axis <;> simp only [bisectPair, bisectTranspose, FastOuterSupport.bothSplits_right]

def checkPairTree (polyDegree gramDegree : Degrees) (b : Box) (poly gram : Planes) : SignTree → Bool
  | .polynomial => checkPlanes poly (fun z => decide (z ≤ 0))
  | .outsideGram => checkPlanes gram (fun z => decide (z < 0))
  | .outsideOrder => decide (b.y.upper < b.x.lower ∨ b.z.upper < b.y.lower)
  | .split axis left right =>
      let polynomials := bisectPair polyDegree poly axis
      let grams := bisectPair gramDegree gram axis
      checkPairTree polyDegree gramDegree (b.half axis false) polynomials.1 grams.1 left &&
      checkPairTree polyDegree gramDegree (b.half axis true) polynomials.2 grams.2 right

theorem checkPairTree_eq (polyDegree gramDegree : Degrees) (b : Box) (poly gram : Planes) (tree : SignTree) :
    checkPairTree polyDegree gramDegree b poly gram tree =
      checkTransposeTree FastOuterSupport.outerSplit polyDegree gramDegree b poly gram tree := by
  induction tree generalizing b poly gram with
  | polynomial | outsideGram | outsideOrder => rfl
  | split axis left right ihLeft ihRight =>
    simp only [checkPairTree, checkTransposeTree, bisectPair_left, bisectPair_right, ihLeft, ihRight]

end CheckCore

namespace CheckCore

/-- The order leaves are justified by rational interval bounds. -/
def ValidOrderLeaves (b : Box) : SignTree → Prop
  | .outsideOrder => b.y.upper < b.x.lower ∨ b.z.upper < b.y.lower
  | .split axis left right => ValidOrderLeaves (b.half axis false) left ∧
      ValidOrderLeaves (b.half axis true) right
  | _ => True

/-- The arithmetic check after separately proving the rational order exclusions. -/
def checkIntegerTree (polyDegree gramDegree : Degrees) (poly gram : Planes) : SignTree → Bool
  | .polynomial => checkPlanes poly (fun z => decide (z ≤ 0))
  | .outsideGram => checkPlanes gram (fun z => decide (z < 0))
  | .outsideOrder => true
  | .split axis left right =>
      let polynomials := bisectPair polyDegree poly axis
      let grams := bisectPair gramDegree gram axis
      checkIntegerTree polyDegree gramDegree polynomials.1 grams.1 left &&
      checkIntegerTree polyDegree gramDegree polynomials.2 grams.2 right

theorem checkPairTree_eq_integer (polyDegree gramDegree : Degrees) (b : Box)
    (poly gram : Planes) (tree : SignTree) (ordered : ValidOrderLeaves b tree) :
    checkPairTree polyDegree gramDegree b poly gram tree =
      checkIntegerTree polyDegree gramDegree poly gram tree := by
  induction tree generalizing b poly gram with
  | polynomial | outsideGram => rfl
  | outsideOrder =>
    exact decide_eq_true ordered
  | split axis left right ihLeft ihRight =>
    simp only [ValidOrderLeaves] at ordered
    simp only [checkPairTree, checkIntegerTree, ihLeft _ _ _ ordered.1, ihRight _ _ _ ordered.2]

end CheckCore

namespace Checkpoint

/- Materialized from certTree at root_xR_yR_zR. The checkpoint's state equality
must follow from the checked prefix bisections. This file supplies literals only. -/
def box : Box := ⟨⟨-1/4, 1/2⟩, ⟨-1/4, 1/2⟩, ⟨-1/4, 1/2⟩⟩

private def polyPlane0 : Array (Array ℤ) := #[#[-1013086658335155443726258259623936, -1118436572581334606971302299303936, -1473981724230534015917750994599936, -2168133758665371466528684387598336, -3334538749135185886262320468852736, -5150918112180139336172801292763136, -7803191916021706436567943071399936, -11396358546408650104264610426126336, -15811669798052912902521585020174336, -20547951635664773897335401806299136, -24624021963382698861314922235559936, -26609772988846580091528793120833536, -24749389569901765890505374942887936, -17058319939311743207976543910363136, -1233108471812959892794793667854336],
      #[-1118436572581334606971302299303936, -1345636512243204599780391765671936, -1776348349067383594247927455809536, -2491976180563939222338621969268736, -3628288967888145489282755131867136, -5372375094997252840526054357467136, -7923656106207234719225293712654336, -11401343316822769641199201352155136, -15698786095159048227283475036635136, -20323471790148915225644308455489536, -24300538373514934504135127189159936, -26208277112939233417959612493070336, -24310006394402686740689526179495936, -16664842819255463795097670397198336, -1057388970536585372104337691508736],
      #[-1473981724230534015917750994599936, -1776348349067383594247927455809536, -2223633391196411360990281110388736, -2908112395467877688062387354075136, -3982788777468224179680211355303936, -5654145924223199567238692744462336, -8138927631109910813818240511246336, -11567891096189362521873201219239936, -15837541796816378150697573690638336, -20449170749258717142868846325006336, -24413615746843280006401129327886336, -26290784419600561824517133472628736, -24328880760117218447733982113038336, -16586421767697073071369663687950336, -877624131886513853414953541697536],
      #[-2168133758665371466528684387598336, -2491976180563939222338621969268736, -2908112395467877688062387354075136, -3531235474212982033936492827508736, -4538134532387312591649010494734336, -6156278830014982657889360660135936, -8617004949180284234718124741492736, -12056491986174793359646173100507136, -16365774798395427091351608215207936, -21029356522096344809568626630721536, -25031082671883664435212699236827136, -26896555380295232601984848768270336, -24837270137546391593483238518030336, -16879802398913149308262106777255936, -820864696179781467116103098433536],
      #[-3334538749135185886262320468852736, -3628288967888145489282755131867136, -3982788777468224179680211355303936, -4538134532387312591649010494734336, -5493263018037458137379435693735936, -7091652389420963886900012684148736, -9572436464879018265931244776718336, -13070055086290467340645096264564736, -17463628360857671871263728505716736, -22215553775471311909036595961921536, -26277926269432079658665305582862336, -28135997598760469753424022272475136, -25953795127064579873008638268276736, -17705165185326298082559744788135936, -1130999411921876223142465881767936],
      #[-5150918112180139336172801292763136, -5372375094997252840526054357467136, -5654145924223199567238692744462336, -6156278830014982657889360660135936, -7091652389420963886900012684148736, -8710563939410996252075633238081536, -11251562729965805684508982180315136, -14841292850979404360827788628852736, -19344176070373648513801025157595136, -24201075896698974229926497522548736, -28335185274281422670152281186369536, -30193996566429334575062915257204736, -27892116283951797698646699552014336, -19337832023631394263172261018075136, -2183832350249418479540577329217536],
      #[-7803191916021706436567943071399936, -7923656106207234719225293712654336, -8138927631109910813818240511246336, -8617004949180284234718124741492736, -9572436464879018265931244776718336, -11251562729965805684508982180315136, -13884737405043836092192874704142336, -17587642116962373870175651402612736, -22211875451325336184898455114612736, -27183307495228681065410080576372736, -31405792440135493520344352540327936, -33298448002250926087750147622567936, -30930614219497853993793998695694336, -22136749191584568544767041167425536, -4451012598611455328666082068135936],
      #[-11396358546408650104264610426126336, -11401343316822769641199201352155136, -11567891096189362521873201219239936, -12056491986174793359646173100507136, -13070055086290467340645096264564736, -14841292850979404360827788628852736, -17587642116962373870175651402612736, -21414899834745594519004842070900736, -26168816641837333114424191914868736, -31272202591095657987573787274510336, -35624200442415679819808429871988736, -37628998173417881401168570861223936, -35317156166537841577266748363636736, -26440869537308122089129378773467136, -8381979337578708962371773698932736],
      #[-15811669798052912902521585020174336, -15698786095159048227283475036635136, -15837541796816378150697573690638336, -16365774798395427091351608215207936, -17463628360857671871263728505716736, -19344176070373648513801025157595136, -22211875451325336184898455114612736, -26168816641837333114424191914868736, -31066797644626669747576627565428736, -36341568841836024968803856087515136, -40904690557301189188266764886081536, -43159063697156886506045239445159936, -41100097301423771952072421944590336, -32382621846609883248193784917262336, -14191150408315449490585802648846336],
      #[-20547951635664773897335401806299136, -20323471790148915225644308455489536, -20449170749258717142868846325006336, -21029356522096344809568626630721536, -22215553775471311909036595961921536, -24201075896698974229926497522548736, -27183307495228681065410080576372736, -31272202591095657987573787274510336, -36341568841836024968803856087515136, -41858019335379274414514384075227136, -46761574571218611619103186339495936, -49462513499612828582198670352449536, -47914976290312085905046377947201536, -39645966509690440935295668281409536, -21575893654123583280285036666945536],
      #[-24624021963382698861314922235559936, -24300538373514934504135127189159936, -24413615746843280006401129327886336, -25031082671883664435212699236827136, -26277926269432079658665305582862336, -28335185274281422670152281186369536, -31405792440135493520344352540327936, -35624200442415679819808429871988736, -40904690557301189188266764886081536, -46761574571218611619103186339495936, -52173601469782671675253419709300736, -55555496702643298857794876563521536, -54795465622432848271336734338318336, -47235637703397767158722947748724736, -29429921414254625829398854642958336],
      #[-26609772988846580091528793120833536, -26208277112939233417959612493070336, -26290784419600561824517133472628736, -26896555380295232601984848768270336, -28135997598760469753424022272475136, -30193996566429334575062915257204736, -33298448002250926087750147622567936, -37628998173417881401168570861223936, -43159063697156886506045239445159936, -49462513499612828582198670352449536, -55555496702643298857794876563521536, -59834516456793423480362039704027136, -60067753540459703642899122105614336, -53314788552642009656825539079438336, -35607364795638496615357033780084736],
      #[-24749389569901765890505374942887936, -24310006394402686740689526179495936, -24328880760117218447733982113038336, -24837270137546391593483238518030336, -25953795127064579873008638268276736, -27892116283951797698646699552014336, -30930614219497853993793998695694336, -35317156166537841577266748363636736, -41100097301423771952072421944590336, -47914976290312085905046377947201536, -54795465622432848271336734338318336, -60067753540459703642899122105614336, -61283438179838373582948382420238336, -55064159536321939356726092298715136, -36688688149916777140780825246171136],
      #[-17058319939311743207976543910363136, -16664842819255463795097670397198336, -16586421767697073071369663687950336, -16879802398913149308262106777255936, -17705165185326298082559744788135936, -19337832023631394263172261018075136, -22136749191584568544767041167425536, -26440869537308122089129378773467136, -32382621846609883248193784917262336, -39645966509690440935295668281409536, -47235637703397767158722947748724736, -53314788552642009656825539079438336, -55064159536321939356726092298715136, -48434035410505000827087176949825536, -27617749190558536847228133951143936],
      #[-1233108471812959892794793667854336, -1057388970536585372104337691508736, -877624131886513853414953541697536, -820864696179781467116103098433536, -1130999411921876223142465881767936, -2183832350249418479540577329217536, -4451012598611455328666082068135936, -8381979337578708962371773698932736, -14191150408315449490585802648846336, -21575893654123583280285036666945536, -29429921414254625829398854642958336, -35607364795638496615357033780084736, -36688688149916777140780825246171136, -27617749190558536847228133951143936, -1036803453792454519741739681447936]]

private def polyPlane1 : Array (Array ℤ) := #[#[-1118436572581334606971302299303936, -1345636512243204599780391765671936, -1776348349067383594247927455809536, -2491976180563939222338621969268736, -3628288967888145489282755131867136, -5372375094997252840526054357467136, -7923656106207234719225293712654336, -11401343316822769641199201352155136, -15698786095159048227283475036635136, -20323471790148915225644308455489536, -24300538373514934504135127189159936, -26208277112939233417959612493070336, -24310006394402686740689526179495936, -16664842819255463795097670397198336, -1057388970536585372104337691508736],
      #[-1345636512243204599780391765671936, -1544769959235465137431778988916736, -1852830560021032041437859242049536, -2359858610941902796876979042779136, -3221785895642556476120294475431936, -4654483674662416373048576558759936, -6890759543510385726601950906023936, -10083596584078875699441090833678336, -14156993337900075190537593118785536, -18644074305622132653116868616257536, -22591241771868998036907176058945536, -24597756002100941398826806711156736, -22956034659831468509026862640398336, -15776107299946817227618891895668736, -935154062829841379254665463463936],
      #[-1776348349067383594247927455809536, -1852830560021032041437859242049536, -1953610515278318952019703613095936, -2196050797361112933834027891163136, -2769563685277932393052353421377536, -3925061706593955225726319786459136, -5927372895368842746273419793268736, -8954474707358101085324297828827136, -12945465647519033702395814227214336, -17437504840737259251459681299726336, -21471050871475846985006772792590336, -23633347465502390307385587884097536, -22206007388588042870978785927233536, -15300690944463005057193528667406336, -824368723268571636079388247719936],
      #[-2491976180563939222338621969268736, -2359858610941902796876979042779136, -2196050797361112933834027891163136, -2154568936841423155823607793319936, -2461427411188314207371767039655936, -3399786511812643090424351619547136, -5258669141443383111314069138702336, -8229341159500156730945247836635136, -12251515141537693422993720618254336, -16849848499049265337524867024551936, -21040308000702231514963142179291136, -23376588983532089820524801096155136, -22102681344360139552010961825038336, -15295819409090321122269971439681536, -841546046496422169476060451700736],
      #[-3628288967888145489282755131867136, -3221785895642556476120294475431936, -2769563685277932393052353421377536, -2461427411188314207371767039655936, -2554127845054144209167273254977536, -3353523576348074925439753687924736, -5161169324916312010272489064103936, -8169362887291263018818652902260736, -12306748262036594385908477236084736, -17074883675300719522684127135399936, -21455284322540818892200616904359936, -23957065889832761350109480181825536, -22771218719920999819327341263323136, -15915687495552977816003355487502336, -1212924581598206295937508112859136],
      #[-5372375094997252840526054357467136, -4654483674662416373048576558759936, -3925061706593955225726319786459136, -3399786511812643090424351619547136, -3353523576348074925439753687924736, -4101189959193215604187609155239936, -5943961704016764276966704688398336, -9064500018571277067651298503950336, -13372936089380321140194516125351936, -18343665575162853762434538496065536, -22922104917239097942225043205390336, -25571177852615454636089738931470336, -24423204317184695313386268300148736, -17421008933868142107376574881857536, -2289559549482165736438851631579136],
      #[-7923656106207234719225293712654336, -6890759543510385726601950906023936, -5927372895368842746273419793268736, -5258669141443383111314069138702336, -5161169324916312010272489064103936, -5943961704016764276966704688398336, -7896136538761125288701786939457536, -11183461378695290126659805234855936, -15695386821070810565251276772212736, -20881783884761900049822870180724736, -25657915240016344769646417397415936, -28446758781586637358292666979188736, -27323705834526353536278647155982336, -20146801289327255459289327453863936, -4513186232028228487112289299726336],
      #[-11401343316822769641199201352155136, -10083596584078875699441090833678336, -8954474707358101085324297828827136, -8229341159500156730945247836635136, -8169362887291263018818652902260736, -9064500018571277067651298503950336, -11183461378695290126659805234855936, -14672713580435859312290400919617536, -19404696555057368334237948849422336, -24813709568168932450267080830222336, -29797032858748340836868579850715136, -32749466287182797987962536524251136, -31695370179910929536645238553051136, -24400438565640981343388572986638336, -8302928267075763645938742629236736],
      #[-15698786095159048227283475036635136, -14156993337900075190537593118785536, -12945465647519033702395814227214336, -12251515141537693422993720618254336, -12306748262036594385908477236084736, -13372936089380321140194516125351936, -15695386821070810565251276772212736, -19404696555057368334237948849422336, -24365819620477399414789373884891136, -30011710874676778588392865384103936, -35237893480144864917316003048718336, -38424921922452432513153836081217536, -37551613832019493743849365659713536, -30280069179930454464452997190516736, -13850988686969663808724674528935936],
      #[-20323471790148915225644308455489536, -18644074305622132653116868616257536, -17437504840737259251459681299726336, -16849848499049265337524867024551936, -17074883675300719522684127135399936, -18343665575162853762434538496065536, -20881783884761900049822870180724736, -24813709568168932450267080830222336, -30011710874676778588392865384103936, -35925129813562485290108722910068736, -41464911448819901030673313364443136, -45008894613800206264687250464833536, -44489276447436926496726912950337536, -37441808161122426399749677028212736, -20853772714258506240237994388750336],
      #[-24300538373514934504135127189159936, -22591241771868998036907176058945536, -21471050871475846985006772792590336, -21040308000702231514963142179291136, -21455284322540818892200616904359936, -22922104917239097942225043205390336, -25657915240016344769646417397415936, -29797032858748340836868579850715136, -35237893480144864917316003048718336, -41464911448819901030673313364443136, -47418475998440582415143482305806336, -51476920781594160016909002327719936, -51510208006750987759765797403099136, -44883213518091980306311439068430336, -28243992422924621973907260242395136],
      #[-26208277112939233417959612493070336, -24597756002100941398826806711156736, -23633347465502390307385587884097536, -23376588983532089820524801096155136, -23957065889832761350109480181825536, -25571177852615454636089738931470336, -28446758781586637358292666979188736, -32749466287182797987962536524251136, -38424921922452432513153836081217536, -45008894613800206264687250464833536, -51476920781594160016909002327719936, -56195370899090097962672349916430336, -56931876039865998944745470805671936, -50801172971349755774261781894004736, -33979919620979170418666767527182336],
      #[-24310006394402686740689526179495936, -22956034659831468509026862640398336, -22206007388588042870978785927233536, -22102681344360139552010961825038336, -22771218719920999819327341263323136, -24423204317184695313386268300148736, -27323705834526353536278647155982336, -31695370179910929536645238553051136, -37551613832019493743849365659713536, -44489276447436926496726912950337536, -51510208006750987759765797403099136, -56931876039865998944745470805671936, -58342983272573077538652447032999936, -52478231043809328687099668684865536, -34843857111994020834315549053812736],
      #[-16664842819255463795097670397198336, -15776107299946817227618891895668736, -15300690944463005057193528667406336, -15295819409090321122269971439681536, -15915687495552977816003355487502336, -17421008933868142107376574881857536, -20146801289327255459289327453863936, -24400438565640981343388572986638336, -30280069179930454464452997190516736, -37441808161122426399749677028212736, -44883213518091980306311439068430336, -50801172971349755774261781894004736, -52478231043809328687099668684865536, -46069531513560854398268316619636736, -26120043500532705485170131322535936],
      #[-1057388970536585372104337691508736, -935154062829841379254665463463936, -824368723268571636079388247719936, -841546046496422169476060451700736, -1212924581598206295937508112859136, -2289559549482165736438851631579136, -4513186232028228487112289299726336, -8302928267075763645938742629236736, -13850988686969663808724674528935936, -20853772714258506240237994388750336, -28243992422924621973907260242395136, -33979919620979170418666767527182336, -34843857111994020834315549053812736, -26120043500532705485170131322535936, -979699975398332233628913904910336]]

private def polyPlane2 : Array (Array ℤ) := #[#[-1473981724230534015917750994599936, -1776348349067383594247927455809536, -2223633391196411360990281110388736, -2908112395467877688062387354075136, -3982788777468224179680211355303936, -5654145924223199567238692744462336, -8138927631109910813818240511246336, -11567891096189362521873201219239936, -15837541796816378150697573690638336, -20449170749258717142868846325006336, -24413615746843280006401129327886336, -26290784419600561824517133472628736, -24328880760117218447733982113038336, -16586421767697073071369663687950336, -877624131886513853414953541697536],
      #[-1776348349067383594247927455809536, -1852830560021032041437859242049536, -1953610515278318952019703613095936, -2196050797361112933834027891163136, -2769563685277932393052353421377536, -3925061706593955225726319786459136, -5927372895368842746273419793268736, -8954474707358101085324297828827136, -12945465647519033702395814227214336, -17437504840737259251459681299726336, -21471050871475846985006772792590336, -23633347465502390307385587884097536, -22206007388588042870978785927233536, -15300690944463005057193528667406336, -824368723268571636079388247719936],
      #[-2223633391196411360990281110388736, -1953610515278318952019703613095936, -1625034047650328459991300844814336, -1394367948822080473571097980174336, -1494819584995360085140533973876736, -2221328634010610362210230978215936, -3878516989052078528622400095911936, -6676014138045622154613349507137536, -10573637600328533067846771053428736, -15117219178045657290134084372135936, -19344968874512167252088413786996736, -21834884579236610963137152507969536, -20859619421036566597103503787687936, -14533363698069694401979209205415936, -792791562558600794348695832231936],
      #[-2908112395467877688062387354075136, -2196050797361112933834027891163136, -1394367948822080473571097980174336, -702423997864348023998730978983936, -394564964513693171495427884711936, -801135043643190493612832284737536, -2253017480814157108960820342030336, -4974359214428062513862599126286336, -8926199581139838977223716646158336, -13642034557357949357664489948839936, -18135449104442647154495653765185536, -20950566432667132029295411526107136, -20321966800745007817631505670209536, -14328873475117913498883744686145536, -885896742152820543960445916020736],
      #[-3982788777468224179680211355303936, -2769563685277932393052353421377536, -1494819584995360085140533973876736, -394564964513693171495427884711936, 226668381521654337189368943345664, 17493414413533418481791757451264, -1363030587127483251472189028827136, -4137055934958756935129709135527936, -8251221980755757205678704228827136, -13212517354251082034166666453057536, -17996799332962728519215270001115136, -21100656933365287612084051389710336, -20703208115196439972631765200142336, -14822566497981593540135856568795136, -1309206257815126354768513294401536],
      #[-5654145924223199567238692744462336, -3925061706593955225726319786459136, -2221328634010610362210230978215936, -801135043643190493612832284737536, 17493414413533418481791757451264, -120516785562962947604204786548736, -1549802122099131631585272252071936, -4476616908650939880158893583630336, -8822728374800447868487632825614336, -14061763516519874348354441981198336, -19127720380285725864659160437620736, -22465972693278833607102520503566336, -22193000553644845746689407698599936, -16249224902180186555094944958119936, -2386816765764116556774991500148736],
      #[-8138927631109910813818240511246336, -5927372895368842746273419793268736, -3878516989052078528622400095911936, -2253017480814157108960820342030336, -1363030587127483251472189028827136, -1549802122099131631585272252071936, -3127505979407406572182670604763136, -6276915538683180641257003088347136, -10890558492306365744450326218407936, -16409316764462790938518019517710336, -21729534289092839139288664701403136, -25250311660816463322869825206747136, -25026570474657906601635067813953536, -18911615177783914004939388628238336, -4530413525424846746348227276046336],
      #[-11567891096189362521873201219239936, -8954474707358101085324297828827136, -6676014138045622154613349507137536, -4974359214428062513862599126286336, -4137055934958756935129709135527936, -4476616908650939880158893583630336, -6276915538683180641257003088347136, -9689352241952020221799071834177536, -14579506098841608669907045723406336, -20363296503355062171451013816385536, -25910780478538337156052561308942336, -29586327569580687094948241642356736, -29389818028714471452356600435572736, -23081655013427549700404004452827136, -8131874788457116259502550402727936],
      #[-15837541796816378150697573690638336, -12945465647519033702395814227214336, -10573637600328533067846771053428736, -8926199581139838977223716646158336, -8251221980755757205678704228827136, -8822728374800447868487632825614336, -10890558492306365744450326218407936, -14579506098841608669907045723406336, -19737233563689983458772066748071936, -25768776056471019396590552100110336, -31534549413373237304155251132071936, -35379391960627250591397933152731136, -35256074384583978505055898630619136, -28824856745153715222025732238606336, -13368164998317421392154483371278336],
      #[-20449170749258717142868846325006336, -17437504840737259251459681299726336, -15117219178045657290134084372135936, -13642034557357949357664489948839936, -13212517354251082034166666453057536, -14061763516519874348354441981198336, -16409316764462790938518019517710336, -20363296503355062171451013816385536, -25768776056471019396590552100110336, -32038763002892434105240383742017536, -38043234499125727712277240202919936, -42122296711004187102919065847463936, -42185441284090024869919175355662336, -35777016788181586614962213969985536, -19945526340486630639875818401038336],
      #[-24413615746843280006401129327886336, -21471050871475846985006772792590336, -19344968874512167252088413786996736, -18135449104442647154495653765185536, -17996799332962728519215270001115136, -19127720380285725864659160437620736, -21729534289092839139288664701403136, -25910780478538337156052561308942336, -31534549413373237304155251132071936, -38043234499125727712277240202919936, -44334484009062655984900331049844736, -48752751096109677058568311103553536, -49156743744646356507699361806811136, -42941221524482989077978232584667136, -26849079278281515177194245414977536],
      #[-26290784419600561824517133472628736, -23633347465502390307385587884097536, -21834884579236610963137152507969536, -20950566432667132029295411526107136, -21100656933365287612084051389710336, -22465972693278833607102520503566336, -25250311660816463322869825206747136, -29586327569580687094948241642356736, -35379391960627250591397933152731136, -42122296711004187102919065847463936, -48752751096109677058568311103553536, -53616243660861156433115003104526336, -54492742976406819494887654619611136, -48563856366501124791373354747559936, -32154558956621536221670593932558336],
      #[-24328880760117218447733982113038336, -22206007388588042870978785927233536, -20859619421036566597103503787687936, -20321966800745007817631505670209536, -20703208115196439972631765200142336, -22193000553644845746689407698599936, -25026570474657906601635067813953536, -29389818028714471452356600435572736, -35256074384583978505055898630619136, -42185441284090024869919175355662336, -49156743744646356507699361806811136, -54492742976406819494887654619611136, -55835160382609517374936679224180736, -50044208519085882811409557184577536, -32854818157860994710767186934235136],
      #[-16586421767697073071369663687950336, -15300690944463005057193528667406336, -14533363698069694401979209205415936, -14328873475117913498883744686145536, -14822566497981593540135856568795136, -16249224902180186555094944958119936, -18911615177783914004939388628238336, -23081655013427549700404004452827136, -28824856745153715222025732238606336, -35777016788181586614962213969985536, -42941221524482989077978232584667136, -48563856366501124791373354747559936, -50044208519085882811409557184577536, -43750398969110143407209436661415936, -24571872501187112167933625275252736],
      #[-877624131886513853414953541697536, -824368723268571636079388247719936, -792791562558600794348695832231936, -885896742152820543960445916020736, -1309206257815126354768513294401536, -2386816765764116556774991500148736, -4530413525424846746348227276046336, -8131874788457116259502550402727936, -13368164998317421392154483371278336, -19945526340486630639875818401038336, -26849079278281515177194245414977536, -32154558956621536221670593932558336, -32854818157860994710767186934235136, -24571872501187112167933625275252736, -982756846040234586174342809255936]]

private def polyPlane3 : Array (Array ℤ) := #[#[-2168133758665371466528684387598336, -2491976180563939222338621969268736, -2908112395467877688062387354075136, -3531235474212982033936492827508736, -4538134532387312591649010494734336, -6156278830014982657889360660135936, -8617004949180284234718124741492736, -12056491986174793359646173100507136, -16365774798395427091351608215207936, -21029356522096344809568626630721536, -25031082671883664435212699236827136, -26896555380295232601984848768270336, -24837270137546391593483238518030336, -16879802398913149308262106777255936, -820864696179781467116103098433536],
      #[-2491976180563939222338621969268736, -2359858610941902796876979042779136, -2196050797361112933834027891163136, -2154568936841423155823607793319936, -2461427411188314207371767039655936, -3399786511812643090424351619547136, -5258669141443383111314069138702336, -8229341159500156730945247836635136, -12251515141537693422993720618254336, -16849848499049265337524867024551936, -21040308000702231514963142179291136, -23376588983532089820524801096155136, -22102681344360139552010961825038336, -15295819409090321122269971439681536, -841546046496422169476060451700736],
      #[-2908112395467877688062387354075136, -2196050797361112933834027891163136, -1394367948822080473571097980174336, -702423997864348023998730978983936, -394564964513693171495427884711936, -801135043643190493612832284737536, -2253017480814157108960820342030336, -4974359214428062513862599126286336, -8926199581139838977223716646158336, -13642034557357949357664489948839936, -18135449104442647154495653765185536, -20950566432667132029295411526107136, -20321966800745007817631505670209536, -14328873475117913498883744686145536, -885896742152820543960445916020736],
      #[-3531235474212982033936492827508736, -2154568936841423155823607793319936, -702423997864348023998730978983936, 583948243443781535266433048510464, 1391356565648472921494482126372864, 1357162244988446109304851439550464, 127729373016772287915235332849664, -2532063036626276626896024592449536, -6581208164630182439143715725377536, -11538129913817374500688428674318336, -16389786131315176291901159229095936, -19645306055532286551031247154446336, -19501055320114280531154496007438336, -14002166854443080411990138694926336, -1043069289200966845713335069966336],
      #[-4538134532387312591649010494734336, -2461427411188314207371767039655936, -394564964513693171495427884711936, 1391356565648472921494482126372864, 2560346053105106948025805453656064, 2736268402313087465401688642289664, 1562751670037314668305333893464064, -1186583289753267441895358999822336, -5450469444962177621825394820775936, -10716126431499838224150266680180736, -15929490684347433795911554942631936, -19550470158874939349246954266689536, -19720054749476773999376576792231936, -14424258519978999113149200031809536, -1497363129227603063280149605646336],
      #[-6156278830014982657889360660135936, -3399786511812643090424351619547136, -801135043643190493612832284737536, 1357162244988446109304851439550464, 2736268402313087465401688642289664, 2966620387728651873300392458584064, 1707741747535663690327334651428864, -1242205572870402682242026581262336, -5789671389842598996711487922241536, -11382621700729375792737076731969536, -16921050741678505668345822797889536, -20811670311604979814379866854260736, -21133249791668504221330881785102336, -15797225296996685415941602946318336, -2545689666345618536789285625921536],
      #[-8617004949180284234718124741492736, -5258669141443383111314069138702336, -2253017480814157108960820342030336, 127729373016772287915235332849664, 1562751670037314668305333893464064, 1707741747535663690327334651428864, 253233096473364182308746862526464, -2967678791086408430485863384743936, -7824115004836788566251941486657536, -13724893616587733579540946313281536, -19528015380131540239560040446427136, -23592074460069063751958602591502336, -23935417720791042264970131182452736, -18387021114199393249189928722497536, -4570544973708971092106977986215936],
      #[-12056491986174793359646173100507136, -8229341159500156730945247836635136, -4974359214428062513862599126286336, -2532063036626276626896024592449536, -1186583289753267441895358999822336, -1242205572870402682242026581262336, -2967678791086408430485863384743936, -6491179745429637105276945994612736, -11646888051589021680469373024731136, -17812436673039514011879548792078336, -23815604448853883084711814691291136, -27979233243956017419842653138190336, -28269256151309579659940124044558336, -22428868182926324804807014309953536, -7939364155534016517174202399195136],
      #[-16365774798395427091351608215207936, -12251515141537693422993720618254336, -8926199581139838977223716646158336, -6581208164630182439143715725377536, -5450469444962177621825394820775936, -5789671389842598996711487922241536, -7824115004836788566251941486657536, -11646888051589021680469373024731136, -17067101346041379812187690065985536, -23446241297409438898263329746190336, -29599793443459159801688875373428736, -33831907985082635874617185676558336, -34066782124909056385139607534043136, -27958579022077708019063663504654336, -12819196444255459619773627064385536],
      #[-21029356522096344809568626630721536, -16849848499049265337524867024551936, -13642034557357949357664489948839936, -11538129913817374500688428674318336, -10716126431499838224150266680180736, -11382621700729375792737076731969536, -13724893616587733579540946313281536, -17812436673039514011879548792078336, -23446241297409438898263329746190336, -29992408724819598465712480883572736, -36275795006980631384157170104795136, -40599993997184049479832875602804736, -40855872955081624622368106989223936, -34599019422228218718673616959963136, -18933951288320060698580228595777536],
      #[-25031082671883664435212699236827136, -21040308000702231514963142179291136, -18135449104442647154495653765185536, -16389786131315176291901159229095936, -15929490684347433795911554942631936, -16921050741678505668345822797889536, -19528015380131540239560040446427136, -23815604448853883084711814691291136, -29599793443459159801688875373428736, -36275795006980631384157170104795136, -42699959578731224870714096312385536, -47189733959618910376310886404980736, -47602220364204799394893596968615936, -41370023537181802710623973420302336, -25330566780907309206879483132379136],
      #[-26896555380295232601984848768270336, -23376588983532089820524801096155136, -20950566432667132029295411526107136, -19645306055532286551031247154446336, -19550470158874939349246954266689536, -20811670311604979814379866854260736, -23592074460069063751958602591502336, -27979233243956017419842653138190336, -33831907985082635874617185676558336, -40599993997184049479832875602804736, -47189733959618910376310886404980736, -51937032345352919139911492106715136, -52647585695322915634950272750452736, -46580688538674221519857633917403136, -30211068027319544813515422864244736],
      #[-24837270137546391593483238518030336, -22102681344360139552010961825038336, -20321966800745007817631505670209536, -19501055320114280531154496007438336, -19720054749476773999376576792231936, -21133249791668504221330881785102336, -23935417720791042264970131182452736, -28269256151309579659940124044558336, -34066782124909056385139607534043136, -40855872955081624622368106989223936, -47602220364204799394893596968615936, -52647585695322915634950272750452736, -53701147782583215006962116865294336, -47758880071668349261699775763316736, -30783386850522709848416283300724736],
      #[-16879802398913149308262106777255936, -15295819409090321122269971439681536, -14328873475117913498883744686145536, -14002166854443080411990138694926336, -14424258519978999113149200031809536, -15797225296996685415941602946318336, -18387021114199393249189928722497536, -22428868182926324804807014309953536, -27958579022077708019063663504654336, -34599019422228218718673616959963136, -41370023537181802710623973420302336, -46580688538674221519857633917403136, -47758880071668349261699775763316736, -41490924755077711584332183697883136, -23001959241709380568457287131201536],
      #[-820864696179781467116103098433536, -841546046496422169476060451700736, -885896742152820543960445916020736, -1043069289200966845713335069966336, -1497363129227603063280149605646336, -2545689666345618536789285625921536, -4570544973708971092106977986215936, -7939364155534016517174202399195136, -12819196444255459619773627064385536, -18933951288320060698580228595777536, -25330566780907309206879483132379136, -30211068027319544813515422864244736, -30783386850522709848416283300724736, -23001959241709380568457287131201536, -1026610231711347631258132111425536]]

private def polyPlane4 : Array (Array ℤ) := #[#[-3334538749135185886262320468852736, -3628288967888145489282755131867136, -3982788777468224179680211355303936, -4538134532387312591649010494734336, -5493263018037458137379435693735936, -7091652389420963886900012684148736, -9572436464879018265931244776718336, -13070055086290467340645096264564736, -17463628360857671871263728505716736, -22215553775471311909036595961921536, -26277926269432079658665305582862336, -28135997598760469753424022272475136, -25953795127064579873008638268276736, -17705165185326298082559744788135936, -1130999411921876223142465881767936],
      #[-3628288967888145489282755131867136, -3221785895642556476120294475431936, -2769563685277932393052353421377536, -2461427411188314207371767039655936, -2554127845054144209167273254977536, -3353523576348074925439753687924736, -5161169324916312010272489064103936, -8169362887291263018818652902260736, -12306748262036594385908477236084736, -17074883675300719522684127135399936, -21455284322540818892200616904359936, -23957065889832761350109480181825536, -22771218719920999819327341263323136, -15915687495552977816003355487502336, -1212924581598206295937508112859136],
      #[-3982788777468224179680211355303936, -2769563685277932393052353421377536, -1494819584995360085140533973876736, -394564964513693171495427884711936, 226668381521654337189368943345664, 17493414413533418481791757451264, -1363030587127483251472189028827136, -4137055934958756935129709135527936, -8251221980755757205678704228827136, -13212517354251082034166666453057536, -17996799332962728519215270001115136, -21100656933365287612084051389710336, -20703208115196439972631765200142336, -14822566497981593540135856568795136, -1309206257815126354768513294401536],
      #[-4538134532387312591649010494734336, -2461427411188314207371767039655936, -394564964513693171495427884711936, 1391356565648472921494482126372864, 2560346053105106948025805453656064, 2736268402313087465401688642289664, 1562751670037314668305333893464064, -1186583289753267441895358999822336, -5450469444962177621825394820775936, -10716126431499838224150266680180736, -15929490684347433795911554942631936, -19550470158874939349246954266689536, -19720054749476773999376576792231936, -14424258519978999113149200031809536, -1497363129227603063280149605646336],
      #[-5493263018037458137379435693735936, -2554127845054144209167273254977536, 226668381521654337189368943345664, 2560346053105106948025805453656064, 4099946043000557549337100486180864, 4466978728395441087503007181963264, 3312446756552333637891891096715264, 427470096745011431595709629988864, -4099323184160936262491090909659136, -9718788160457316055641501923803136, -15332885133432814760237740259803136, -19351797644516481141786313842753536, -19863315297677630912893217077723136, -14799395280425064228497928419803136, -1942309741704107893502904092327936],
      #[-7091652389420963886900012684148736, -3353523576348074925439753687924736, 17493414413533418481791757451264, 2736268402313087465401688642289664, 4466978728395441087503007181963264, 4850395084285696601704275550142464, 3564579560775603222725870762328064, 434582135275437712302291564888064, -4411343286250258552329952858996736, -10379793333119632460144707566043136, -16324431294585786315244955223719936, -20602872307800251995172562834292736, -21244648813322268643578971565326336, -16114812489798923870638629963431936, -2915222148396841386424992410894336],
      #[-9572436464879018265931244776718336, -5161169324916312010272489064103936, -1363030587127483251472189028827136, 1562751670037314668305333893464064, 3312446756552333637891891096715264, 3564579560775603222725870762328064, 2039032060720390591818689375371264, -1395275725946323969657398452289536, -6565954339408758270933991147175936, -12836103184815949050743194633895936, -19015899805895483285855998507483136, -23416677629412009247150511684059136, -24013253486553900360083630389723136, -18598411224721908374851531871092736, -4770940992149265303362408793767936],
      #[-13070055086290467340645096264564736, -8169362887291263018818652902260736, -4137055934958756935129709135527936, -1186583289753267441895358999822336, 427470096745011431595709629988864, 434582135275437712302291564888064, -1395275725946323969657398452289536, -5146802685238737996243667974619136, -10607019515161870927765118790926336, -17104609294326670201667801826983936, -23419252098496894292861604369268736, -27829874053627808689780098320039936, -28266634955224465823155513286721536, -22449623665792850532902318832091136, -7854723771112795610340921794625536],
      #[-17463628360857671871263728505716736, -12306748262036594385908477236084736, -8251221980755757205678704228827136, -5450469444962177621825394820775936, -4099323184160936262491090909659136, -4411343286250258552329952858996736, -6565954339408758270933991147175936, -10607019515161870927765118790926336, -16292532052399835084331885617217536, -22933415577994500346955358468571136, -29298525794448318700998907538702336, -33653562312462144282615038382964736, -33897503208047170466847844242292736, -27678319891196796599341473842855936, -12327223142089839650743031416487936],
      #[-22215553775471311909036595961921536, -17074883675300719522684127135399936, -13212517354251082034166666453057536, -10716126431499838224150266680180736, -9718788160457316055641501923803136, -10379793333119632460144707566043136, -12836103184815949050743194633895936, -17104609294326670201667801826983936, -22933415577994500346955358468571136, -29638672652325197943405234656116736, -36002595934360941490572450999566336, -40298915096562491425714199683137536, -40407906294675035494392063680577536, -33901303594443068645844041477390336, -17934879291995281454078506236379136],
      #[-26277926269432079658665305582862336, -21455284322540818892200616904359936, -17996799332962728519215270001115136, -15929490684347433795911554942631936, -15332885133432814760237740259803136, -16324431294585786315244955223719936, -19015899805895483285855998507483136, -23419252098496894292861604369268736, -29298525794448318700998907538702336, -36002595934360941490572450999566336, -42352772330764898849608376973787136, -46649809590649475708710820759207936, -46760810152353780223574962167873536, -40164645689374703658523009835073536, -23792015502614597076267415252238336],
      #[-28135997598760469753424022272475136, -23957065889832761350109480181825536, -21100656933365287612084051389710336, -19550470158874939349246954266689536, -19351797644516481141786313842753536, -20602872307800251995172562834292736, -23416677629412009247150511684059136, -27829874053627808689780098320039936, -33653562312462144282615038382964736, -40298915096562491425714199683137536, -46649809590649475708710820759207936, -51045209638755157477343072759054336, -51329950106250626341634898957172736, -44850721013044563198327886746484736, -28231542281290050292002948525326336],
      #[-25953795127064579873008638268276736, -22771218719920999819327341263323136, -20703208115196439972631765200142336, -19720054749476773999376576792231936, -19863315297677630912893217077723136, -21244648813322268643578971565326336, -24013253486553900360083630389723136, -28266634955224465823155513286721536, -33897503208047170466847844242292736, -40407906294675035494392063680577536, -46760810152353780223574962167873536, -51329950106250626341634898957172736, -51904683402299317512477803792039936, -45624717138792111227425480912142336, -28677079231905122742546755785588736],
      #[-17705165185326298082559744788135936, -15915687495552977816003355487502336, -14822566497981593540135856568795136, -14424258519978999113149200031809536, -14799395280425064228497928419803136, -16114812489798923870638629963431936, -18598411224721908374851531871092736, -22449623665792850532902318832091136, -27678319891196796599341473842855936, -33901303594443068645844041477390336, -40164645689374703658523009835073536, -44850721013044563198327886746484736, -45624717138792111227425480912142336, -39293529319245321152871719172571136, -21407448847927796090721352690958336],
      #[-1130999411921876223142465881767936, -1212924581598206295937508112859136, -1309206257815126354768513294401536, -1497363129227603063280149605646336, -1942309741704107893502904092327936, -2915222148396841386424992410894336, -4770940992149265303362408793767936, -7854723771112795610340921794625536, -12327223142089839650743031416487936, -17934879291995281454078506236379136, -23792015502614597076267415252238336, -28231542281290050292002948525326336, -28677079231905122742546755785588736, -21407448847927796090721352690958336, -1041989678228926686702166014427136]]

private def polyPlane5 : Array (Array ℤ) := #[#[-5150918112180139336172801292763136, -5372375094997252840526054357467136, -5654145924223199567238692744462336, -6156278830014982657889360660135936, -7091652389420963886900012684148736, -8710563939410996252075633238081536, -11251562729965805684508982180315136, -14841292850979404360827788628852736, -19344176070373648513801025157595136, -24201075896698974229926497522548736, -28335185274281422670152281186369536, -30193996566429334575062915257204736, -27892116283951797698646699552014336, -19337832023631394263172261018075136, -2183832350249418479540577329217536],
      #[-5372375094997252840526054357467136, -4654483674662416373048576558759936, -3925061706593955225726319786459136, -3399786511812643090424351619547136, -3353523576348074925439753687924736, -4101189959193215604187609155239936, -5943961704016764276966704688398336, -9064500018571277067651298503950336, -13372936089380321140194516125351936, -18343665575162853762434538496065536, -22922104917239097942225043205390336, -25571177852615454636089738931470336, -24423204317184695313386268300148736, -17421008933868142107376574881857536, -2289559549482165736438851631579136],
      #[-5654145924223199567238692744462336, -3925061706593955225726319786459136, -2221328634010610362210230978215936, -801135043643190493612832284737536, 17493414413533418481791757451264, -120516785562962947604204786548736, -1549802122099131631585272252071936, -4476616908650939880158893583630336, -8822728374800447868487632825614336, -14061763516519874348354441981198336, -19127720380285725864659160437620736, -22465972693278833607102520503566336, -22193000553644845746689407698599936, -16249224902180186555094944958119936, -2386816765764116556774991500148736],
      #[-6156278830014982657889360660135936, -3399786511812643090424351619547136, -801135043643190493612832284737536, 1357162244988446109304851439550464, 2736268402313087465401688642289664, 2966620387728651873300392458584064, 1707741747535663690327334651428864, -1242205572870402682242026581262336, -5789671389842598996711487922241536, -11382621700729375792737076731969536, -16921050741678505668345822797889536, -20811670311604979814379866854260736, -21133249791668504221330881785102336, -15797225296996685415941602946318336, -2545689666345618536789285625921536],
      #[-7091652389420963886900012684148736, -3353523576348074925439753687924736, 17493414413533418481791757451264, 2736268402313087465401688642289664, 4466978728395441087503007181963264, 4850395084285696601704275550142464, 3564579560775603222725870762328064, 434582135275437712302291564888064, -4411343286250258552329952858996736, -10379793333119632460144707566043136, -16324431294585786315244955223719936, -20602872307800251995172562834292736, -21244648813322268643578971565326336, -16114812489798923870638629963431936, -2915222148396841386424992410894336],
      #[-8710563939410996252075633238081536, -4101189959193215604187609155239936, -120516785562962947604204786548736, 2966620387728651873300392458584064, 4850395084285696601704275550142464, 5203846596658826419528035010084864, 3743127784347496011154073074008064, 336087515194507761760830817828864, -4842933456490900400681465818382336, -11152525557620144603312538188251136, -17397385887147357097270558469390336, -21885395854804484253835097104449536, -22594654494266187726877621785460736, -17334665984651779469084476137537536, -3743373183227044241255287840833536],
      #[-11251562729965805684508982180315136, -5943961704016764276966704688398336, -1549802122099131631585272252071936, 1707741747535663690327334651428864, 3564579560775603222725870762328064, 3743127784347496011154073074008064, 2010943297403451352632645243633664, -1712838496872835750708797752999936, -7204732358152559447112811896897536, -13777581178728531815250823517044736, -20193566815335737131848332094734336, -24719053609652551615049882125991936, -25286668225848172414480504781275136, -19648164440932263067372150625140736, -5359114792618445591961656241422336],
      #[-14841292850979404360827788628852736, -9064500018571277067651298503950336, -4476616908650939880158893583630336, -1242205572870402682242026581262336, 434582135275437712302291564888064, 336087515194507761760830817828864, -1712838496872835750708797752999936, -5741354417906989503419228761358336, -11482217088957096364587654406209536, -18213285709470785758434042614644736, -24668887512578678312044238666203136, -29089607806259939851277306886619136, -29374970907053873596781904093249536, -23221623500373002859598296997953536, -8087125230428719487660657356046336],
      #[-19344176070373648513801025157595136, -13372936089380321140194516125351936, -8822728374800447868487632825614336, -5789671389842598996711487922241536, -4411343286250258552329952858996736, -4842933456490900400681465818382336, -7204732358152559447112811896897536, -11482217088957096364587654406209536, -17378055294444684691591806253531136, -24153661166258969737762833365467136, -30537038383748426682201878231515136, -34764261099052713674603970990964736, -34717847867581519532128530581159936, -28043428433183869073343578988609536, -12083596546261472082415213227278336],
      #[-24201075896698974229926497522548736, -18343665575162853762434538496065536, -14061763516519874348354441981198336, -11382621700729375792737076731969536, -10379793333119632460144707566043136, -11152525557620144603312538188251136, -13777581178728531815250823517044736, -18213285709470785758434042614644736, -24153661166258969737762833365467136, -30868819207425373276589993058369536, -37106887306998207802632145140187136, -41123357902737197975767051755585536, -40799654259186126972501986782478336, -33730851793889857490310404595777536, -17119986883878973186872161375092736],
      #[-28335185274281422670152281186369536, -22922104917239097942225043205390336, -19127720380285725864659160437620736, -16921050741678505668345822797889536, -16324431294585786315244955223719936, -17397385887147357097270558469390336, -20193566815335737131848332094734336, -24668887512578678312044238666203136, -30537038383748426682201878231515136, -37106887306998207802632145140187136, -43175367421712479614428935394164736, -47040071068290764740663052060327936, -46591672547223577942991891370868736, -39364447372309427901134312661057536, -22380648961817495434498116876763136],
      #[-30193996566429334575062915257204736, -25571177852615454636089738931470336, -22465972693278833607102520503566336, -20811670311604979814379866854260736, -20602872307800251995172562834292736, -21885395854804484253835097104449536, -24719053609652551615049882125991936, -29089607806259939851277306886619136, -34764261099052713674603970990964736, -41123357902737197975767051755585536, -47040071068290764740663052060327936, -50870464982708386699827556055515136, -50512229981778322549158054918619136, -43408527972550762028563725377601536, -26330882431118882097064065300955136],
      #[-27892116283951797698646699552014336, -24423204317184695313386268300148736, -22193000553644845746689407698599936, -21133249791668504221330881785102336, -21244648813322268643578971565326336, -22594654494266187726877621785460736, -25286668225848172414480504781275136, -29374970907053873596781904093249536, -34717847867581519532128530581159936, -40799654259186126972501986782478336, -46591672547223577942991891370868736, -50512229981778322549158054918619136, -50442447729497171969165533261070336, -43672138354642109235988205284622336, -26607861606830668366814543542747136],
      #[-19337832023631394263172261018075136, -17421008933868142107376574881857536, -16249224902180186555094944958119936, -15797225296996685415941602946318336, -16114812489798923870638629963431936, -17334665984651779469084476137537536, -19648164440932263067372150625140736, -23221623500373002859598296997953536, -28043428433183869073343578988609536, -33730851793889857490310404595777536, -39364447372309427901134312661057536, -43408527972550762028563725377601536, -43672138354642109235988205284622336, -37183079680802851786707175825473536, -19805035077317544371169086129831936],
      #[-2183832350249418479540577329217536, -2289559549482165736438851631579136, -2386816765764116556774991500148736, -2545689666345618536789285625921536, -2915222148396841386424992410894336, -3743373183227044241255287840833536, -5359114792618445591961656241422336, -8087125230428719487660657356046336, -12083596546261472082415213227278336, -17119986883878973186872161375092736, -22380648961817495434498116876763136, -26330882431118882097064065300955136, -26607861606830668366814543542747136, -19805035077317544371169086129831936, -978086964382571137641636152999936]]

private def polyPlane6 : Array (Array ℤ) := #[#[-7803191916021706436567943071399936, -7923656106207234719225293712654336, -8138927631109910813818240511246336, -8617004949180284234718124741492736, -9572436464879018265931244776718336, -11251562729965805684508982180315136, -13884737405043836092192874704142336, -17587642116962373870175651402612736, -22211875451325336184898455114612736, -27183307495228681065410080576372736, -31405792440135493520344352540327936, -33298448002250926087750147622567936, -30930614219497853993793998695694336, -22136749191584568544767041167425536, -4451012598611455328666082068135936],
      #[-7923656106207234719225293712654336, -6890759543510385726601950906023936, -5927372895368842746273419793268736, -5258669141443383111314069138702336, -5161169324916312010272489064103936, -5943961704016764276966704688398336, -7896136538761125288701786939457536, -11183461378695290126659805234855936, -15695386821070810565251276772212736, -20881783884761900049822870180724736, -25657915240016344769646417397415936, -28446758781586637358292666979188736, -27323705834526353536278647155982336, -20146801289327255459289327453863936, -4513186232028228487112289299726336],
      #[-8138927631109910813818240511246336, -5927372895368842746273419793268736, -3878516989052078528622400095911936, -2253017480814157108960820342030336, -1363030587127483251472189028827136, -1549802122099131631585272252071936, -3127505979407406572182670604763136, -6276915538683180641257003088347136, -10890558492306365744450326218407936, -16409316764462790938518019517710336, -21729534289092839139288664701403136, -25250311660816463322869825206747136, -25026570474657906601635067813953536, -18911615177783914004939388628238336, -4530413525424846746348227276046336],
      #[-8617004949180284234718124741492736, -5258669141443383111314069138702336, -2253017480814157108960820342030336, 127729373016772287915235332849664, 1562751670037314668305333893464064, 1707741747535663690327334651428864, 253233096473364182308746862526464, -2967678791086408430485863384743936, -7824115004836788566251941486657536, -13724893616587733579540946313281536, -19528015380131540239560040446427136, -23592074460069063751958602591502336, -23935417720791042264970131182452736, -18387021114199393249189928722497536, -4570544973708971092106977986215936],
      #[-9572436464879018265931244776718336, -5161169324916312010272489064103936, -1363030587127483251472189028827136, 1562751670037314668305333893464064, 3312446756552333637891891096715264, 3564579560775603222725870762328064, 2039032060720390591818689375371264, -1395275725946323969657398452289536, -6565954339408758270933991147175936, -12836103184815949050743194633895936, -19015899805895483285855998507483136, -23416677629412009247150511684059136, -24013253486553900360083630389723136, -18598411224721908374851531871092736, -4770940992149265303362408793767936],
      #[-11251562729965805684508982180315136, -5943961704016764276966704688398336, -1549802122099131631585272252071936, 1707741747535663690327334651428864, 3564579560775603222725870762328064, 3743127784347496011154073074008064, 2010943297403451352632645243633664, -1712838496872835750708797752999936, -7204732358152559447112811896897536, -13777581178728531815250823517044736, -20193566815335737131848332094734336, -24719053609652551615049882125991936, -25286668225848172414480504781275136, -19648164440932263067372150625140736, -5359114792618445591961656241422336],
      #[-13884737405043836092192874704142336, -7896136538761125288701786939457536, -3127505979407406572182670604763136, 253233096473364182308746862526464, 2039032060720390591818689375371264, 2010943297403451352632645243633664, -4782967839870019140004962369536, -4032489779693160435255415968628736, -9796613916637707026059341055655936, -16564028292252851621612014310260736, -23057459975362518018110331274919936, -27508833757503528549682186746331136, -27817294997930030268413263568961536, -21694810483758814483878386792923136, -6639739311815936365287579148353536],
      #[-17587642116962373870175651402612736, -11183461378695290126659805234855936, -6276915538683180641257003088347136, -2967678791086408430485863384743936, -1395275725946323969657398452289536, -1712838496872835750708797752999936, -4032489779693160435255415968628736, -8324170727077216824690427125825536, -14267798227800458282200815984705536, -21096946955179858834173980926017536, -27511352784004846125999518684020736, -31726150402738242832449140619739136, -31621661749500981905603105323483136, -24875696907744824491703372859047936, -8917822366472932300151707544846336],
      #[-22211875451325336184898455114612736, -15695386821070810565251276772212736, -10890558492306365744450326218407936, -7824115004836788566251941486657536, -6565954339408758270933991147175936, -7204732358152559447112811896897536, -9796613916637707026059341055655936, -14267798227800458282200815984705536, -20269491161646517216533622487515136, -27022308340507157292278477263732736, -33226193984413066439639425599143936, -37102556708603486671706514822004736, -36531227276926924436327439150350336, -29162988322280171277185272078401536, -12345919314187997329157424033038336],
      #[-27183307495228681065410080576372736, -20881783884761900049822870180724736, -16409316764462790938518019517710336, -13724893616587733579540946313281536, -12836103184815949050743194633895936, -13777581178728531815250823517044736, -16564028292252851621612014310260736, -21096946955179858834173980926017536, -27022308340507157292278477263732736, -33574672326235629389470799061057536, -39482384205033476011447473548558336, -42999088182634802396646209629454336, -42022701507578584766167116400295936, -34181138082284316018126018351988736, -16721563674416251733378717173415936],
      #[-31405792440135493520344352540327936, -25657915240016344769646417397415936, -21729534289092839139288664701403136, -19528015380131540239560040446427136, -19015899805895483285855998507483136, -20193566815335737131848332094734336, -23057459975362518018110331274919936, -27511352784004846125999518684020736, -33226193984413066439639425599143936, -39482384205033476011447473548558336, -45067436646070377674186322750734336, -48292590779804148667694428020801536, -47087851834072616431236977877057536, -39053073835613497260830213103681536, -21300197258921276482730142608654336],
      #[-33298448002250926087750147622567936, -28446758781586637358292666979188736, -25250311660816463322869825206747136, -23592074460069063751958602591502336, -23416677629412009247150511684059136, -24719053609652551615049882125991936, -27508833757503528549682186746331136, -31726150402738242832449140619739136, -37102556708603486671706514822004736, -42999088182634802396646209629454336, -48292590779804148667694428020801536, -51372056787383409790816169687515136, -50202613482645889505901700853006336, -42332954561918394067822475724455936, -24679497608452132390582006983950336],
      #[-30930614219497853993793998695694336, -27323705834526353536278647155982336, -25026570474657906601635067813953536, -23935417720791042264970131182452736, -24013253486553900360083630389723136, -25286668225848172414480504781275136, -27817294997930030268413263568961536, -31621661749500981905603105323483136, -36531227276926924436327439150350336, -42022701507578584766167116400295936, -47087851834072616431236977877057536, -50202613482645889505901700853006336, -49351225698634214271764365297319936, -41979260539417202785126979244916736, -24706904334146595431960224817217536],
      #[-22136749191584568544767041167425536, -20146801289327255459289327453863936, -18911615177783914004939388628238336, -18387021114199393249189928722497536, -18598411224721908374851531871092736, -19648164440932263067372150625140736, -21694810483758814483878386792923136, -24875696907744824491703372859047936, -29162988322280171277185272078401536, -34181138082284316018126018351988736, -39053073835613497260830213103681536, -42332954561918394067822475724455936, -41979260539417202785126979244916736, -35240122683439535726404723420430336, -18280290969552173023082118996033536],
      #[-4451012598611455328666082068135936, -4513186232028228487112289299726336, -4530413525424846746348227276046336, -4570544973708971092106977986215936, -4770940992149265303362408793767936, -5359114792618445591961656241422336, -6639739311815936365287579148353536, -8917822366472932300151707544846336, -12345919314187997329157424033038336, -16721563674416251733378717173415936, -21300197258921276482730142608654336, -24679497608452132390582006983950336, -24706904334146595431960224817217536, -18280290969552173023082118996033536, -869222208112089011817457161076736]]

private def polyPlane7 : Array (Array ℤ) := #[#[-11396358546408650104264610426126336, -11401343316822769641199201352155136, -11567891096189362521873201219239936, -12056491986174793359646173100507136, -13070055086290467340645096264564736, -14841292850979404360827788628852736, -17587642116962373870175651402612736, -21414899834745594519004842070900736, -26168816641837333114424191914868736, -31272202591095657987573787274510336, -35624200442415679819808429871988736, -37628998173417881401168570861223936, -35317156166537841577266748363636736, -26440869537308122089129378773467136, -8381979337578708962371773698932736],
      #[-11401343316822769641199201352155136, -10083596584078875699441090833678336, -8954474707358101085324297828827136, -8229341159500156730945247836635136, -8169362887291263018818652902260736, -9064500018571277067651298503950336, -11183461378695290126659805234855936, -14672713580435859312290400919617536, -19404696555057368334237948849422336, -24813709568168932450267080830222336, -29797032858748340836868579850715136, -32749466287182797987962536524251136, -31695370179910929536645238553051136, -24400438565640981343388572986638336, -8302928267075763645938742629236736],
      #[-11567891096189362521873201219239936, -8954474707358101085324297828827136, -6676014138045622154613349507137536, -4974359214428062513862599126286336, -4137055934958756935129709135527936, -4476616908650939880158893583630336, -6276915538683180641257003088347136, -9689352241952020221799071834177536, -14579506098841608669907045723406336, -20363296503355062171451013816385536, -25910780478538337156052561308942336, -29586327569580687094948241642356736, -29389818028714471452356600435572736, -23081655013427549700404004452827136, -8131874788457116259502550402727936],
      #[-12056491986174793359646173100507136, -8229341159500156730945247836635136, -4974359214428062513862599126286336, -2532063036626276626896024592449536, -1186583289753267441895358999822336, -1242205572870402682242026581262336, -2967678791086408430485863384743936, -6491179745429637105276945994612736, -11646888051589021680469373024731136, -17812436673039514011879548792078336, -23815604448853883084711814691291136, -27979233243956017419842653138190336, -28269256151309579659940124044558336, -22428868182926324804807014309953536, -7939364155534016517174202399195136],
      #[-13070055086290467340645096264564736, -8169362887291263018818652902260736, -4137055934958756935129709135527936, -1186583289753267441895358999822336, 427470096745011431595709629988864, 434582135275437712302291564888064, -1395275725946323969657398452289536, -5146802685238737996243667974619136, -10607019515161870927765118790926336, -17104609294326670201667801826983936, -23419252098496894292861604369268736, -27829874053627808689780098320039936, -28266634955224465823155513286721536, -22449623665792850532902318832091136, -7854723771112795610340921794625536],
      #[-14841292850979404360827788628852736, -9064500018571277067651298503950336, -4476616908650939880158893583630336, -1242205572870402682242026581262336, 434582135275437712302291564888064, 336087515194507761760830817828864, -1712838496872835750708797752999936, -5741354417906989503419228761358336, -11482217088957096364587654406209536, -18213285709470785758434042614644736, -24668887512578678312044238666203136, -29089607806259939851277306886619136, -29374970907053873596781904093249536, -23221623500373002859598296997953536, -8087125230428719487660657356046336],
      #[-17587642116962373870175651402612736, -11183461378695290126659805234855936, -6276915538683180641257003088347136, -2967678791086408430485863384743936, -1395275725946323969657398452289536, -1712838496872835750708797752999936, -4032489779693160435255415968628736, -8324170727077216824690427125825536, -14267798227800458282200815984705536, -21096946955179858834173980926017536, -27511352784004846125999518684020736, -31726150402738242832449140619739136, -31621661749500981905603105323483136, -24875696907744824491703372859047936, -8917822366472932300151707544846336],
      #[-21414899834745594519004842070900736, -14672713580435859312290400919617536, -9689352241952020221799071834177536, -6491179745429637105276945994612736, -5146802685238737996243667974619136, -5741354417906989503419228761358336, -8324170727077216824690427125825536, -12810739162814182677554551467278336, -18837869262220864861017044299022336, -25609342034199392756525514553819136, -31808398185977881023052758999105536, -35644040816477667166619833399771136, -34994032103334163447335649160462336, -27525608517774997035441391702900736, -10632432370514735279686078416551936],
      #[-26168816641837333114424191914868736, -19404696555057368334237948849422336, -14579506098841608669907045723406336, -11646888051589021680469373024731136, -10607019515161870927765118790926336, -11482217088957096364587654406209536, -14267798227800458282200815984705536, -18837869262220864861017044299022336, -24803775663307633781270056257191936, -31361261310228358943121323941953536, -37201484613271131293169933338279936, -40551655592728131179513774222606336, -39306961815676313440295447781441536, -31133596100101369879078099050561536, -13380192164766776732234402848833536],
      #[-31272202591095657987573787274510336, -24813709568168932450267080830222336, -20363296503355062171451013816385536, -17812436673039514011879548792078336, -17104609294326670201667801826983936, -18213285709470785758434042614644736, -21096946955179858834173980926017536, -25609342034199392756525514553819136, -31361261310228358943121323941953536, -37568410623094590460332301705281536, -42959072815902913945235101356916736, -45805859613322596034815468907790336, -44041760591919384229204456097447936, -35338840990827885564156434538561536, -16985433380015649419815851640487936],
      #[-35624200442415679819808429871988736, -29797032858748340836868579850715136, -25910780478538337156052561308942336, -23815604448853883084711814691291136, -23419252098496894292861604369268736, -24668887512578678312044238666203136, -27511352784004846125999518684020736, -31808398185977881023052758999105536, -37201484613271131293169933338279936, -42959072815902913945235101356916736, -47878415043625494567635568753115136, -50304480967096976880418612299431936, -48224553543342839310069036467879936, -39315175500504319366368648847425536, -20775620385826469552636763136065536],
      #[-37628998173417881401168570861223936, -32749466287182797987962536524251136, -29586327569580687094948241642356736, -27979233243956017419842653138190336, -27829874053627808689780098320039936, -29089607806259939851277306886619136, -31726150402738242832449140619739136, -35644040816477667166619833399771136, -40551655592728131179513774222606336, -45805859613322596034815468907790336, -50304480967096976880418612299431936, -52487414013664773762862582109044736, -50403058529968008760240100643700736, -41714947836416519232271631186395136, -23480912068383280038080097378369536],
      #[-35317156166537841577266748363636736, -31695370179910929536645238553051136, -29389818028714471452356600435572736, -28269256151309579659940124044558336, -28266634955224465823155513286721536, -29374970907053873596781904093249536, -31621661749500981905603105323483136, -34994032103334163447335649160462336, -39306961815676313440295447781441536, -44041760591919384229204456097447936, -48224553543342839310069036467879936, -50403058529968008760240100643700736, -48676539979919031842550539287003136, -40651868873951536000837269938241536, -23156111852765824415993255885275136],
      #[-26440869537308122089129378773467136, -24400438565640981343388572986638336, -23081655013427549700404004452827136, -22428868182926324804807014309953536, -22449623665792850532902318832091136, -23221623500373002859598296997953536, -24875696907744824491703372859047936, -27525608517774997035441391702900736, -31133596100101369879078099050561536, -35338840990827885564156434538561536, -39315175500504319366368648847425536, -41714947836416519232271631186395136, -40651868873951536000837269938241536, -33593810119192497287241489591566336, -16994015473853701358133628670836736],
      #[-8381979337578708962371773698932736, -8302928267075763645938742629236736, -8131874788457116259502550402727936, -7939364155534016517174202399195136, -7854723771112795610340921794625536, -8087125230428719487660657356046336, -8917822366472932300151707544846336, -10632432370514735279686078416551936, -13380192164766776732234402848833536, -16985433380015649419815851640487936, -20775620385826469552636763136065536, -23480912068383280038080097378369536, -23156111852765824415993255885275136, -16994015473853701358133628670836736, -856659269004532561469251713499136]]

private def polyPlane8 : Array (Array ℤ) := #[#[-15811669798052912902521585020174336, -15698786095159048227283475036635136, -15837541796816378150697573690638336, -16365774798395427091351608215207936, -17463628360857671871263728505716736, -19344176070373648513801025157595136, -22211875451325336184898455114612736, -26168816641837333114424191914868736, -31066797644626669747576627565428736, -36341568841836024968803856087515136, -40904690557301189188266764886081536, -43159063697156886506045239445159936, -41100097301423771952072421944590336, -32382621846609883248193784917262336, -14191150408315449490585802648846336],
      #[-15698786095159048227283475036635136, -14156993337900075190537593118785536, -12945465647519033702395814227214336, -12251515141537693422993720618254336, -12306748262036594385908477236084736, -13372936089380321140194516125351936, -15695386821070810565251276772212736, -19404696555057368334237948849422336, -24365819620477399414789373884891136, -30011710874676778588392865384103936, -35237893480144864917316003048718336, -38424921922452432513153836081217536, -37551613832019493743849365659713536, -30280069179930454464452997190516736, -13850988686969663808724674528935936],
      #[-15837541796816378150697573690638336, -12945465647519033702395814227214336, -10573637600328533067846771053428736, -8926199581139838977223716646158336, -8251221980755757205678704228827136, -8822728374800447868487632825614336, -10890558492306365744450326218407936, -14579506098841608669907045723406336, -19737233563689983458772066748071936, -25768776056471019396590552100110336, -31534549413373237304155251132071936, -35379391960627250591397933152731136, -35256074384583978505055898630619136, -28824856745153715222025732238606336, -13368164998317421392154483371278336],
      #[-16365774798395427091351608215207936, -12251515141537693422993720618254336, -8926199581139838977223716646158336, -6581208164630182439143715725377536, -5450469444962177621825394820775936, -5789671389842598996711487922241536, -7824115004836788566251941486657536, -11646888051589021680469373024731136, -17067101346041379812187690065985536, -23446241297409438898263329746190336, -29599793443459159801688875373428736, -33831907985082635874617185676558336, -34066782124909056385139607534043136, -27958579022077708019063663504654336, -12819196444255459619773627064385536],
      #[-17463628360857671871263728505716736, -12306748262036594385908477236084736, -8251221980755757205678704228827136, -5450469444962177621825394820775936, -4099323184160936262491090909659136, -4411343286250258552329952858996736, -6565954339408758270933991147175936, -10607019515161870927765118790926336, -16292532052399835084331885617217536, -22933415577994500346955358468571136, -29298525794448318700998907538702336, -33653562312462144282615038382964736, -33897503208047170466847844242292736, -27678319891196796599341473842855936, -12327223142089839650743031416487936],
      #[-19344176070373648513801025157595136, -13372936089380321140194516125351936, -8822728374800447868487632825614336, -5789671389842598996711487922241536, -4411343286250258552329952858996736, -4842933456490900400681465818382336, -7204732358152559447112811896897536, -11482217088957096364587654406209536, -17378055294444684691591806253531136, -24153661166258969737762833365467136, -30537038383748426682201878231515136, -34764261099052713674603970990964736, -34717847867581519532128530581159936, -28043428433183869073343578988609536, -12083596546261472082415213227278336],
      #[-22211875451325336184898455114612736, -15695386821070810565251276772212736, -10890558492306365744450326218407936, -7824115004836788566251941486657536, -6565954339408758270933991147175936, -7204732358152559447112811896897536, -9796613916637707026059341055655936, -14267798227800458282200815984705536, -20269491161646517216533622487515136, -27022308340507157292278477263732736, -33226193984413066439639425599143936, -37102556708603486671706514822004736, -36531227276926924436327439150350336, -29162988322280171277185272078401536, -12345919314187997329157424033038336],
      #[-26168816641837333114424191914868736, -19404696555057368334237948849422336, -14579506098841608669907045723406336, -11646888051589021680469373024731136, -10607019515161870927765118790926336, -11482217088957096364587654406209536, -14267798227800458282200815984705536, -18837869262220864861017044299022336, -24803775663307633781270056257191936, -31361261310228358943121323941953536, -37201484613271131293169933338279936, -40551655592728131179513774222606336, -39306961815676313440295447781441536, -31133596100101369879078099050561536, -13380192164766776732234402848833536],
      #[-31066797644626669747576627565428736, -24365819620477399414789373884891136, -19737233563689983458772066748071936, -17067101346041379812187690065985536, -16292532052399835084331885617217536, -17378055294444684691591806253531136, -20269491161646517216533622487515136, -24803775663307633781270056257191936, -30571265619108063633798525706305536, -36765358131477317738606087829979136, -42093360867898140110367661947355136, -44813165628701785054742396310388736, -42856181477653052263058475252187136, -33915128720013775156088484801806336, -15332788281729080823955476275265536],
      #[-36341568841836024968803856087515136, -30011710874676778588392865384103936, -25768776056471019396590552100110336, -23446241297409438898263329746190336, -22933415577994500346955358468571136, -24153661166258969737762833365467136, -27022308340507157292278477263732736, -31361261310228358943121323941953536, -36765358131477317738606087829979136, -42453858588891445680712019225870336, -47179535111300624457041440183156736, -49258458035338671952636535568859136, -46679470333204265210308408886951936, -37170491928109573956544232985460736, -18056286989910481761896347348238336],
      #[-40904690557301189188266764886081536, -35237893480144864917316003048718336, -31534549413373237304155251132071936, -29599793443459159801688875373428736, -29298525794448318700998907538702336, -30537038383748426682201878231515136, -33226193984413066439639425599143936, -37201484613271131293169933338279936, -42093360867898140110367661947355136, -47179535111300624457041440183156736, -51290062497970863841015279791374336, -52826620082422513339291655928283136, -49853308053056371681503630784987136, -40134442141596001310973818449166336, -20952299527288534896536210622119936],
      #[-43159063697156886506045239445159936, -38424921922452432513153836081217536, -35379391960627250591397933152731136, -33831907985082635874617185676558336, -33653562312462144282615038382964736, -34764261099052713674603970990964736, -37102556708603486671706514822004736, -40551655592728131179513774222606336, -44813165628701785054742396310388736, -49258458035338671952636535568859136, -52826620082422513339291655928283136, -54028591056615130078255392317505536, -51012977748507330783546128765812736, -41567190732866647579641770657447936, -22885035983092102860829210324238336],
      #[-41100097301423771952072421944590336, -37551613832019493743849365659713536, -35256074384583978505055898630619136, -34066782124909056385139607534043136, -33897503208047170466847844242292736, -34717847867581519532128530581159936, -36531227276926924436327439150350336, -39306961815676313440295447781441536, -42856181477653052263058475252187136, -46679470333204265210308408886951936, -49853308053056371681503630784987136, -51012977748507330783546128765812736, -48385513184468790561787613215195136, -39744403429261801807528881538727936, -22115266274025379353014693512871936],
      #[-32382621846609883248193784917262336, -30280069179930454464452997190516736, -28824856745153715222025732238606336, -27958579022077708019063663504654336, -27678319891196796599341473842855936, -28043428433183869073343578988609536, -29162988322280171277185272078401536, -31133596100101369879078099050561536, -33915128720013775156088484801806336, -37170491928109573956544232985460736, -40134442141596001310973818449166336, -41567190732866647579641770657447936, -39744403429261801807528881538727936, -32353352545915195406017791719899136, -16122473038040133232382530694414336],
      #[-14191150408315449490585802648846336, -13850988686969663808724674528935936, -13368164998317421392154483371278336, -12819196444255459619773627064385536, -12327223142089839650743031416487936, -12083596546261472082415213227278336, -12345919314187997329157424033038336, -13380192164766776732234402848833536, -15332788281729080823955476275265536, -18056286989910481761896347348238336, -20952299527288534896536210622119936, -22885035983092102860829210324238336, -22115266274025379353014693512871936, -16122473038040133232382530694414336, -1140487594045316499547797938241536]]

private def polyPlane9 : Array (Array ℤ) := #[#[-20547951635664773897335401806299136, -20323471790148915225644308455489536, -20449170749258717142868846325006336, -21029356522096344809568626630721536, -22215553775471311909036595961921536, -24201075896698974229926497522548736, -27183307495228681065410080576372736, -31272202591095657987573787274510336, -36341568841836024968803856087515136, -41858019335379274414514384075227136, -46761574571218611619103186339495936, -49462513499612828582198670352449536, -47914976290312085905046377947201536, -39645966509690440935295668281409536, -21575893654123583280285036666945536],
      #[-20323471790148915225644308455489536, -18644074305622132653116868616257536, -17437504840737259251459681299726336, -16849848499049265337524867024551936, -17074883675300719522684127135399936, -18343665575162853762434538496065536, -20881783884761900049822870180724736, -24813709568168932450267080830222336, -30011710874676778588392865384103936, -35925129813562485290108722910068736, -41464911448819901030673313364443136, -45008894613800206264687250464833536, -44489276447436926496726912950337536, -37441808161122426399749677028212736, -20853772714258506240237994388750336],
      #[-20449170749258717142868846325006336, -17437504840737259251459681299726336, -15117219178045657290134084372135936, -13642034557357949357664489948839936, -13212517354251082034166666453057536, -14061763516519874348354441981198336, -16409316764462790938518019517710336, -20363296503355062171451013816385536, -25768776056471019396590552100110336, -32038763002892434105240383742017536, -38043234499125727712277240202919936, -42122296711004187102919065847463936, -42185441284090024869919175355662336, -35777016788181586614962213969985536, -19945526340486630639875818401038336],
      #[-21029356522096344809568626630721536, -16849848499049265337524867024551936, -13642034557357949357664489948839936, -11538129913817374500688428674318336, -10716126431499838224150266680180736, -11382621700729375792737076731969536, -13724893616587733579540946313281536, -17812436673039514011879548792078336, -23446241297409438898263329746190336, -29992408724819598465712480883572736, -36275795006980631384157170104795136, -40599993997184049479832875602804736, -40855872955081624622368106989223936, -34599019422228218718673616959963136, -18933951288320060698580228595777536],
      #[-22215553775471311909036595961921536, -17074883675300719522684127135399936, -13212517354251082034166666453057536, -10716126431499838224150266680180736, -9718788160457316055641501923803136, -10379793333119632460144707566043136, -12836103184815949050743194633895936, -17104609294326670201667801826983936, -22933415577994500346955358468571136, -29638672652325197943405234656116736, -36002595934360941490572450999566336, -40298915096562491425714199683137536, -40407906294675035494392063680577536, -33901303594443068645844041477390336, -17934879291995281454078506236379136],
      #[-24201075896698974229926497522548736, -18343665575162853762434538496065536, -14061763516519874348354441981198336, -11382621700729375792737076731969536, -10379793333119632460144707566043136, -11152525557620144603312538188251136, -13777581178728531815250823517044736, -18213285709470785758434042614644736, -24153661166258969737762833365467136, -30868819207425373276589993058369536, -37106887306998207802632145140187136, -41123357902737197975767051755585536, -40799654259186126972501986782478336, -33730851793889857490310404595777536, -17119986883878973186872161375092736],
      #[-27183307495228681065410080576372736, -20881783884761900049822870180724736, -16409316764462790938518019517710336, -13724893616587733579540946313281536, -12836103184815949050743194633895936, -13777581178728531815250823517044736, -16564028292252851621612014310260736, -21096946955179858834173980926017536, -27022308340507157292278477263732736, -33574672326235629389470799061057536, -39482384205033476011447473548558336, -42999088182634802396646209629454336, -42022701507578584766167116400295936, -34181138082284316018126018351988736, -16721563674416251733378717173415936],
      #[-31272202591095657987573787274510336, -24813709568168932450267080830222336, -20363296503355062171451013816385536, -17812436673039514011879548792078336, -17104609294326670201667801826983936, -18213285709470785758434042614644736, -21096946955179858834173980926017536, -25609342034199392756525514553819136, -31361261310228358943121323941953536, -37568410623094590460332301705281536, -42959072815902913945235101356916736, -45805859613322596034815468907790336, -44041760591919384229204456097447936, -35338840990827885564156434538561536, -16985433380015649419815851640487936],
      #[-36341568841836024968803856087515136, -30011710874676778588392865384103936, -25768776056471019396590552100110336, -23446241297409438898263329746190336, -22933415577994500346955358468571136, -24153661166258969737762833365467136, -27022308340507157292278477263732736, -31361261310228358943121323941953536, -36765358131477317738606087829979136, -42453858588891445680712019225870336, -47179535111300624457041440183156736, -49258458035338671952636535568859136, -46679470333204265210308408886951936, -37170491928109573956544232985460736, -18056286989910481761896347348238336],
      #[-41858019335379274414514384075227136, -35925129813562485290108722910068736, -32038763002892434105240383742017536, -29992408724819598465712480883572736, -29638672652325197943405234656116736, -30868819207425373276589993058369536, -33574672326235629389470799061057536, -37568410623094590460332301705281536, -42453858588891445680712019225870336, -47481186634616384940620565431975936, -51456033885939401622363746689089536, -52764683882076108110698816194215936, -49472827133937913409842607330164736, -39373589503954375706261088408436736, -19817998638911165668007902693031936],
      #[-46761574571218611619103186339495936, -41464911448819901030673313364443136, -38043234499125727712277240202919936, -36275795006980631384157170104795136, -36002595934360941490572450999566336, -37106887306998207802632145140187136, -39482384205033476011447473548558336, -42959072815902913945235101356916736, -47179535111300624457041440183156736, -51456033885939401622363746689089536, -54677700990616264833474092582567936, -55327787839542873802430660671963136, -51566841073639631267546256675700736, -41255811268882743646495747013083136, -21750595847749132831082154385473536],
      #[-49462513499612828582198670352449536, -45008894613800206264687250464833536, -42122296711004187102919065847463936, -40599993997184049479832875602804736, -40298915096562491425714199683137536, -41123357902737197975767051755585536, -42999088182634802396646209629454336, -45805859613322596034815468907790336, -49258458035338671952636535568859136, -52764683882076108110698816194215936, -55327787839542873802430660671963136, -55551491038272411472210991551348736, -51701624880898549830985689319079936, -41696570616298867631804923391246336, -22856172040166250419535640197595136],
      #[-47914976290312085905046377947201536, -44489276447436926496726912950337536, -42185441284090024869919175355662336, -40855872955081624622368106989223936, -40407906294675035494392063680577536, -40799654259186126972501986782478336, -42022701507578584766167116400295936, -44041760591919384229204456097447936, -46679470333204265210308408886951936, -49472827133937913409842607330164736, -51566841073639631267546256675700736, -51701624880898549830985689319079936, -48245027677341136837367263957876736, -39141070396264219689739563340660736, -21601933047642364960450866090868736],
      #[-39645966509690440935295668281409536, -37441808161122426399749677028212736, -35777016788181586614962213969985536, -34599019422228218718673616959963136, -33901303594443068645844041477390336, -33730851793889857490310404595777536, -34181138082284316018126018351988736, -35338840990827885564156434538561536, -37170491928109573956544232985460736, -39373589503954375706261088408436736, -41255811268882743646495747013083136, -41696570616298867631804923391246336, -39141070396264219689739563340660736, -31495149797103288466070738762203136, -15746714320044048756577462372007936],
      #[-21575893654123583280285036666945536, -20853772714258506240237994388750336, -19945526340486630639875818401038336, -18933951288320060698580228595777536, -17934879291995281454078506236379136, -17119986883878973186872161375092736, -16721563674416251733378717173415936, -16985433380015649419815851640487936, -18056286989910481761896347348238336, -19817998638911165668007902693031936, -21750595847749132831082154385473536, -22856172040166250419535640197595136, -21601933047642364960450866090868736, -15746714320044048756577462372007936, -1874798829433251130571435106369536]]

private def polyPlane10 : Array (Array ℤ) := #[#[-24624021963382698861314922235559936, -24300538373514934504135127189159936, -24413615746843280006401129327886336, -25031082671883664435212699236827136, -26277926269432079658665305582862336, -28335185274281422670152281186369536, -31405792440135493520344352540327936, -35624200442415679819808429871988736, -40904690557301189188266764886081536, -46761574571218611619103186339495936, -52173601469782671675253419709300736, -55555496702643298857794876563521536, -54795465622432848271336734338318336, -47235637703397767158722947748724736, -29429921414254625829398854642958336],
      #[-24300538373514934504135127189159936, -22591241771868998036907176058945536, -21471050871475846985006772792590336, -21040308000702231514963142179291136, -21455284322540818892200616904359936, -22922104917239097942225043205390336, -25657915240016344769646417397415936, -29797032858748340836868579850715136, -35237893480144864917316003048718336, -41464911448819901030673313364443136, -47418475998440582415143482305806336, -51476920781594160016909002327719936, -51510208006750987759765797403099136, -44883213518091980306311439068430336, -28243992422924621973907260242395136],
      #[-24413615746843280006401129327886336, -21471050871475846985006772792590336, -19344968874512167252088413786996736, -18135449104442647154495653765185536, -17996799332962728519215270001115136, -19127720380285725864659160437620736, -21729534289092839139288664701403136, -25910780478538337156052561308942336, -31534549413373237304155251132071936, -38043234499125727712277240202919936, -44334484009062655984900331049844736, -48752751096109677058568311103553536, -49156743744646356507699361806811136, -42941221524482989077978232584667136, -26849079278281515177194245414977536],
      #[-25031082671883664435212699236827136, -21040308000702231514963142179291136, -18135449104442647154495653765185536, -16389786131315176291901159229095936, -15929490684347433795911554942631936, -16921050741678505668345822797889536, -19528015380131540239560040446427136, -23815604448853883084711814691291136, -29599793443459159801688875373428736, -36275795006980631384157170104795136, -42699959578731224870714096312385536, -47189733959618910376310886404980736, -47602220364204799394893596968615936, -41370023537181802710623973420302336, -25330566780907309206879483132379136],
      #[-26277926269432079658665305582862336, -21455284322540818892200616904359936, -17996799332962728519215270001115136, -15929490684347433795911554942631936, -15332885133432814760237740259803136, -16324431294585786315244955223719936, -19015899805895483285855998507483136, -23419252098496894292861604369268736, -29298525794448318700998907538702336, -36002595934360941490572450999566336, -42352772330764898849608376973787136, -46649809590649475708710820759207936, -46760810152353780223574962167873536, -40164645689374703658523009835073536, -23792015502614597076267415252238336],
      #[-28335185274281422670152281186369536, -22922104917239097942225043205390336, -19127720380285725864659160437620736, -16921050741678505668345822797889536, -16324431294585786315244955223719936, -17397385887147357097270558469390336, -20193566815335737131848332094734336, -24668887512578678312044238666203136, -30537038383748426682201878231515136, -37106887306998207802632145140187136, -43175367421712479614428935394164736, -47040071068290764740663052060327936, -46591672547223577942991891370868736, -39364447372309427901134312661057536, -22380648961817495434498116876763136],
      #[-31405792440135493520344352540327936, -25657915240016344769646417397415936, -21729534289092839139288664701403136, -19528015380131540239560040446427136, -19015899805895483285855998507483136, -20193566815335737131848332094734336, -23057459975362518018110331274919936, -27511352784004846125999518684020736, -33226193984413066439639425599143936, -39482384205033476011447473548558336, -45067436646070377674186322750734336, -48292590779804148667694428020801536, -47087851834072616431236977877057536, -39053073835613497260830213103681536, -21300197258921276482730142608654336],
      #[-35624200442415679819808429871988736, -29797032858748340836868579850715136, -25910780478538337156052561308942336, -23815604448853883084711814691291136, -23419252098496894292861604369268736, -24668887512578678312044238666203136, -27511352784004846125999518684020736, -31808398185977881023052758999105536, -37201484613271131293169933338279936, -42959072815902913945235101356916736, -47878415043625494567635568753115136, -50304480967096976880418612299431936, -48224553543342839310069036467879936, -39315175500504319366368648847425536, -20775620385826469552636763136065536],
      #[-40904690557301189188266764886081536, -35237893480144864917316003048718336, -31534549413373237304155251132071936, -29599793443459159801688875373428736, -29298525794448318700998907538702336, -30537038383748426682201878231515136, -33226193984413066439639425599143936, -37201484613271131293169933338279936, -42093360867898140110367661947355136, -47179535111300624457041440183156736, -51290062497970863841015279791374336, -52826620082422513339291655928283136, -49853308053056371681503630784987136, -40134442141596001310973818449166336, -20952299527288534896536210622119936],
      #[-46761574571218611619103186339495936, -41464911448819901030673313364443136, -38043234499125727712277240202919936, -36275795006980631384157170104795136, -36002595934360941490572450999566336, -37106887306998207802632145140187136, -39482384205033476011447473548558336, -42959072815902913945235101356916736, -47179535111300624457041440183156736, -51456033885939401622363746689089536, -54677700990616264833474092582567936, -55327787839542873802430660671963136, -51566841073639631267546256675700736, -41255811268882743646495747013083136, -21750595847749132831082154385473536],
      #[-52173601469782671675253419709300736, -47418475998440582415143482305806336, -44334484009062655984900331049844736, -42699959578731224870714096312385536, -42352772330764898849608376973787136, -43175367421712479614428935394164736, -45067436646070377674186322750734336, -47878415043625494567635568753115136, -51290062497970863841015279791374336, -54677700990616264833474092582567936, -57017779269902101261242726493454336, -56900052941378105016788257064615936, -52598571788047129381972668355444736, -42073811136264759302649562252967936, -22735777352041089323970924470337536],
      #[-55555496702643298857794876563521536, -51476920781594160016909002327719936, -48752751096109677058568311103553536, -47189733959618910376310886404980736, -46649809590649475708710820759207936, -47040071068290764740663052060327936, -48292590779804148667694428020801536, -50304480967096976880418612299431936, -52826620082422513339291655928283136, -55327787839542873802430660671963136, -56900052941378105016788257064615936, -56261873712617815408153999217524736, -51811275667510470588239213584449536, -41599615050435930445513659395342336, -23053930655822427538300380051931136],
      #[-54795465622432848271336734338318336, -51510208006750987759765797403099136, -49156743744646356507699361806811136, -47602220364204799394893596968615936, -46760810152353780223574962167873536, -46591672547223577942991891370868736, -47087851834072616431236977877057536, -48224553543342839310069036467879936, -49853308053056371681503630784987136, -51566841073639631267546256675700736, -52598571788047129381972668355444736, -51811275667510470588239213584449536, -47725352784976763680391479150247936, -38455287455691120072251368471003136, -21380378303333538632000754717556736],
      #[-47235637703397767158722947748724736, -44883213518091980306311439068430336, -42941221524482989077978232584667136, -41370023537181802710623973420302336, -40164645689374703658523009835073536, -39364447372309427901134312661057536, -39053073835613497260830213103681536, -39315175500504319366368648847425536, -40134442141596001310973818449166336, -41255811268882743646495747013083136, -42073811136264759302649562252967936, -41599615050435930445513659395342336, -38455287455691120072251368471003136, -30761847277601518587432558066139136, -15745267277462028558169631187009536],
      #[-29429921414254625829398854642958336, -28243992422924621973907260242395136, -26849079278281515177194245414977536, -25330566780907309206879483132379136, -23792015502614597076267415252238336, -22380648961817495434498116876763136, -21300197258921276482730142608654336, -20775620385826469552636763136065536, -20952299527288534896536210622119936, -21750595847749132831082154385473536, -22735777352041089323970924470337536, -23053930655822427538300380051931136, -21380378303333538632000754717556736, -15745267277462028558169631187009536, -3058487616055400563981219618881536]]

private def polyPlane11 : Array (Array ℤ) := #[#[-26609772988846580091528793120833536, -26208277112939233417959612493070336, -26290784419600561824517133472628736, -26896555380295232601984848768270336, -28135997598760469753424022272475136, -30193996566429334575062915257204736, -33298448002250926087750147622567936, -37628998173417881401168570861223936, -43159063697156886506045239445159936, -49462513499612828582198670352449536, -55555496702643298857794876563521536, -59834516456793423480362039704027136, -60067753540459703642899122105614336, -53314788552642009656825539079438336, -35607364795638496615357033780084736],
      #[-26208277112939233417959612493070336, -24597756002100941398826806711156736, -23633347465502390307385587884097536, -23376588983532089820524801096155136, -23957065889832761350109480181825536, -25571177852615454636089738931470336, -28446758781586637358292666979188736, -32749466287182797987962536524251136, -38424921922452432513153836081217536, -45008894613800206264687250464833536, -51476920781594160016909002327719936, -56195370899090097962672349916430336, -56931876039865998944745470805671936, -50801172971349755774261781894004736, -33979919620979170418666767527182336],
      #[-26290784419600561824517133472628736, -23633347465502390307385587884097536, -21834884579236610963137152507969536, -20950566432667132029295411526107136, -21100656933365287612084051389710336, -22465972693278833607102520503566336, -25250311660816463322869825206747136, -29586327569580687094948241642356736, -35379391960627250591397933152731136, -42122296711004187102919065847463936, -48752751096109677058568311103553536, -53616243660861156433115003104526336, -54492742976406819494887654619611136, -48563856366501124791373354747559936, -32154558956621536221670593932558336],
      #[-26896555380295232601984848768270336, -23376588983532089820524801096155136, -20950566432667132029295411526107136, -19645306055532286551031247154446336, -19550470158874939349246954266689536, -20811670311604979814379866854260736, -23592074460069063751958602591502336, -27979233243956017419842653138190336, -33831907985082635874617185676558336, -40599993997184049479832875602804736, -47189733959618910376310886404980736, -51937032345352919139911492106715136, -52647585695322915634950272750452736, -46580688538674221519857633917403136, -30211068027319544813515422864244736],
      #[-28135997598760469753424022272475136, -23957065889832761350109480181825536, -21100656933365287612084051389710336, -19550470158874939349246954266689536, -19351797644516481141786313842753536, -20602872307800251995172562834292736, -23416677629412009247150511684059136, -27829874053627808689780098320039936, -33653562312462144282615038382964736, -40298915096562491425714199683137536, -46649809590649475708710820759207936, -51045209638755157477343072759054336, -51329950106250626341634898957172736, -44850721013044563198327886746484736, -28231542281290050292002948525326336],
      #[-30193996566429334575062915257204736, -25571177852615454636089738931470336, -22465972693278833607102520503566336, -20811670311604979814379866854260736, -20602872307800251995172562834292736, -21885395854804484253835097104449536, -24719053609652551615049882125991936, -29089607806259939851277306886619136, -34764261099052713674603970990964736, -41123357902737197975767051755585536, -47040071068290764740663052060327936, -50870464982708386699827556055515136, -50512229981778322549158054918619136, -43408527972550762028563725377601536, -26330882431118882097064065300955136],
      #[-33298448002250926087750147622567936, -28446758781586637358292666979188736, -25250311660816463322869825206747136, -23592074460069063751958602591502336, -23416677629412009247150511684059136, -24719053609652551615049882125991936, -27508833757503528549682186746331136, -31726150402738242832449140619739136, -37102556708603486671706514822004736, -42999088182634802396646209629454336, -48292590779804148667694428020801536, -51372056787383409790816169687515136, -50202613482645889505901700853006336, -42332954561918394067822475724455936, -24679497608452132390582006983950336],
      #[-37628998173417881401168570861223936, -32749466287182797987962536524251136, -29586327569580687094948241642356736, -27979233243956017419842653138190336, -27829874053627808689780098320039936, -29089607806259939851277306886619136, -31726150402738242832449140619739136, -35644040816477667166619833399771136, -40551655592728131179513774222606336, -45805859613322596034815468907790336, -50304480967096976880418612299431936, -52487414013664773762862582109044736, -50403058529968008760240100643700736, -41714947836416519232271631186395136, -23480912068383280038080097378369536],
      #[-43159063697156886506045239445159936, -38424921922452432513153836081217536, -35379391960627250591397933152731136, -33831907985082635874617185676558336, -33653562312462144282615038382964736, -34764261099052713674603970990964736, -37102556708603486671706514822004736, -40551655592728131179513774222606336, -44813165628701785054742396310388736, -49258458035338671952636535568859136, -52826620082422513339291655928283136, -54028591056615130078255392317505536, -51012977748507330783546128765812736, -41567190732866647579641770657447936, -22885035983092102860829210324238336],
      #[-49462513499612828582198670352449536, -45008894613800206264687250464833536, -42122296711004187102919065847463936, -40599993997184049479832875602804736, -40298915096562491425714199683137536, -41123357902737197975767051755585536, -42999088182634802396646209629454336, -45805859613322596034815468907790336, -49258458035338671952636535568859136, -52764683882076108110698816194215936, -55327787839542873802430660671963136, -55551491038272411472210991551348736, -51701624880898549830985689319079936, -41696570616298867631804923391246336, -22856172040166250419535640197595136],
      #[-55555496702643298857794876563521536, -51476920781594160016909002327719936, -48752751096109677058568311103553536, -47189733959618910376310886404980736, -46649809590649475708710820759207936, -47040071068290764740663052060327936, -48292590779804148667694428020801536, -50304480967096976880418612299431936, -52826620082422513339291655928283136, -55327787839542873802430660671963136, -56900052941378105016788257064615936, -56261873712617815408153999217524736, -51811275667510470588239213584449536, -41599615050435930445513659395342336, -23053930655822427538300380051931136],
      #[-59834516456793423480362039704027136, -56195370899090097962672349916430336, -53616243660861156433115003104526336, -51937032345352919139911492106715136, -51045209638755157477343072759054336, -50870464982708386699827556055515136, -51372056787383409790816169687515136, -52487414013664773762862582109044736, -54028591056615130078255392317505536, -55551491038272411472210991551348736, -56261873712617815408153999217524736, -55012780433005852819790854709313536, -50343912434086424577467581869326336, -40431643687639351564714563375988736, -22775842860697407202719183914663936],
      #[-60067753540459703642899122105614336, -56931876039865998944745470805671936, -54492742976406819494887654619611136, -52647585695322915634950272750452736, -51329950106250626341634898957172736, -50512229981778322549158054918619136, -50202613482645889505901700853006336, -50403058529968008760240100643700736, -51012977748507330783546128765812736, -51701624880898549830985689319079936, -51811275667510470588239213584449536, -50343912434086424577467581869326336, -45980025431042098078625250500673536, -36996288975690296770635185348673536, -20906363717617795248778224846503936],
      #[-53314788552642009656825539079438336, -50801172971349755774261781894004736, -48563856366501124791373354747559936, -46580688538674221519857633917403136, -44850721013044563198327886746484736, -43408527972550762028563725377601536, -42332954561918394067822475724455936, -41714947836416519232271631186395136, -41567190732866647579641770657447936, -41696570616298867631804923391246336, -41599615050435930445513659395342336, -40431643687639351564714563375988736, -36996288975690296770635185348673536, -29620183386168480994255381553217536, -15735104138147932707611980895092736],
      #[-35607364795638496615357033780084736, -33979919620979170418666767527182336, -32154558956621536221670593932558336, -30211068027319544813515422864244736, -28231542281290050292002948525326336, -26330882431118882097064065300955136, -24679497608452132390582006983950336, -23480912068383280038080097378369536, -22885035983092102860829210324238336, -22856172040166250419535640197595136, -23053930655822427538300380051931136, -22775842860697407202719183914663936, -20906363717617795248778224846503936, -15735104138147932707611980895092736, -4464622233670944623028002657140736]]

private def polyPlane12 : Array (Array ℤ) := #[#[-24749389569901765890505374942887936, -24310006394402686740689526179495936, -24328880760117218447733982113038336, -24837270137546391593483238518030336, -25953795127064579873008638268276736, -27892116283951797698646699552014336, -30930614219497853993793998695694336, -35317156166537841577266748363636736, -41100097301423771952072421944590336, -47914976290312085905046377947201536, -54795465622432848271336734338318336, -60067753540459703642899122105614336, -61283438179838373582948382420238336, -55064159536321939356726092298715136, -36688688149916777140780825246171136],
      #[-24310006394402686740689526179495936, -22956034659831468509026862640398336, -22206007388588042870978785927233536, -22102681344360139552010961825038336, -22771218719920999819327341263323136, -24423204317184695313386268300148736, -27323705834526353536278647155982336, -31695370179910929536645238553051136, -37551613832019493743849365659713536, -44489276447436926496726912950337536, -51510208006750987759765797403099136, -56931876039865998944745470805671936, -58342983272573077538652447032999936, -52478231043809328687099668684865536, -34843857111994020834315549053812736],
      #[-24328880760117218447733982113038336, -22206007388588042870978785927233536, -20859619421036566597103503787687936, -20321966800745007817631505670209536, -20703208115196439972631765200142336, -22193000553644845746689407698599936, -25026570474657906601635067813953536, -29389818028714471452356600435572736, -35256074384583978505055898630619136, -42185441284090024869919175355662336, -49156743744646356507699361806811136, -54492742976406819494887654619611136, -55835160382609517374936679224180736, -50044208519085882811409557184577536, -32854818157860994710767186934235136],
      #[-24837270137546391593483238518030336, -22102681344360139552010961825038336, -20321966800745007817631505670209536, -19501055320114280531154496007438336, -19720054749476773999376576792231936, -21133249791668504221330881785102336, -23935417720791042264970131182452736, -28269256151309579659940124044558336, -34066782124909056385139607534043136, -40855872955081624622368106989223936, -47602220364204799394893596968615936, -52647585695322915634950272750452736, -53701147782583215006962116865294336, -47758880071668349261699775763316736, -30783386850522709848416283300724736],
      #[-25953795127064579873008638268276736, -22771218719920999819327341263323136, -20703208115196439972631765200142336, -19720054749476773999376576792231936, -19863315297677630912893217077723136, -21244648813322268643578971565326336, -24013253486553900360083630389723136, -28266634955224465823155513286721536, -33897503208047170466847844242292736, -40407906294675035494392063680577536, -46760810152353780223574962167873536, -51329950106250626341634898957172736, -51904683402299317512477803792039936, -45624717138792111227425480912142336, -28677079231905122742546755785588736],
      #[-27892116283951797698646699552014336, -24423204317184695313386268300148736, -22193000553644845746689407698599936, -21133249791668504221330881785102336, -21244648813322268643578971565326336, -22594654494266187726877621785460736, -25286668225848172414480504781275136, -29374970907053873596781904093249536, -34717847867581519532128530581159936, -40799654259186126972501986782478336, -46591672547223577942991891370868736, -50512229981778322549158054918619136, -50442447729497171969165533261070336, -43672138354642109235988205284622336, -26607861606830668366814543542747136],
      #[-30930614219497853993793998695694336, -27323705834526353536278647155982336, -25026570474657906601635067813953536, -23935417720791042264970131182452736, -24013253486553900360083630389723136, -25286668225848172414480504781275136, -27817294997930030268413263568961536, -31621661749500981905603105323483136, -36531227276926924436327439150350336, -42022701507578584766167116400295936, -47087851834072616431236977877057536, -50202613482645889505901700853006336, -49351225698634214271764365297319936, -41979260539417202785126979244916736, -24706904334146595431960224817217536],
      #[-35317156166537841577266748363636736, -31695370179910929536645238553051136, -29389818028714471452356600435572736, -28269256151309579659940124044558336, -28266634955224465823155513286721536, -29374970907053873596781904093249536, -31621661749500981905603105323483136, -34994032103334163447335649160462336, -39306961815676313440295447781441536, -44041760591919384229204456097447936, -48224553543342839310069036467879936, -50403058529968008760240100643700736, -48676539979919031842550539287003136, -40651868873951536000837269938241536, -23156111852765824415993255885275136],
      #[-41100097301423771952072421944590336, -37551613832019493743849365659713536, -35256074384583978505055898630619136, -34066782124909056385139607534043136, -33897503208047170466847844242292736, -34717847867581519532128530581159936, -36531227276926924436327439150350336, -39306961815676313440295447781441536, -42856181477653052263058475252187136, -46679470333204265210308408886951936, -49853308053056371681503630784987136, -51012977748507330783546128765812736, -48385513184468790561787613215195136, -39744403429261801807528881538727936, -22115266274025379353014693512871936],
      #[-47914976290312085905046377947201536, -44489276447436926496726912950337536, -42185441284090024869919175355662336, -40855872955081624622368106989223936, -40407906294675035494392063680577536, -40799654259186126972501986782478336, -42022701507578584766167116400295936, -44041760591919384229204456097447936, -46679470333204265210308408886951936, -49472827133937913409842607330164736, -51566841073639631267546256675700736, -51701624880898549830985689319079936, -48245027677341136837367263957876736, -39141070396264219689739563340660736, -21601933047642364960450866090868736],
      #[-54795465622432848271336734338318336, -51510208006750987759765797403099136, -49156743744646356507699361806811136, -47602220364204799394893596968615936, -46760810152353780223574962167873536, -46591672547223577942991891370868736, -47087851834072616431236977877057536, -48224553543342839310069036467879936, -49853308053056371681503630784987136, -51566841073639631267546256675700736, -52598571788047129381972668355444736, -51811275667510470588239213584449536, -47725352784976763680391479150247936, -38455287455691120072251368471003136, -21380378303333538632000754717556736],
      #[-60067753540459703642899122105614336, -56931876039865998944745470805671936, -54492742976406819494887654619611136, -52647585695322915634950272750452736, -51329950106250626341634898957172736, -50512229981778322549158054918619136, -50202613482645889505901700853006336, -50403058529968008760240100643700736, -51012977748507330783546128765812736, -51701624880898549830985689319079936, -51811275667510470588239213584449536, -50343912434086424577467581869326336, -45980025431042098078625250500673536, -36996288975690296770635185348673536, -20906363717617795248778224846503936],
      #[-61283438179838373582948382420238336, -58342983272573077538652447032999936, -55835160382609517374936679224180736, -53701147782583215006962116865294336, -51904683402299317512477803792039936, -50442447729497171969165533261070336, -49351225698634214271764365297319936, -48676539979919031842550539287003136, -48385513184468790561787613215195136, -48245027677341136837367263957876736, -47725352784976763680391479150247936, -45980025431042098078625250500673536, -41848674036400270742534313513844736, -33747620526328992747034299110260736, -19270588557059586543915684211982336],
      #[-55064159536321939356726092298715136, -52478231043809328687099668684865536, -50044208519085882811409557184577536, -47758880071668349261699775763316736, -45624717138792111227425480912142336, -43672138354642109235988205284622336, -41979260539417202785126979244916736, -40651868873951536000837269938241536, -39744403429261801807528881538727936, -39141070396264219689739563340660736, -38455287455691120072251368471003136, -36996288975690296770635185348673536, -33747620526328992747034299110260736, -27220397207614847854409660745383936, -15001693556601760204307563267751936],
      #[-36688688149916777140780825246171136, -34843857111994020834315549053812736, -32854818157860994710767186934235136, -30783386850522709848416283300724736, -28677079231905122742546755785588736, -26607861606830668366814543542747136, -24706904334146595431960224817217536, -23156111852765824415993255885275136, -22115266274025379353014693512871936, -21601933047642364960450866090868736, -21380378303333538632000754717556736, -20906363717617795248778224846503936, -19270588557059586543915684211982336, -15001693556601760204307563267751936, -5547234560591926845010035957825536]]

private def polyPlane13 : Array (Array ℤ) := #[#[-17058319939311743207976543910363136, -16664842819255463795097670397198336, -16586421767697073071369663687950336, -16879802398913149308262106777255936, -17705165185326298082559744788135936, -19337832023631394263172261018075136, -22136749191584568544767041167425536, -26440869537308122089129378773467136, -32382621846609883248193784917262336, -39645966509690440935295668281409536, -47235637703397767158722947748724736, -53314788552642009656825539079438336, -55064159536321939356726092298715136, -48434035410505000827087176949825536, -27617749190558536847228133951143936],
      #[-16664842819255463795097670397198336, -15776107299946817227618891895668736, -15300690944463005057193528667406336, -15295819409090321122269971439681536, -15915687495552977816003355487502336, -17421008933868142107376574881857536, -20146801289327255459289327453863936, -24400438565640981343388572986638336, -30280069179930454464452997190516736, -37441808161122426399749677028212736, -44883213518091980306311439068430336, -50801172971349755774261781894004736, -52478231043809328687099668684865536, -46069531513560854398268316619636736, -26120043500532705485170131322535936],
      #[-16586421767697073071369663687950336, -15300690944463005057193528667406336, -14533363698069694401979209205415936, -14328873475117913498883744686145536, -14822566497981593540135856568795136, -16249224902180186555094944958119936, -18911615177783914004939388628238336, -23081655013427549700404004452827136, -28824856745153715222025732238606336, -35777016788181586614962213969985536, -42941221524482989077978232584667136, -48563856366501124791373354747559936, -50044208519085882811409557184577536, -43750398969110143407209436661415936, -24571872501187112167933625275252736],
      #[-16879802398913149308262106777255936, -15295819409090321122269971439681536, -14328873475117913498883744686145536, -14002166854443080411990138694926336, -14424258519978999113149200031809536, -15797225296996685415941602946318336, -18387021114199393249189928722497536, -22428868182926324804807014309953536, -27958579022077708019063663504654336, -34599019422228218718673616959963136, -41370023537181802710623973420302336, -46580688538674221519857633917403136, -47758880071668349261699775763316736, -41490924755077711584332183697883136, -23001959241709380568457287131201536],
      #[-17705165185326298082559744788135936, -15915687495552977816003355487502336, -14822566497981593540135856568795136, -14424258519978999113149200031809536, -14799395280425064228497928419803136, -16114812489798923870638629963431936, -18598411224721908374851531871092736, -22449623665792850532902318832091136, -27678319891196796599341473842855936, -33901303594443068645844041477390336, -40164645689374703658523009835073536, -44850721013044563198327886746484736, -45624717138792111227425480912142336, -39293529319245321152871719172571136, -21407448847927796090721352690958336],
      #[-19337832023631394263172261018075136, -17421008933868142107376574881857536, -16249224902180186555094944958119936, -15797225296996685415941602946318336, -16114812489798923870638629963431936, -17334665984651779469084476137537536, -19648164440932263067372150625140736, -23221623500373002859598296997953536, -28043428433183869073343578988609536, -33730851793889857490310404595777536, -39364447372309427901134312661057536, -43408527972550762028563725377601536, -43672138354642109235988205284622336, -37183079680802851786707175825473536, -19805035077317544371169086129831936],
      #[-22136749191584568544767041167425536, -20146801289327255459289327453863936, -18911615177783914004939388628238336, -18387021114199393249189928722497536, -18598411224721908374851531871092736, -19648164440932263067372150625140736, -21694810483758814483878386792923136, -24875696907744824491703372859047936, -29162988322280171277185272078401536, -34181138082284316018126018351988736, -39053073835613497260830213103681536, -42332954561918394067822475724455936, -41979260539417202785126979244916736, -35240122683439535726404723420430336, -18280290969552173023082118996033536],
      #[-26440869537308122089129378773467136, -24400438565640981343388572986638336, -23081655013427549700404004452827136, -22428868182926324804807014309953536, -22449623665792850532902318832091136, -23221623500373002859598296997953536, -24875696907744824491703372859047936, -27525608517774997035441391702900736, -31133596100101369879078099050561536, -35338840990827885564156434538561536, -39315175500504319366368648847425536, -41714947836416519232271631186395136, -40651868873951536000837269938241536, -33593810119192497287241489591566336, -16994015473853701358133628670836736],
      #[-32382621846609883248193784917262336, -30280069179930454464452997190516736, -28824856745153715222025732238606336, -27958579022077708019063663504654336, -27678319891196796599341473842855936, -28043428433183869073343578988609536, -29162988322280171277185272078401536, -31133596100101369879078099050561536, -33915128720013775156088484801806336, -37170491928109573956544232985460736, -40134442141596001310973818449166336, -41567190732866647579641770657447936, -39744403429261801807528881538727936, -32353352545915195406017791719899136, -16122473038040133232382530694414336],
      #[-39645966509690440935295668281409536, -37441808161122426399749677028212736, -35777016788181586614962213969985536, -34599019422228218718673616959963136, -33901303594443068645844041477390336, -33730851793889857490310404595777536, -34181138082284316018126018351988736, -35338840990827885564156434538561536, -37170491928109573956544232985460736, -39373589503954375706261088408436736, -41255811268882743646495747013083136, -41696570616298867631804923391246336, -39141070396264219689739563340660736, -31495149797103288466070738762203136, -15746714320044048756577462372007936],
      #[-47235637703397767158722947748724736, -44883213518091980306311439068430336, -42941221524482989077978232584667136, -41370023537181802710623973420302336, -40164645689374703658523009835073536, -39364447372309427901134312661057536, -39053073835613497260830213103681536, -39315175500504319366368648847425536, -40134442141596001310973818449166336, -41255811268882743646495747013083136, -42073811136264759302649562252967936, -41599615050435930445513659395342336, -38455287455691120072251368471003136, -30761847277601518587432558066139136, -15745267277462028558169631187009536],
      #[-53314788552642009656825539079438336, -50801172971349755774261781894004736, -48563856366501124791373354747559936, -46580688538674221519857633917403136, -44850721013044563198327886746484736, -43408527972550762028563725377601536, -42332954561918394067822475724455936, -41714947836416519232271631186395136, -41567190732866647579641770657447936, -41696570616298867631804923391246336, -41599615050435930445513659395342336, -40431643687639351564714563375988736, -36996288975690296770635185348673536, -29620183386168480994255381553217536, -15735104138147932707611980895092736],
      #[-55064159536321939356726092298715136, -52478231043809328687099668684865536, -50044208519085882811409557184577536, -47758880071668349261699775763316736, -45624717138792111227425480912142336, -43672138354642109235988205284622336, -41979260539417202785126979244916736, -40651868873951536000837269938241536, -39744403429261801807528881538727936, -39141070396264219689739563340660736, -38455287455691120072251368471003136, -36996288975690296770635185348673536, -33747620526328992747034299110260736, -27220397207614847854409660745383936, -15001693556601760204307563267751936],
      #[-48434035410505000827087176949825536, -46069531513560854398268316619636736, -43750398969110143407209436661415936, -41490924755077711584332183697883136, -39293529319245321152871719172571136, -37183079680802851786707175825473536, -35240122683439535726404723420430336, -33593810119192497287241489591566336, -32353352545915195406017791719899136, -31495149797103288466070738762203136, -30761847277601518587432558066139136, -29620183386168480994255381553217536, -27220397207614847854409660745383936, -22218110624621079434575200634535936, -12277092268296278365981823977127936],
      #[-27617749190558536847228133951143936, -26120043500532705485170131322535936, -24571872501187112167933625275252736, -23001959241709380568457287131201536, -21407448847927796090721352690958336, -19805035077317544371169086129831936, -18280290969552173023082118996033536, -16994015473853701358133628670836736, -16122473038040133232382530694414336, -15746714320044048756577462372007936, -15745267277462028558169631187009536, -15735104138147932707611980895092736, -15001693556601760204307563267751936, -12277092268296278365981823977127936, -5182523823039234417091532696846336]]

private def polyPlane14 : Array (Array ℤ) := #[#[-1233108471812959892794793667854336, -1057388970536585372104337691508736, -877624131886513853414953541697536, -820864696179781467116103098433536, -1130999411921876223142465881767936, -2183832350249418479540577329217536, -4451012598611455328666082068135936, -8381979337578708962371773698932736, -14191150408315449490585802648846336, -21575893654123583280285036666945536, -29429921414254625829398854642958336, -35607364795638496615357033780084736, -36688688149916777140780825246171136, -27617749190558536847228133951143936, -1036803453792454519741739681447936],
      #[-1057388970536585372104337691508736, -935154062829841379254665463463936, -824368723268571636079388247719936, -841546046496422169476060451700736, -1212924581598206295937508112859136, -2289559549482165736438851631579136, -4513186232028228487112289299726336, -8302928267075763645938742629236736, -13850988686969663808724674528935936, -20853772714258506240237994388750336, -28243992422924621973907260242395136, -33979919620979170418666767527182336, -34843857111994020834315549053812736, -26120043500532705485170131322535936, -979699975398332233628913904910336],
      #[-877624131886513853414953541697536, -824368723268571636079388247719936, -792791562558600794348695832231936, -885896742152820543960445916020736, -1309206257815126354768513294401536, -2386816765764116556774991500148736, -4530413525424846746348227276046336, -8131874788457116259502550402727936, -13368164998317421392154483371278336, -19945526340486630639875818401038336, -26849079278281515177194245414977536, -32154558956621536221670593932558336, -32854818157860994710767186934235136, -24571872501187112167933625275252736, -982756846040234586174342809255936],
      #[-820864696179781467116103098433536, -841546046496422169476060451700736, -885896742152820543960445916020736, -1043069289200966845713335069966336, -1497363129227603063280149605646336, -2545689666345618536789285625921536, -4570544973708971092106977986215936, -7939364155534016517174202399195136, -12819196444255459619773627064385536, -18933951288320060698580228595777536, -25330566780907309206879483132379136, -30211068027319544813515422864244736, -30783386850522709848416283300724736, -23001959241709380568457287131201536, -1026610231711347631258132111425536],
      #[-1130999411921876223142465881767936, -1212924581598206295937508112859136, -1309206257815126354768513294401536, -1497363129227603063280149605646336, -1942309741704107893502904092327936, -2915222148396841386424992410894336, -4770940992149265303362408793767936, -7854723771112795610340921794625536, -12327223142089839650743031416487936, -17934879291995281454078506236379136, -23792015502614597076267415252238336, -28231542281290050292002948525326336, -28677079231905122742546755785588736, -21407448847927796090721352690958336, -1041989678228926686702166014427136],
      #[-2183832350249418479540577329217536, -2289559549482165736438851631579136, -2386816765764116556774991500148736, -2545689666345618536789285625921536, -2915222148396841386424992410894336, -3743373183227044241255287840833536, -5359114792618445591961656241422336, -8087125230428719487660657356046336, -12083596546261472082415213227278336, -17119986883878973186872161375092736, -22380648961817495434498116876763136, -26330882431118882097064065300955136, -26607861606830668366814543542747136, -19805035077317544371169086129831936, -978086964382571137641636152999936],
      #[-4451012598611455328666082068135936, -4513186232028228487112289299726336, -4530413525424846746348227276046336, -4570544973708971092106977986215936, -4770940992149265303362408793767936, -5359114792618445591961656241422336, -6639739311815936365287579148353536, -8917822366472932300151707544846336, -12345919314187997329157424033038336, -16721563674416251733378717173415936, -21300197258921276482730142608654336, -24679497608452132390582006983950336, -24706904334146595431960224817217536, -18280290969552173023082118996033536, -869222208112089011817457161076736],
      #[-8381979337578708962371773698932736, -8302928267075763645938742629236736, -8131874788457116259502550402727936, -7939364155534016517174202399195136, -7854723771112795610340921794625536, -8087125230428719487660657356046336, -8917822366472932300151707544846336, -10632432370514735279686078416551936, -13380192164766776732234402848833536, -16985433380015649419815851640487936, -20775620385826469552636763136065536, -23480912068383280038080097378369536, -23156111852765824415993255885275136, -16994015473853701358133628670836736, -856659269004532561469251713499136],
      #[-14191150408315449490585802648846336, -13850988686969663808724674528935936, -13368164998317421392154483371278336, -12819196444255459619773627064385536, -12327223142089839650743031416487936, -12083596546261472082415213227278336, -12345919314187997329157424033038336, -13380192164766776732234402848833536, -15332788281729080823955476275265536, -18056286989910481761896347348238336, -20952299527288534896536210622119936, -22885035983092102860829210324238336, -22115266274025379353014693512871936, -16122473038040133232382530694414336, -1140487594045316499547797938241536],
      #[-21575893654123583280285036666945536, -20853772714258506240237994388750336, -19945526340486630639875818401038336, -18933951288320060698580228595777536, -17934879291995281454078506236379136, -17119986883878973186872161375092736, -16721563674416251733378717173415936, -16985433380015649419815851640487936, -18056286989910481761896347348238336, -19817998638911165668007902693031936, -21750595847749132831082154385473536, -22856172040166250419535640197595136, -21601933047642364960450866090868736, -15746714320044048756577462372007936, -1874798829433251130571435106369536],
      #[-29429921414254625829398854642958336, -28243992422924621973907260242395136, -26849079278281515177194245414977536, -25330566780907309206879483132379136, -23792015502614597076267415252238336, -22380648961817495434498116876763136, -21300197258921276482730142608654336, -20775620385826469552636763136065536, -20952299527288534896536210622119936, -21750595847749132831082154385473536, -22735777352041089323970924470337536, -23053930655822427538300380051931136, -21380378303333538632000754717556736, -15745267277462028558169631187009536, -3058487616055400563981219618881536],
      #[-35607364795638496615357033780084736, -33979919620979170418666767527182336, -32154558956621536221670593932558336, -30211068027319544813515422864244736, -28231542281290050292002948525326336, -26330882431118882097064065300955136, -24679497608452132390582006983950336, -23480912068383280038080097378369536, -22885035983092102860829210324238336, -22856172040166250419535640197595136, -23053930655822427538300380051931136, -22775842860697407202719183914663936, -20906363717617795248778224846503936, -15735104138147932707611980895092736, -4464622233670944623028002657140736],
      #[-36688688149916777140780825246171136, -34843857111994020834315549053812736, -32854818157860994710767186934235136, -30783386850522709848416283300724736, -28677079231905122742546755785588736, -26607861606830668366814543542747136, -24706904334146595431960224817217536, -23156111852765824415993255885275136, -22115266274025379353014693512871936, -21601933047642364960450866090868736, -21380378303333538632000754717556736, -20906363717617795248778224846503936, -19270588557059586543915684211982336, -15001693556601760204307563267751936, -5547234560591926845010035957825536],
      #[-27617749190558536847228133951143936, -26120043500532705485170131322535936, -24571872501187112167933625275252736, -23001959241709380568457287131201536, -21407448847927796090721352690958336, -19805035077317544371169086129831936, -18280290969552173023082118996033536, -16994015473853701358133628670836736, -16122473038040133232382530694414336, -15746714320044048756577462372007936, -15745267277462028558169631187009536, -15735104138147932707611980895092736, -15001693556601760204307563267751936, -12277092268296278365981823977127936, -5182523823039234417091532696846336],
      #[-1036803453792454519741739681447936, -979699975398332233628913904910336, -982756846040234586174342809255936, -1026610231711347631258132111425536, -1041989678228926686702166014427136, -978086964382571137641636152999936, -869222208112089011817457161076736, -856659269004532561469251713499136, -1140487594045316499547797938241536, -1874798829433251130571435106369536, -3058487616055400563981219618881536, -4464622233670944623028002657140736, -5547234560591926845010035957825536, -5182523823039234417091532696846336, -1058961877307778843770632049524736]]

def poly : IntTensor := #[polyPlane0, polyPlane1, polyPlane2, polyPlane3, polyPlane4, polyPlane5, polyPlane6, polyPlane7, polyPlane8, polyPlane9, polyPlane10, polyPlane11, polyPlane12, polyPlane13, polyPlane14]

def gram : IntTensor := #[#[#[1600, 2080, 1408],
      #[2080, 2416, 1600],
      #[1408, 1600, 640]],
    #[#[2080, 2416, 1600],
      #[2416, 2824, 2080],
      #[1600, 2080, 1408]],
    #[#[1408, 1600, 640],
      #[1600, 2080, 1408],
      #[640, 1408, 1024]]]

def subtree : SignTree := .split .x
  (.split .y
    (.split .z
      (.split .x
        (.polynomial)
        (.split .y
          (.polynomial)
          (.polynomial)))
      (.polynomial))
    (.polynomial))
  (.polynomial)

private theorem box_eq_prefix : (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x true) .y true) .z true) = box := by
  norm_num [Bernstein.Box.half, Bernstein.Interval.half, FourDimCert.rootBox, box]

private def calculatedPoly : Planes := (bisectTranspose FastOuterSupport.outerSplit rootPolyDegree (bisectTranspose FastOuterSupport.outerSplit rootPolyDegree (bisectTranspose FastOuterSupport.outerSplit rootPolyDegree (listTensor rootPolyDegree rootPoly) .x true) .y true) .z true)
private def calculatedGram : Planes := (bisectTranspose FastOuterSupport.outerSplit rootGramDegree (bisectTranspose FastOuterSupport.outerSplit rootGramDegree (bisectTranspose FastOuterSupport.outerSplit rootGramDegree (listTensor rootGramDegree rootGram) .x true) .y true) .z true)

private theorem poly_eq_calculated :
    listTensor rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y true) .z true) = calculatedPoly := by
  simp only [calculatedPoly, ← bisectTranspose_eq FastOuterSupport.outerSplit outer_models]

private theorem gram_eq_calculated :
    listTensor rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y true) .z true) = calculatedGram := by
  simp only [calculatedGram, ← bisectTranspose_eq FastOuterSupport.outerSplit outer_models]

private theorem poly_eq_prefix :
    listTensor rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y true) .z true) = FastOuterSupport.toPlanes poly :=
  poly_eq_calculated.trans (by decide +kernel)

private theorem gram_eq_prefix :
    listTensor rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y true) .z true) = FastOuterSupport.toPlanes gram :=
  gram_eq_calculated.trans (by decide +kernel)

private theorem order_leaves : ValidOrderLeaves box subtree := by
  norm_num [ValidOrderLeaves, subtree, box, Bernstein.Box.half, Bernstein.Interval.half]

private theorem integer_split (d g : Degrees) (poly gram : Planes) (axis : Axis)
    (left right : SignTree)
    (hl : checkIntegerTree d g (bisectPair d poly axis).1 (bisectPair g gram axis).1 left = true)
    (hr : checkIntegerTree d g (bisectPair d poly axis).2 (bisectPair g gram axis).2 right = true) :
    checkIntegerTree d g poly gram (.split axis left right) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨hl, hr⟩


/-- Recover the next coefficient by adding one forward difference. -/
private def partialSums (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | d :: rest => a :: partialSums (a + d) rest

/-- Undo successive forward differences in a coefficient row. -/
private def recoverRow : List ℤ → List ℤ
  | [] => []
  | a :: differences => partialSums a (recoverRow differences)


private def t_root0 : SignTree := .split .y
  (.split .z
    (.split .x
      (.polynomial)
      (.split .y
        (.polynomial)
        (.polynomial)))
    (.polynomial))
  (.polynomial)

private def poly_root0Scales : List ℤ := [1563368095744,0x79e000000000,0xf294000000000,0x7e9000000000,0x5eec000000000,834941642342400,0x4d1fc000000000,0x589276800000000,0x3900dfdff289b9df69000000000000,0x3fe2a59b6f405cba99000000000000,0x3d648e3478b2f59c47000000000000,0x5e1748a0559ac2e707000000000000,0x67b4c42bc7545a6509000000000000,0x1919683d0b309b33519000000000000,0x6c8d9ff545645cba127000000000000]

private def poly_root00 : List (List ℤ) := [[-0x8c8415372b59639cb0000,-0x2ba43b4b223f2357000,-0x34128a81f6d52cdc00,-0x2344b0f49f5f15da800,-0x180f2f0f4f837a4400,0x13ba52bb557462000,0x16ba172ffcfe6fc00,0xa8f5f3fc52bc800,-1,-1,1,1,-1,-1,1],
[-0x9b20c91177f562df88000,-0x5e1e47b8ade85b49200,-0x2a5b3a0e3dda978600,-0x207912afaa17e2bfe00,-0x1cea659bb6473bda00,0x33d57d4737d132e00,0x178714b5285d86200,0xa0a9f23a1e81200,-1,-1,1,1,-1,-1,1],
[-0xcc7145d1b29cc9f984000,-0x7d419ddd6e500c75000,-0x1e29556b3994f40c00,-0x24cf46d96508d529800,-0x204ccb00514d40b400,0x7b5c4bb9514231000,0x178c3fe0dcf252c00,0x9b8d3f7f8495800,-1,-1,1,1,-1,-1,1],
[-0x12cb8d0344bddfa2432000,-0x8627195e15fb0ba1700,-0x133576e8ece9e6b300,-0x2dc0940e60b73f4ed00,-0x210715e27ec35ff500,0xc24cf72a109e34900,0x172beeb2fa1ca6500,0x995b3be9dd8d300,-1,-1,1,1,-1,-1,1],
[-0x1ce80d53e25ba5febe4000,-0x79afdb6f2777df6f000,-0xca4c59b42ac7bfc00,-0x37e2c9e7344ad4c1800,-0x1f4bcbe691e85c0400,0xf35f5fe1cc8389000,0x16a424be4b3e43c00,0x99ec83dd41a5800,-1,-1,1,1,-1,-1,1],
[-0x2ca6fc24703de48eaa0000,-0x5bbd3f1aa179e07da00,-0xc8d8e215333854e00,-0x3fd84ba1eaf4a15c600,-0x1c19747653cda6f200,0x1064ed53ebafc5c600,0x1618d139f2be00a00,0x9d2f9bd8d8aca00,-1,-1,1,1,-1,-1,1],
[-0x43a4f218c8ea059bec4000,-0x31e7151765822d69800,-0x13bb632be3e0f83400,-0x43042e6385379d07000,-0x18c24e802457920c00,0xfb2e2b5fc77478800,0x159dceca677da4400,0xa31cf7fde100000,-1,-1,1,1,-1,-1,1],
[-0x62caf2b8d7b413e9f3f000,-0x210a0ffcc074c07b80,-0x21a02aafc79408e380,-0x40056b79d57a8c02280,-0x168fd4b4d33a704880,0xd6b8713fbf1dd9c80,0x15404fb6f8a6d0c80,0xaba8e1b4dd4ad80,-1,-1,1,1,-1,-1,1],
[-0x891176f5a222822996c000,0x2ec32e4b26f3aeb4c00,-0x345f7cb0c6ffb8c000,-0x36fc2705ff4adb71400,-0x16805bca48b3334000,0x9f9099ec4be1b7c00,0x150f6140cbb341800,0xb6b5bddc58adc00,-1,-1,1,1,-1,-1,1],
[-0xb220488aac213febb34000,0x5cfdd1447be796c5400,-0x48e1b891b7df919000,-0x299c0b77e0b829d4c00,-0x191d164915ba0a6000,0x5c626b8435fb93400,0x152330d04894a9800,0xc40935ecb0f8400,-1,-1,1,1,-1,-1,1],
[-0xd575f3b76b04bbbd10c000,0x86010b9e798067a0400,-0x5adc35d66a04461800,-0x1b0eba42ad302b29c00,-0x1e66c96b036d8c0800,0x12d706a8645bde400,0x15a2bdade7e07e000,0xd346c67c569d400,-1,-1,1,1,-1,-1,1],
[-0xe6acc1b6fff0258c584000,0xa6522788dd126fe8400,-0x64bbf5441131f0d000,-0xfa9523301429862c00,-0x25d77e90b974f04000,-0x38b0a6f4ec102ec00,0x16c7a1fb56e3f7800,0xe3f2358ff20b400,-1,-1,1,1,-1,-1,1],
[-0xd68c2b612f97b9bd0dc000,0xb6040e94a6dc90d0400,-0x5f60374cd2c9a96800,-0xc780bceb6b4d9edc00,-0x2e777cd49317e4b800,-0x82a932374213fdc00,0x18df9da1e58495000,0xf57c7321de11400,-1,-1,1,1,-1,-1,1],
[-0x93e00c08882d46a4294000,0xa2ffc6680726b7cd400,-0x41925cb31e3829d000,-0x16a2ec26c04d1cfbc00,-0x3703d640baca81c000,-0xc73f71c9dac8aec00,0x1c4b8deb31d16c800,0x1075d664c66f9400,-1,-1,1,1,-1,-1,1],
[-0xab087ccd87046f25ec000,0x48cad774f94bb92c400,0xd789ae88dcc48800,-0x32ae8e8354bc833dc00,-0x3e24d42ea3ebe7e800,-0x1009e5a30fcec41c00,0x217b7c79052994000,0x1193d29823e01400,-1,-1,1,1,-1,-1,1]]

private def poly_root01 : List (List ℤ) := [[-0x93d26f2451a7633e1c000,-0x44e14181e813bf50100,-0x2f36e2481a57e23100,-0x21dee1d224bb7c4d300,-0x1a7cca5582e55b0f00,0x23c7e80146a2ca700,0x172095f292adfaf00,0xa4cff31b389ed00,-1,-1,1,1,-1,-1,1],
[-0xaae26d133e372470ea800,-0x584e123f3908d9a6300,-0x20837685e97c916f00,-0x22320ab9bcbc8250900,-0x1ffb233ad5812b3500,0x4c91b105634d0f500,0x17e41d96a70693d00,0x9c83f1590463700,-1,-1,1,1,-1,-1,1],
[-0xe16966887b5d9e5888000,-0x4e783b46550e5aa1900,-0x119bf729ccd14b9d00,-0x29d03bf6da977a48300,-0x234f9744f8fa13db00,0x9774fe12f14d56700,0x17e55f73935a50b00,0x97673e9e6a77d00,-1,-1,1,1,-1,-1,1],
[-0x1432e374ee78c013b38c00,-0x27b6184ca8c2dc32000,-0x64e7ecfb120d1c000,-0x359870258e49ce5e800,-0x23a93aee61b7041c00,0xdf8b646afece84000,0x178294d970b93b000,0x95353b08c36f800,-1,-1,1,1,-1,-1,1],
[-0x1e2dffcd5e60cba7830000,0x175aa6f6fee42324f00,-0x1906a5992283c5d00,-0x41ccf13dbf1e1c12300,-0x21739bd84eb84a9300,0x1117cfb8e6a55ddf00,0x16f6dc0a31e866b00,0x95c682fc2787d00,-1,-1,1,1,-1,-1,1],
[-0x2d9cb70d7792fd4c8cc800,0x66d323271811c7aa500,-0x51399c1734a73cb00,-0x4af0bf13a55732dd100,-0x1dca4cb8cb14c24d00,0x126021085c57bbd500,0x16644a9d605aff500,0x99099af7be8ef00,-1,-1,1,1,-1,-1,1],
[-0x442a9d1147955927d92000,0xbcfd2d6fd469708bf00,-0x1119750467131dc500,-0x4e6b8aeb74954d1ab00,-0x1a08f7442e93e73300,0x11d6ab74a68ef94f00,0x15ddc0539da8f8300,0x9ef6f71cc6e2500,-1,-1,1,1,-1,-1,1],
[-0x62d07ab13bbb27759ae600,0x10fe869bffb4d874fb80,-0x24711a134c82b8f080,-0x4af748887e5d32e2d80,-0x17763f983523599b80,0xfc1e8cfc31e4e1380,0x1570250edd67aab80,0xa782e0d3c32d280,-1,-1,1,1,-1,-1,1],
[-0x8894354beb1ebe95a05000,0x156ba393cb324ad31b00,-0x3c8e18b5e91d9f0d00,-0x40da55201428f68bf00,-0x1707c4aec4e658b300,0xc806fd8f610695300,0x152abca44b48ae300,0xb28fbcfb3e90100,-1,-1,1,1,-1,-1,1],
[-0xb12732f5901e814eb53000,0x18a57f322c6ac6d06300,-0x55a5214d06b7a68100,-0x31f134987069fa89700,-0x193d895e7a9dbb6b00,0x86d65f9e130e98b00,0x15263b3cd16334300,0xbfe3350b96da900,-1,-1,1,1,-1,-1,1],
[-0xd40f0333b963daa77ef000,0x1a50af247f3689837b00,-0x6abc0b603bf61bf900,-0x218ae57bede3f05a700,-0x1e13116f1426ef9f00,0x3d1e3908cb1eebb00,0x158a44f9328c34f00,0xcf20c59b3c7f900,-1,-1,1,1,-1,-1,1],
[-0xe4ef41163f0db429bc7000,0x1a0bdfd6ece3e7577b00,-0x759a98e40681cccd00,-0x141acc08d4c8803c700,-0x25047e47d0d0871f00,-0x11d900ee7905fd500,0x1691038eaca1b6b00,0xdfcc34aed7ed900,-1,-1,1,1,-1,-1,1],
[-0xd4a4a08345fd58a6dff000,0x17373909fcb4ae7ba300,-0x6e895b24dde2dae100,-0xec334c604fb4956700,-0x2d25f6bddf42da4f00,-0x63845b632ac80fd00,0x18887c9116ad7b700,0xf1567240c3f3900,-1,-1,1,1,-1,-1,1],
[-0x922b7135161a1eeeb13000,0x109948db9f602b413300,-0x4bcc1e43e60012b500,-0x16bb6f04c4e5ea10700,-0x354ba588f0bb480b00,-0xb4e4b6bb9a6a10d00,0x1bd1531f6ec360300,0x10337656b4cdb900,-1,-1,1,1,-1,-1,1],
[-0x9ed8d0bba8b60b015f000,0x3db6da6de6ac0d0db00,-0xc54031e83b7c5900,-0x30947fb7fc43c04b700,-0x3c4099e409589a7f00,-0x100bca41974821d500,0x20da9fa7cb7fb8f00,0x1151728a123e3900,-1,-1,1,1,-1,-1,1]]

private def poly_root02 : List (List ℤ) := [[-0xa3cdbb4af3783cd551000,-0x59489a267b17f997900,-0x29bc95026b07d3fd00,-0x2241874b5625ec20f00,-0x1c8c3151c357ccab00,0x3db06640c5963e300,0x1755201ecaaaf3b00,0xa175c5fc0515100,-1,-1,1,1,-1,-1,1],
[-0xc1b29c9eb1416866eb800,-0x48b2367cdc81ed07700,-0x17304e3c7209545900,-0x25c81252e640117a500,-0x225522b6501915ff00,0x6c7fbdceb9aee1900,0x1811f82aef5fc5f00,0x9929c439d0d9b00,-1,-1,1,1,-1,-1,1],
[-0xfb67f29cef72284f89000,-0x1330ed57f82c6755d00,-0x705b0aa8dbc91f900,-0x3036fb46d8574453f00,-0x2570c3f01a0adcff00,0xb87d5f91228f4a300,0x181217023ad529f00,0x940d117f36ee100,-1,-1,1,1,-1,-1,1],
[-0x15cd6e5ad3166b481d2c00,0x4391ffaca61c35a0800,0x328a36472eb1e2e00,-0x3e0a02d4ccc34eaa400,-0x2560012625c4a8ee00,0xffc348f61f2188000,0x17af9944ffcb61e00,0x91db0de98fe5c00,-1,-1,1,1,-1,-1,1],
[-0x1f95a684e87ea9d9e7d000,0xb36be1b85d88aee2300,0x4cc3821ca6cfe5300,-0x4b5d9ac7a74d9febf00,-0x22bd37a0b411f75300,0x130d7f8db53bbb2b00,0x1722b7e4586ad2b00,0x926c55dcf3fe100,-1,-1,1,1,-1,-1,1],
[-0x2eb3e8511044b036e25800,0x130d44625c55f3b18500,-0x341e47fecf8e99100,-0x54ba4a16fa77d09a500,-0x1eb8d1bdc5c6dbbb00,0x14566b169ea6c2dd00,0x168baed83532fdf00,0x95af6dd88b05300,-1,-1,1,1,-1,-1,1],
[-0x44e4e17d580aa299953000,0x1ae8020aaa94e3a59b00,-0x14a1c7fe46ab851900,-0x57a92784c054fd94700,-0x1ab16be3fd90033f00,0x13df92870178b4db00,0x15fc62fd627202f00,0x9b9cc9fd9358900,-1,-1,1,1,-1,-1,1],
[-0x632fa565f687f593804e00,0x21f13fc6a4208819a380,-0x2d76b7d81bbc0d6a80,-0x53146b31a85daac1180,-0x17e5cdf9f77ca37d80,0x11ea4f8e39aaff0f80,0x158171d07828f2580,0xa428b3b48fa3680,-1,-1,1,1,-1,-1,1],
[-0x88a28fe31e271ef7c6e000,0x2768cba24373a6055b00,-0x4a88006ad492bc8100,-0x4777179041a5dccbb00,-0x173f04e82e00dcb700,0xec9f2838b424a2f00,0x152a55baa8413f700,0xaf358fdc0b06500,-1,-1,1,1,-1,-1,1],
[-0xb0f065254b2f9fef30e000,0x2aafe61b2f7e6870d700,-0x6765fb088b34928300,-0x36deba1f48dd19a8300,-0x1930e7ab842f16bd00,0xaca8123906fada700,0x151049a55ef79a500,0xbc8907ec6350d00,-1,-1,1,1,-1,-1,1],
[-0xd39a474883042d2374c000,0x2b4488d0bf639f530700,-0x7e80a833ad1de5d500,-0x24c24453617fff92300,-0x1daf537e8ce6e06300,0x62420e05dfd9e9700,0x155b9689a9607e300,0xcbc6987c08f5d00,-1,-1,1,1,-1,-1,1],
[-0xe43e47417e8f6d661d6000,0x28a5ff2f453e61505300,-0x891d42ecc3ab769f00,-0x15b0fd1881a3223b300,-0x24366a9fa6b7d92100,0xfa51ef158a731300,0x1646f5b055eabf100,0xdc72078fa463d00,-1,-1,1,1,-1,-1,1],
[-0xd3bb53cc775f3c796c8000,0x221cc979c8c102c2cf00,-0x7f1831ff0a0bbe7900,-0xedc8b5357bedddc300,-0x2be4213a04372c9700,-0x499dfc262edad1100,0x1820b257c2c461f00,0xedfc45219069d00,-1,-1,1,1,-1,-1,1],
[-0x9125a1ae49c3c8fb51e000,0x165fc2955a7e54757b00,-0x5660bc3877b234f300,-0x158119caf1e3cfdeb00,-0x33a163f7b88627a100,-0xa759084ccb590ad00,0x1b4935744e060ad00,0xffdd384c1951d00,-1,-1,1,1,-1,-1,1],
[-0x92853bbd0730d39ff4000,0x31080f928ae1c7c0700,-0x21be479e64641ad00,-0x2e2e94e2edbfa4d1300,-0x3a5923c2dfc86eab00,-0x104e78a167b0a5a900,0x202ea6405b894bb00,0x111bcfb81f059d00,-1,-1,1,1,-1,-1,1]]

private def poly_root03 : List (List ℤ) := [[-0xbdfe62429eddbc8980c00,-0x687d60ad719c6cc65a0,-0x241ab5fae941b6c8a0,-0x241bca33c5af0f9cae0,-0x1e177ad8bca089fc60,0x5c73949ce02998460,0x17640074a0e154160,0x9eded8a26331b20,-1,-1,1,1,-1,-1,1],
[-0xe0faa60efa9eaeabea500,-0x2fbd2fea5d2aa14ffa0,-0xede348ed256dbfca0,-0x2ac3bf4e98914080ce0,-0x23ea12581762fd1a60,0x8f6641d070a687a60,0x181be8060bc124c60,0x9692d6e02ef6520,-1,-1,1,1,-1,-1,1],
[-0x11c0678f4ef61b7dbeb400,0x3347bd86026e4edee60,0x13c27ef12383a5f60,-0x378110a5b8860d7cae0,-0x26b353aca85da31860,0xdaf56b6d7b427d260,0x181ca2f4ec26f4f60,0x91762425950ab20,-1,-1,1,1,-1,-1,1],
[-0x17bafe9d4feda701f11780,0xb9a7e91b836ae23bd60,0x907d6542ce7676060,-0x469c5cd83c0068ce1e0,-0x263a6744fbfe1767e0,0x120208313a111d4360,0x17bc3131ce833f960,0x8f44208fee02620,-1,-1,1,1,-1,-1,1],
[-0x2145de6552ce468e9f3400,0x157f0e33c06929b1da60,0x6887a4efd80b4fb60,-0x5433a0d822c579480e0,-0x233f1dc993fd0b0660,0x14f3a9f218a254d860,0x172fe65cf461ba960,0x8fd56883521ab20,-1,-1,1,1,-1,-1,1],
[-0x3018f5bb08053bfd867100,0x1ff64bd23dfe3a7b7460,-0x6c110563686bd4ba0,-0x5cf43b409826202dee0,-0x1eff52f6ef26615360,0x162d7ee5735e936a60,0x169624ceb54e3d860,0x9318807ee921d20,-1,-1,1,1,-1,-1,1],
[-0x460259be4a9263c7bad800,0x29fabdb5844e02c22060,-0x1dc3e73f6e3e2e4aa0,-0x5ea087b59fa3f424ce0,-0x1ad6dc78cdfb2cf660,0x15bb82a5222c3fde60,0x15ffd680084d13b60,0x9905dca3f175320,-1,-1,1,1,-1,-1,1],
[-0x6414f803f7d0cac7a3e5c0,0x3289aaed64d8c550eae0,-0x3bf3f4c256eec26720,-0x586412b5736960ee560,-0x17f8504ccbec148460,0x13da05b8ec511c66e0,0x15794e8829cb050e0,0xa191c65aedc00a0,-1,-1,1,1,-1,-1,1],
[-0x8962c343bb18822e715e00,0x38baadb31152c59b4e60,-0x5d73c9cfbc50d6cca0,-0x4af96643dbfc9ba1ae0,-0x173cee3264eaa69460,0x10d16419ac59a90860,0x15123de451e960d60,0xac9ea2826922f20,-1,-1,1,1,-1,-1,1],
[-0xb198ce83f311244ecf7200,0x3bcc74fd187d19398660,-0x7d40e36fa63ad958a0,-0x38a46fd7c8951b166e0,-0x1909f7ae7f1024f260,0xcdefb2237fa08a060,0x14e4663e6f0a55a60,0xb9f21a92c16d720,-1,-1,1,1,-1,-1,1],
[-0xd42a90cb869d9b74f08a00,0x3b20ada8a69c5d2bb660,-0x954fc0bccac35df0a0,-0x25047ff36f7b4435ae0,-0x1d49c22890184ea060,0x82a8418c36a41ae60,0x1518b567d881e1b60,0xc92fab226712720,-1,-1,1,1,-1,-1,1],
[-0xe4a4b84c03dc6f7a650200,0x36210b9b325e414d5c60,-0x9e852e4bfbd029f6a0,-0x14c0e3cf3dd9f9e54e0,-0x2376cea7766eb054e0,0x2c6f87b77bfb41e60,0x15ea743ced4fa6c60,0xd9db1a360280720,-1,-1,1,1,-1,-1,1],
[-0xd3d8f0fb211d5406452a00,0x2c076b3fbefedc628660,-0x907a2bec370bee90a0,-0xd13197fde69c0418e0,-0x2ab732b41d8d032660,-0x341dac50c3a62aba0,0x17a833a692c5ecd60,0xeb6557c7ee86720,-1,-1,1,1,-1,-1,1],
[-0x90de5b3bb2821ac3e9da00,0x1b8303c2dc7ebb284260,-0x60f7d1abff3c6a77a0,-0x13319eff9e5d22d90e0,-0x32069de80569211360,-0x9d9edf291297c47a0,0x1ab2226e87021ee60,0xfd464af2776e720,-1,-1,1,1,-1,-1,1],
[-0x8841a59592c55a1dfea00,0x234a2708eba9cd1c060,-0x3189910a5f2ac02a0,-0x2b9e5c8377f60d9f4e0,-0x386d47adc4b1171660,-0x10c09dfacac79cfda0,0x1f75769b7b1b0cf60,0x10f260e284e76720,-1,-1,1,1,-1,-1,1]]

private def poly_root04 : List (List ℤ) := [[-0xe4512f276900df3709400,-0x725f34e45ef24e92e40,-0x1ebf2147d3e115a040,-0x270e9beec5d1b71cfc0,-0x1f0edaaf09d65c9bc0,0x7c3cd4aba2b42aec0,0x17573c8d3ffd355c0,0x9d046ad66a01c40,-1,-1,1,1,-1,-1,1],
[-0x10a9c7d6f4d5d6e1837e00,-0xe2de027aee443d7c40,-0x7f7bc56889a987ec0,-0x30a848dc001e3ffc9c0,-0x24bd129f06b4fea540,0xb212110cb972b49c0,0x180b128112f93ac40,0x94b8691435c6640,-1,-1,1,1,-1,-1,1],
[-0x145654d17a4f0549586400,0x835a2c440aaeb12d6c0,0x6e24ee4e9368012c0,-0x3f2d28eff0d4f28f7c0,-0x2727a41423882184c0,0xfc4037207d6240ec0,0x180d4864aa40ad6c0,0x8f9bb6599bdac40,-1,-1,1,1,-1,-1,1],
[-0x1a2402036670e50a32fb00,0x13840bccae9d98c31fc0,0xb3e071ea7f6a3e340,-0x4edc2e722e4470c4fc0,-0x26513bc8bf9c1fb540,0x13e9138bc832c968c0,0x17afc178cbf441040,0x8d69b2c3f4d2740,-1,-1,1,1,-1,-1,1],
[-0x236dad9ee1c9cd99c83400,0x20221010ce5bcf7064c0,0x3d17167747e1057c0,-0x5bf64d361634a068bc0,-0x23169633db867705c0,0x16b12f3e4b486f66c0,0x1724ec0ce102fc7c0,0x8dfafab758eac40,-1,-1,1,1,-1,-1,1],
[-0x31ff98f593c7792c620600,0x2cf78f79119c63b8d3c0,-0xf26bca9d8a7a149c0,-0x6367beefcc6ab07a7c0,-0x1ebc6027a67d6cc740,0x17d387b662323779c0,0x168950d9a8050d640,0x913e12b2eff1e40,-1,-1,1,1,-1,-1,1],
[-0x47b81513a48000c1680c00,0x38d6aa6dd5a71b11f6c0,-0x2bdfe3f55f66bad340,-0x633f610dc0713106bc0,-0x1a96a67427680e56c0,0x175f3eea805dbdaec0,0x15ecdef442b4eb0c0,0x972b6ed7f845440,-1,-1,1,1,-1,-1,1],
[-0x65b2d9e87fd05a6590c380,0x4298eaa24a29fcbf1c40,-0x4f2020e27cb32e2040,-0x5af72c7f020bed34340,-0x17c82014196515b2c0,0x158bb335e58336a440,0x155b9f0e91eb149c0,0x9fb7588ef4901c0,-1,-1,1,1,-1,-1,1],
[-0x8b00ea1daa877616a1f800,0x4937797bee68bf516bc0,-0x7470336fea7698b440,-0x4b90c7ceabbf373a3c0,-0x17179e6a138739cbc0,0x12969e3c9944d77ac0,0x14e578b9d400b55c0,0xaac434b66ff3040,-1,-1,1,1,-1,-1,1],
[-0xb343eb0629b8ce08106800,0x4bd85c79cd97451b1dc0,-0x964e0f3061d63ebac0,-0x378933fcaad255f43c0,-0x18d9ef141385723f40,0xeaf2c42eff760ffc0,0x14a4b460797d7a640,0xb817acc6c83d840,-1,-1,1,1,-1,-1,1],
[-0xd5da9e1fac625d9e1db000,0x49caaffea33019ff4ec0,-0xae4d782066cab61d40,-0x22a6947c2c34c3c63c0,-0x1cee7adb831db62cc0,0x9ed31235015a752c0,0x14c2e4ac23f4e4ec0,0xc7553d566de2840,-1,-1,1,1,-1,-1,1],
[-0xe63756892c24a5eb758800,0x426bd8e11017e507e4c0,-0xb5141141e402fa63c0,-0x11a312bff5adee86ac0,-0x22cced47cfe8bdd440,0x453a00cefe0ef43c0,0x157be20cc2f764740,0xd800ac6a0950840,-1,-1,1,1,-1,-1,1],
[-0xd51241d77730dbbf576000,0x34efa525095ec02afec0,-0xa21e41ea3e0ca21440,-0x9b7ddbcf2bf28217c0,-0x29a23059ad5d4eadc0,-0x22294c9bd50055540,0x171e8315c2fb83fc0,0xe98ae9fbf556840,-1,-1,1,1,-1,-1,1],
[-0x9173b4591066c4ac116800,0x20055441a97068a965c0,-0x6b3a56af84baee45c0,-0x100b45cb3c9f77a89c0,-0x307b07f518c199a940,-0x96c0f523291630840,0x1a0abc66422375840,0xfb6bdd267e3e840,-1,-1,1,1,-1,-1,1],
[-0x83453fe04c6f135021000,0x1537f568c843a6f76c0,-0x3a742e169c66d1b40,-0x2904f54de4b8fa85fc0,-0x367a988036c93346c0,-0x1151e68be6304ec540,0x1eacd2d13ec3470c0,0x10d4ba05c5546840,-1,-1,1,1,-1,-1,1]]

private def poly_root05 : List (List ℤ) := [[-0x11916065a41a3911d4c400,-0x7703fa9400cc48d26d0,-0x1a0aa091e26d04f950,-0x2ab436c4b4de10cb870,-0x1f73f31f69672af930,0x9a3570b547c6e30b0,0x1736e6cb8cc2e8e30,0x9be155833f0c290,-1,-1,1,1,-1,-1,1],
[-0x140ef5b64f4311bc853080,0x1afa12ebe2fdee0b730,-0x2d2c7307bc7f31050,-0x36f9dd98c004390e270,-0x24de9d678f791aa570,0xd22c02500f4f581b0,0x17e6cdefd8c48c570,0x939553c10ad0c90,-1,-1,1,1,-1,-1,1],
[-0x17a237c5841bd372390800,0xdb2eac2b2e294ff1b30,0x9bd815a44b54ce6b0,-0x46c052093c06fb4d370,-0x26e7e1459b28c48430,0x11a7d12734a1a5da30,0x17eaa19637d70acb0,0x8e78a10670e5290,-1,-1,1,1,-1,-1,1],
[-0x1d38b8860e95816a64fdc0,0x1bcdb55264b49509b230,0x9d2535893763e0ef0,-0x5660059dbbf22e0b170,-0x25c413d332c24ec770,0x159a21f2ef1d245530,0x1790284fa9cb50af0,0x8c469d70c9dcd90,-1,-1,1,1,-1,-1,1],
[-0x264345cacd56f80b0bb800,0x2af0992265fe857dc6b0,-0x3159468cb35f071d0,-0x6258a9b10f8ac46fa70,-0x2265231ee82a653930,0x18351fe506fbaa79b0,0x1706eb1abef3b5f30,0x8cd7e5642df5290,-1,-1,1,1,-1,-1,1],
[-0x34a1cdec7192e9acb59a80,0x39de7994c87143b425b0,-0x1bf5a50e68a871af10,-0x67ea567ce374d05e270,-0x1e10ab6e4d616f0570,0x193d49e2824b3448b0,0x166999109cf4be270,0x901afd5fc4fc490,-1,-1,1,1,-1,-1,1],
[-0x4a409199b11acf2ee82a00,0x4749454620403c11fa30,-0x3e46fda273b8292150,-0x657f4d2505763476d70,-0x1a0e9e87039d9d2c30,0x18c4ae5e16e6e67f30,0x15c72662903f0c9b0,0x96085984cd4fa90,-1,-1,1,1,-1,-1,1],
[-0x6840b4a7ad02c45a808ae0,0x51efa391ff9e453a16b0,-0x66280b7609d1f17650,-0x5ae9552a943db5b86f0,-0x176ec884dcba594af0,0x16fdd0818a1f864bb0,0x152b515d1e16d7b70,0x9e94433bc99a810,-1,-1,1,1,-1,-1,1],
[-0x8dae56d72a8e8729f75d00,0x58b587e2135df0a82430,-0x8e95a7dc384d94ba50,-0x4975b5af62161c75870,-0x16e37dc326bb9c6d30,0x141c19a5a73adbb6b0,0x14a638258b0d26c30,0xa9a11f6344fd690,-1,-1,1,1,-1,-1,1],
[-0xb61b62cd6b838962fdb700,0x5ab1a32b0986431f2e30,-0xb1a31a2b54f92e8ed0,-0x33dacaf1d1ed1452070,-0x18afbd5f3923b59370,0x1040fc43844bd7fdb0,0x1452a9e6c9cf25570,0xb6f497739d47e90,-1,-1,1,1,-1,-1,1],
[-0xd8cd078e230d2283320300,0x5729abfa6aacc7550330,-0xc89e62f154d4b12350,-0x1e02386976157afcb70,-0x1ca713da5bda07a030,0xb74ed89cce5592030,0x145ade22c62fd7ab0,0xc632280342ece90,-1,-1,1,1,-1,-1,1],
[-0xe914fdae88f2a3780d7f00,0x4d7775788ee5ed43e130,-0xcc0e3547c7f745a490,-0xcb2b7ecb82ccd59070,-0x223d89611f61465a70,0x5ab5ac0ca2963de30,0x14fb3cdd00507aff0,0xd6dd9716de5ae90,-1,-1,1,1,-1,-1,1],
[-0xd788b67e4a4482dc372300,0x3cd0cdc1d71ca88be5b0,-0xb3770334219840d6d0,-0x51c8647d18b62cd270,-0x28a5e73e3e1bba3530,-0x12f40582049529850,0x1682e2536bcbdd530,0xe867d4a8ca60e90,-1,-1,1,1,-1,-1,1],
[-0x9312ec0c117b41ce20af00,0x23ec1bfa53a2404db8b0,-0x74d48200f335648f90,-0xc4b6dad5ba72668870,-0x2efc9fff1e5c128b70,-0x91dfd08cb09b20350,0x195188fa86c8f7a70,0xfa48c7d35348e90,-1,-1,1,1,-1,-1,1],
[-0x87db40e922dd23b42a300,0x7bb67f00c742e7ea30,-0x3b50b7cc1d026c350,-0x26816e68bfd07d96d70,-0x347da5d00d014e0030,-0x11f3c1cfbdb48a42d0,0x1dd284719cd915fb0,0x10c288b092a50e90,-1,-1,1,1,-1,-1,1]]

private def poly_root06 : List (List ℤ) := [[-0x15eeb595368ed8b0d75900,-0x76af9240b38989c9870,-0x164e0df97c2c99a1f0,-0x2ea6ae86a8b466c9e10,-0x1f559c9cd39f002c10,0xb45b132a7b62b0dd0,0x17096f538fb0dc310,0x9b71bd8483ad2f0,-1,-1,1,1,-1,-1,1],
[-0x186a86b6fee2f05c213e80,0x4a81b81682e05052810,0x515b3a538275d230,-0x3d431dfde77510ef590,-0x2468db385eb6e54370,0xee12c1e07bf51b890,0x17b4efd33e1f31d30,0x9325bbc24f71cf0,-1,-1,1,1,-1,-1,1],
[-0x1bd42cdf5e3b29376a0500,0x138ba250d76a91093350,0x9b789eb7ef6ec8250,-0x4dca7349d5acd30b310,-0x2614dfb8c3a68727d0,0x1346489ce2ddf8da50,0x17b9e9674e63d0350,0x8e090907b5862f0,-1,-1,1,1,-1,-1,1],
[-0x212f2f6cf18c9910cfd740,0x244cd6845dccd9020710,0x4e45f3bc0e78646f0,-0x5ccbd8b3424878f5e90,-0x24b6a05f62a8794030,0x1705e8142613803a10,0x176205f0f9ffdc870,0x8bd705720e7ddf0,-1,-1,1,1,-1,-1,1],
[-0x2a01d3097f919617afc100,0x35b9b4c00e2e1e479b50,-0xdd3597c06c3db9a70,-0x671c31340460bd15410,-0x214e489c1b9af14790,0x1974ea5f83cba44ad0,0x16d9e91df8a8ffb90,0x8c684d6572962f0,-1,-1,1,1,-1,-1,1],
[-0x383d958c152d6ae9557080,0x4677750fd4e500371410,-0x2c9e779488c7089ad0,-0x6a5fc3f12259c471990,-0x1d1d39d1eb4a98f6f0,0x1a647b939ad5b99590,0x163a6867d710135b0,0x8fab6561099d4f0,-1,-1,1,1,-1,-1,1],
[-0x4dd99128281b100c58db00,0x551fcd5a667f83957b50,-0x543cf3daf37e09b930,-0x6567042fb9f7e822110,-0x195ba1256232b4a350,0x19e95cbf0a60c10f50,0x15917d1c0c5be6bd0,0x9598c18611f0af0,-1,-1,1,1,-1,-1,1],
[-0x6bf8f3e6f580e4e600a520,0x605ef4ac6414297efad0,-0x802fbe1abe03159290,-0x5861762cf0d17bc3810,-0x1703eddb0c71267f30,0x18314cd52a7c2e9a90,0x14ea9b21c23c67870,0x9e24ab3d0e3b870,-1,-1,1,1,-1,-1,1],
[-0x919fcf872d67a14fa2f000,0x670c5fbeddfb084c0d10,-0xaaf84e5af867a87ef0,-0x44e9b141348540ae610,-0x16b273cbe2acd62f10,0x1565b6ed209f3af3d0,0x14561732437a79010,0xa9318764899e6f0,-1,-1,1,1,-1,-1,1],
[-0xba4d8b292b76714567ac00,0x68382f1c5dbfd8d61d10,-0xce5556bbc8027967d0,-0x2ded7fb7121d359fb90,-0x18978575dbad046070,0x119acb0007b89a4890,0x13ef473904e8c5430,0xb684ff74e1e8ef0,-1,-1,1,1,-1,-1,1],
[-0xdd2b063cad674abe1e9200,0x63274747a01dea850c50,-0xe369fae0b6cc040cb0,-0x17751cbdec057289310,-0x1c7a512eb6601212d0,0xcca2650e34870b850,0x13e107903c99d3850,0xc5c29004878def0,-1,-1,1,1,-1,-1,1],
[-0xed65a90f7c3941323ce400,0x57380b4727d6f08f1690,-0xe2bcf1d47cc3616a10,-0x64c90e0d5fec03c590,-0x21caccff1410434230,0x6d830a915065dff10,0x14684fcefb3faec70,0xd66dff1822fbef0,-1,-1,1,1,-1,-1,1],
[-0xdb699c613a8c0f9a231600,0x43a9b1f8d2359ad48ad0,-0xc3fcf752ea5526f770,0x6dd296218b645abf0,-0x27c0fcabfa8504a290,-0x5cac6bf36a867730,0x15d481ddbb9968090,0xe7f83caa0f01ef0,-1,-1,1,1,-1,-1,1],
[-0x95f7ba0985657b05828000,0x27402e90960cecc0d110,-0x7d77f1659abe0570d0,-0x82d271a0c9e5448790,-0x2d87dd74d5cf3c1bf0,-0x8e3cf3b1737e7d270,0x18851e065bd2bf4b0,0xf9d92fd497e9ef0,-1,-1,1,1,-1,-1,1],
[-0x9b573e0c6cc58b52b3a00,-0x415b5a69fabb65cbb0,-0x3322f401562dfe030,-0x242f509e5ad2f5b8910,-0x3272430c117f2bb650,-0x129a032f3e0acb2ab0,0x1ce486b474ba3e8d0,0x10bb8f30a6ef1ef0,-1,-1,1,1,-1,-1,1]]

private def poly_root07 : List (List ℤ) := [[-0x1b89133e786a93f4ef3f20,-0x71ca4bfcc850ed7ecf1,-0x13c84fe4c571172c49,-0x328597814b5e332f063,-0x1ecc20077fdf8a7eff,0xc95a4bf7089870ddf,0x16d3f35e26d310807,0x9bb2b8e7642dd3d,-1,-1,1,1,-1,-1,1],
[-0x1deaaa67d4e4d7c8a8dd88,0x7f0561b1f8b3b7b3a8f,0x14d03207530e71017,-0x4319c127f0e247434e3,-0x237c634a0844a3a3df,0x104b88e8c291a2fd1f,0x177a195d8b585c127,0x9366b7252ff273d,-1,-1,1,1,-1,-1,1],
[-0x211f312fa152c22c43a760,0x199cbcfb28493682824f,0x6d390972102e08a77,-0x53ea0452988c60fd463,-0x24d358e4278f2fc13f,0x149292f695c211a3df,0x177f4503a0795e247,0x8e4a046a9606d3d,-1,-1,1,1,-1,-1,1],
[-0x263fb792a6a9e5816a7dac,0x2cd5197b06a800f04a8f,-0x35402ba8051c982e9,-0x61d3e37f9db17ca0ce3,-0x234e5e623f5998bf9f,0x18233e920b999f711f,0x17290381d96774a67,0x8c1800d4eefe83d,-1,-1,1,1,-1,-1,1],
[-0x2ee5cd32f75ced154fef60,0x404b8816aca843c776cf,-0x1bf99a9fc13ab65549,-0x6a12e756a4da65e0263,-0x1ff5a705ba13280b7f,0x1a6ac117f63a2937df,0x16a11335153b99887,0x8ca948c85316d3d,-1,-1,1,1,-1,-1,1],
[-0x3d11405ddd8417897b0b68,0x528ed6b8e4575130de0f,-0x40813d6fc8028bb529,-0x6abb70492f342b324e3,-0x1c01deeb32ae7e635f,0x1b465343f102da011f,0x15fe6ff747b2fc5a7,0x8fec60c3ea1df3d,-1,-1,1,1,-1,-1,1],
[-0x52c079af7769c9ffec3700,0x62283589a8a808ede14f,-0x6cf9dc3bda9d215209,-0x630b26290bce7beb263,-0x1898663d54a3dce5bf,0x1acd2ee02b5ce281df,0x154e183212aa986c7,0x95d9bce8f27153d,-1,-1,1,1,-1,-1,1],
[-0x71159181549c4b846654e6,0x6db9726060f674d19fcf,-0x9c54ae1e5d738a1aa9,-0x5392061cee0fa0c9663,-0x169c6ffa8c05c70e9f,0x192865a49d3c83749f,0x149b3567443e12a67,0x9e65a69feebc2bd,-1,-1,1,1,-1,-1,1],
[-0x970a53704109f7474b49f0,0x7415b73d28070faa408f,-0xc8aa83972c29b44649,-0x3e370f5b70c5beae863,-0x16934fd39d668553ff,0x1677b6705cd84415df,0x13f652e42d6e2a507,0xa97282c76a1f13d,-1,-1,1,1,-1,-1,1],
[-0xc00a698f9b10ec91e46b90,0x744ec42c4752a903c88f,-0xeb7c76e1f35758c369,-0x261b8f14cd3d1334ae3,-0x189a42a93d4d1010df,0x12c28607cd182e031f,0x137b4d54c53308027,0xb6c5fad7c26993d,-1,-1,1,1,-1,-1,1],
[-0xe321aeef417c61f23e64d0,0x6db09cf70f6fd82df54f,-0xfddd5e33322df2c089,-0xf600bf38dc2dad6c63,-0x1c6bfd2ebef7ea6e3f,0xdf420825c3ee7bbdf,0x1355a5eb8bdeb5f47,0xc6038b67680e93d,-1,-1,1,1,-1,-1,1],
[-0xf357d603aafc7493221e50,0x5fa5a305366af0ee930f,-0xf87164c88b05780369,0x1322e637d036fa141d,-0x21744c37f22c74f99f,0x7e268928a4e87041f,0x13c2e3d322b40ce67,0xd6aefa7b037c93d,-1,-1,1,1,-1,-1,1],
[-0xe0eb8c84760ac1f6c035d0,0x497d13d1e4dd6c49c64f,-0xd3312fb909c98ac349,0x697e369bc84cab1d9d,-0x26f0123847d13f987f,0x5e19d2eeaaf467df,0x1512ae9e8b9660d87,0xe839380cef8293d,-1,-1,1,1,-1,-1,1],
[-0x9a699efebb0383a45c91d0,0x2a0de4579a95b7c9c00f,-0x84ddf3720740ddbaa9,-0x3e7e7007cf252f52e3,-0x2c17ed795511e2885f,-0x8b43cbd0b8446e0e1,0x17a44c6d04b638ca7,0xfa1a2b37786a93d,-1,-1,1,1,-1,-1,1],
[-0xc3e497b9c660d20b79dd0,-0xd00e29ec5fa250abb1,-0x213decd5028832509,-0x222556835e7a63ec263,-0x3053d28ecccae61abf,-0x133b60e1fab0ef6e21,0x1be12e76741f5cbc7,0x10bf9ee6d4f7293d,-1,-1,1,1,-1,-1,1]]

private def poly_root08 : List (List ℤ) := [[-0x228a140d1cfcc0b60127c0,-0x68d6d54057e221c2a48,-0x12a508805c63c94708,-0x35fac9bfb9145937058,-0x1df5e02be4b78dc738,0xd86d0856488290338,0x169a8a3e69afee778,0x9ca1eba41f760a8,-1,-1,1,1,-1,-1,1],
[-0x24bbb78387f820b4019900,0xb70389af918fc5811b8,0x10a0ee35c6032178,-0x482269fa9b7bbe83858,-0x223d62e0c3cf506eb8,0x11584c5bc95e4a7038,0x173a019e3dcf8c5f8,0x9455e9e1eb3aaa8,-1,-1,1,1,-1,-1,1],
[-0x27b428c114c702032119c0,0x1fc1b2d8cca3c41288b8,0x12dd32eb7ce46a5f8,-0x58cf0848d0430f88c58,-0x2349874d81c367e238,0x1585c10053183d4938,0x173e0b3711504e878,0x8f393727514f0a8,-1,-1,1,1,-1,-1,1],
[-0x2c9fb445ab306e74bf7920,0x35395b4df1841ca77eb8,-0xe87b38622a98ff888,-0x653edccef0336ccdd58,-0x21b09e6d733778a4b8,0x18ed95209ec8eca138,0x16e8178a9113cb9f8,0x8d073391aa46ba8,-1,-1,1,1,-1,-1,1],
[-0x3527a847d39dff4b0569c0,0x4a743823a004c593fcb8,-0x2d06743f99085fad08,-0x6b20dc6e1390b23c058,-0x1e7d65101f65ca5d38,0x1b14369ce226f31f38,0x165effa4c3964e978,0x8d987b850e5f0a8,-1,-1,1,1,-1,-1,1],
[-0x43561c996f9849f4ea3000,0x5df1c63d8e08b3d301b8,-0x56ef30bd3ab2269488,-0x69015242b7325ef7c58,-0x1adc003ff3cd700cb8,0x1be24a4f18efd04438,0x15b7e5c003a15cff8,0x90db9380a5662a8,-1,-1,1,1,-1,-1,1],
[-0x592d19ca5caddecc850ec0,0x6e32124c5afe2f9180b8,-0x87ac576524e16b6008,-0x5e8e98949c430566458,-0x17dc94b88f12bdd038,0x1b7148dca9ad380d38,0x14fecd621dc81e278,0x96c8efa5adb98a8,-1,-1,1,1,-1,-1,1],
[-0x77cb028214399a8d792070,0x79d418dbcee6a46aa338,-0xb9b03eb4c85ef76708,-0x4cb8f19fea0df313ed8,-0x1649c4f2bad093de38,0x19e5adbd395e5630b8,0x143e95a78491ee378,0x9f54d95caa04628,-1,-1,1,1,-1,-1,1],
[-0x9e1e392835e14a53ed0a40,0x7fae65c015441695c7b8,-0xe6bf9518de119a1708,-0x35b0809fd942c02fc58,-0x1691614c2c19066f38,0x1755dda16586de3738,0x138800718f3768778,0xaa61b58425674a8,-1,-1,1,1,-1,-1,1],
[-0xc77f013e1a095a47e97740,0x7edbeb451cbd2f6fb3b8,-0x108356a19315fae7488,-0x1cc463833016764fe58,-0x18bd95d12263ea40b8,0x13bce9641c25c1ae38,0x12f7712cb6d633ff8,0xb7b52d947db1ca8,-1,-1,1,1,-1,-1,1],
[-0xeadd61da398b65af484940,0x76b709834448d3c870b8,-0x1172e35c4e75c1b6208,-0x625edb2d6a9fe33058,-0x1c7ce12dfca9cd6238,0xef852b1491565b538,0x12b90de3c5ffde078,0xc6f2be242356ca8,-1,-1,1,1,-1,-1,1],
[-0xfb1bfba0bc903296c06d40,0x66bcbe3c7eb2365f4bb8,-0x10c87434be9b8876188,0x96cfbad34e27bccba8,-0x2137204edc69e3fbb8,0x8cff78c9057312438,0x130aed54ee880d0f8,0xd79e2d37bec4ca8,-1,-1,1,1,-1,-1,1],
[-0xe849c1993fd31884a64140,0x4e51f5a5154658f66eb8,-0xe09fe3b21c76788508,0xd15639a43477ce1ba8,-0x262dfa336e5970bd38,0x10749e2cccc4c8b38,0x143cfcbdb97658178,0xe9286ac9aacaca8,-1,-1,1,1,-1,-1,1],
[-0xa0b6dceada6a3b01b07940,0x2c64f47b327bee678bb8,-0x8ac9cd890551194288,0x51a4c46a71dad95a8,-0x2aa6f77cf07b30a6b8,-0x88907aef52292b5c8,0x16ae4812c5000d1f8,0xfb095df433b2ca8,-1,-1,1,1,-1,-1,1],
[-0x1082aeaaa05a298b817140,-0x11b2c2fa2996fdcef48,-0x560e9c8bd95ae008,-0x207459933a05aaa3058,-0x2e1d913c8d5d51d838,-0x13d1d2b4496c7afec8,0x1ac74f58446e32278,0x10ce9212a0abaca8,-1,-1,1,1,-1,-1,1]]

private def poly_root09 : List (List ℤ) := [[-0x2b12d0c38ef7b237490ca0,-0x5c6862ba2d02a69eb04,-0x12fbd3bc9ea57b7464,-0x38be469f3041530434c,-0x1cf46f12bf09c696bc,0xe13ce1cea988a7b3c,0x16608f6e29363e9dc,0x9e3d20d4de39534,-1,-1,1,1,-1,-1,1],
[-0x2d01db66bd7b1bd8769840,0xf0e949be2c2cce444fc,-0x35b52c38d124db7e4,-0x4c13b2a16f913de9f4c,-0x20d1288f47e90513bc,0x120392333c73e94e3c,0x16f7bcaab343483dc,0x95f11f12a9fdf34,-1,-1,1,1,-1,-1,1],
[-0x2fbb5147c166caada89da0,0x25d5580c3cd43aa7e7fc,-0x705147a7cbb470764,-0x5c3d537a8eb191ff94c,-0x219d1e9b4ca02cfbbc,0x161d4b7cf5396a5e3c,0x16f908b28b76e3ddc,0x90d46c581012534,-1,-1,1,1,-1,-1,1],
[-0x347adec982424641e4edd0,0x3d4c8798f7482a183bfc,-0x1c518d7e0eebbfa864,-0x66e78a6bc4917f1a24c,-0x2000e06b8672af4fbc,0x19639c6c74a6c95e3c,0x16a1c7579862e0edc,0x8ea268c2690a034,-1,-1,1,1,-1,-1,1],
[-0x3cf4ffdfc086375a7f3da0,0x5402c5ae2ba7c8757cfc,-0x40661d97e8df601564,-0x6a3d241dd312c9cf74c,-0x1d04e60c56f75040bc,0x1b710e6797e5fc3d3c,0x1615ec5507e6db5dc,0x8f33b0b5cd22534,-1,-1,1,1,-1,-1,1],
[-0x4b39a1d1883b14cfde8fc0,0x686f1ad8bd6e3208f3fc,-0x6f2cda34a530256c64,-0x65465bb62322a512f4c,-0x19c59ce809620a11bc,0x1c3911de1ee154ec3c,0x1568c0459bd8aebdc,0x9276c8b16429734,-1,-1,1,1,-1,-1,1],
[-0x614ae8c7afb61a5d214420,0x790f77989b4b032679fc,-0xa37bffc17b07707d64,-0x58227ed7f851b16a54c,-0x173c125f89deb9d1bc,0x1bd724704e295e383c,0x14a54bcb4b81ae5dc,0x986424d66c7cd34,-1,-1,1,1,-1,-1,1],
[-0x804198114dec7505721338,0x848729402e2b9f98e67c,-0xd75a6ede420bd82d64,-0x441f32fa0352d16dfcc,-0x161987fbaabb1d9d3c,0x1a6b425084ee4cf7bc,0x13d6239d2dd4eda5c,0xa0f00e8d68c7ab4,-1,-1,1,1,-1,-1,1],
[-0xa700b326ef38cfc882fbe0,0x89b73a441edc22e2e0fc,-0x1044e9a507a0577e264,-0x2bb05c789ac8834974c,-0x16b43cbd0f1eac16bc,0x1802c80a7e8edecb3c,0x130c4030a042e3ddc,0xabfceab4e42a934,-1,-1,1,1,-1,-1,1],
[-0xd0cef2bf7ed323b30caa60,0x87cab65e9b10ebbd8cfc,-0x123a54aa3fd3272ace4,-0x124ba7cce1c86eefd4c,-0x1903b710d30eccc5bc,0x148ce9daf73e7fb03c,0x12648bb29e0eb69dc,0xb95062c53c75134,-1,-1,1,1,-1,-1,1],
[-0xf4836f588b4bccee7fdf60,0x7e30cae942a9b53e87fc,-0x12e9d9c66044563e364,0x3d54aaedc832747ab4,-0x1caadaf0087df90bbc,0xfd9e5c26b448fa63c,0x120bd1063c09761dc,0xc88df354e21a134,-1,-1,1,1,-1,-1,1],
[-0x104de0f7e10ed99e9785d60,0x6c7ebbd0e5ff300eb0fc,-0x11e679de7230775e464,0x1209180554b457e8eb4,-0x210e17b021244d5ebc,0x9a4157da856a1a53c,0x1240b67d3c97969dc,0xd93962687d88134,-1,-1,1,1,-1,-1,1],
[-0xf1bd4522b24ffef48ce360,0x5233a5863e0c0e1b30fc,-0xebe2f170e497d7b364,0x139e288e9f154dd9cb4,-0x2573f90a5ce01278bc,0x1a2058ee88f8d253c,0x13536effafe4f21dc,0xeac39ffa698e134,-1,-1,1,1,-1,-1,1],
[-0xa92cfe0242380208cfbb60,0x2e58044ec742732a3bfc,-0x8f0ad8dbae424a2564,0x4529a129037084cab4,-0x292e66e0545cc62bbc,-0x85f497dd17ad489c4,0x15a2cc57942b9d9dc,0xfca49324f276134,-1,-1,1,1,-1,-1,1],
[-0x16ec562bb4119b34c36360,-0x10d06a718214342fe04,0x202f08e701982ae9c,-0x1f267a434134868594c,-0x2bcadf43b7bf2b89bc,-0x145ad268660165d7c4,0x19965d5569f1dd1dc,0x10e84565ac97e134,-1,-1,1,1,-1,-1,1]]

private def poly_root010 : List (List ℤ) := [[-0x353486e8370679fcd77630,-0x4d19d70d616c8ce00d8,-0x14cfee91510d829118,-0x3a9946b4640e2351588,-0x1bea0bb92c72bb58a8,0xe3c928f9a5dd48b28,0x1628e8f6f5940f268,0xa081e56eb07cf78,-1,-1,1,1,-1,-1,1],
[-0x36d19155feb4f65d3e99f0,0x12b1da69ecf577163628,-0x8d6c261c0b67a9cd8,-0x4eb8746dbe657c37688,-0x1f5c0ff9cf4d44db68,0x124da9918c9fc31aa8,0x16b5ff191c9911aa8,0x9835e3ac7c41978,-1,-1,1,1,-1,-1,1],
[-0x394c864d6a054730d72c30,0x2bb2a039fd3176e40aa8,-0x1179376cda1c4a5c98,-0x5e0e216c55bff822f88,-0x1ff19c3e925516ac28,0x1659cac1a04f0f2428,0x16b2c098e08a13ee8,0x931930f1e255f78,-1,-1,1,1,-1,-1,1],
[-0x3deb64b55aab1524326050,0x44e25f2f04229efdc928,-0x2c37e924a6d146de58,-0x66bdb9935eabf6e5588,-0x1e5f800c5aa660f5e8,0x198625173eeaf6f6a8,0x1658649861a91e228,0x90e72d5c3b4da78,-1,-1,1,1,-1,-1,1],
[-0x4668a38bf0d08036224430,0x5cc7d32ffbfe7962eaa8,-0x5574d4ba0558192218,-0x67724469b98cfc70188,-0x1ba7c8f322d2a987a8,0x1b82408030ef693d28,0x15c7f981f5391d368,0x9178754f9f65f78,-1,-1,1,1,-1,-1,1],
[-0x54d57e9c865c15d0cd3ef0,0x71d81fa59e41602fba28,-0x8874518e11e76376d8,-0x5fb0737d2b0bf977688,-0x18d49612cb6273a668,0x1c4bb8795e420850a8,0x1512ee50c41c42ba8,0x94bb8d4b366d178,-1,-1,1,1,-1,-1,1],
[-0x6b3123aa2f4a89191c0b30,0x8295bac4ec103ed672a8,-0xbf8bece519cee42398,-0x5005d32cc8df5717388,-0x16c68cb540462e0328,0x1bffd5bd9060895628,0x144350c2f0520dfe8,0x9aa8e9703ec0778,-1,-1,1,1,-1,-1,1],
[-0x8a8db1a73052af52044940,0x8daee5bcf936587b4d28,-0xf46c8dc7c077ce10d8,-0x3a181e42e252752f308,-0x161539840af4ee8468,0x1aba2c34edd2486828,0x13636b2a353949aa8,0xa334d3273b0b4f8,-1,-1,1,1,-1,-1,1],
[-0xb1c412b0b86e814bd485b0,0x9215aa2b229005dcf628,-0x1207545fefcfa102718,-0x2097b4c6abf44b29988,-0x16ffa9df68f78392a8,0x187f624fe65eeb0b28,0x12846c8ff67a49068,0xae41af4eb66e378,-1,-1,1,1,-1,-1,1],
[-0xdc0cbed059479b2b1010b0,0x8f0b5538d8b35d32e228,-0x13cfc351797404416d8,-0x718366df5d4dae1488,-0x196b88dcfe9e629768,0x153346f8478bea2ca8,0x11c3c5e1b17db02a8,0xbb95275f0eb8b78,-1,-1,1,1,-1,-1,1],
[-0x1002a3b936a96d268b802b0,0x841968c627a7b66af8a8,-0x1437ae259cbb3fd3e98,0xe2dbee8cc46daa5478,-0x1cf10b743da0fb5e28,0x10995b4330e2dcec28,0x114ee6dac554124e8,0xcad2b7eeb45db78,-1,-1,1,1,-1,-1,1],
[-0x110bd597309192d6440cab0,0x70f1fb04247cfe300d28,-0x12d8b72a1bc6c306358,0x1aaeac4be152aefbb78,-0x20f1f75e9764f806e8,0xa5ef50e9f825d6da8,0x1165056084f2b1728,0xdb7e27024fcbb78,-1,-1,1,1,-1,-1,1],
[-0xfd742d0c1f21fd217fa2b0,0x55317ce26993ca229da8,-0xf4a41f0556d76cf018,0x19ef29f2c8a34ece278,-0x24ba103192abf139a8,0x22e1fb5487b60f528,0x12569a0587a9aa968,0xed0864943bd1b78,-1,-1,1,1,-1,-1,1],
[-0xb40f1acfdfa743269346b0,0x2ffbdfb2ca6720ad4e28,-0x917e513454dba070d8,0x7f4ba398f68a178378,-0x27a73638dc661e4a68,-0x8379ffc8683237558,0x14823c692bb7d9ba8,0xfee957bec4b9b78,-1,-1,1,1,-1,-1,1],
[-0x1fd8f6f84ed0b6353b4ab0,-0x90ed99985719216758,0x4e93580ff9ae30268,-0x1e3e890d496d1009788,-0x295782966b6888fd28,-0x14d77f6848b07099d8,0x184e8a283ee0c0de8,0x110c91af49bc1b78,-1,-1,1,1,-1,-1,1]]

private def poly_root011 : List (List ℤ) := [[-0x40e8a371c8b58bef402108,-0x3b86a76f4824d46ee4a,-0x1810225182d64b9cba,-0x3b6876034208da7427e,-0x1af784c7e51cf86716,0xe05090bd802636bd6,0x15f6498d13de4fa66,0xa36d298188573c2,-1,-1,1,1,-1,-1,1],
[-0x4227871753b80818247c18,0x1640aedb42f78001dab6,-0x102a9c8483d76013fa,-0x4ff15212ee0182b597e,-0x1dffcab0548aa6d3d6,0x1239da4f8ddc43a056,0x16775d2322066c6a6,0x9b2127bf541bdc2,-1,-1,1,1,-1,-1,1],
[-0x4466fedc07bb2439e86b88,0x313541e635db2ae64436,-0x1dcc803f846566273a,-0x5e310150e608decd67e,-0x1e66ed4c0a96efcb96,0x163de3e8b04ab08fd6,0x166da8a91bdff6ae6,0x96047504ba303c2,-1,-1,1,1,-1,-1,1],
[-0x48f18a425abd021c48fd00,0x4bd01deb55eba38e5db6,-0x3dae3bb0eef7577dfa,-0x64c6a1e009ae134b47e,-0x1ce8ae790ac74915d6,0x19573213f9a51d2156,0x160e46915b5d2f626,0x93d2716f1327ec2,-1,-1,1,1,-1,-1,1],
[-0x51822cf90f529d48315b88,0x6496489d8957e5cbff36,-0x6b80d62bf09b48d4ba,-0x62de2349bb245d1487e,-0x1a7d2ccf7e0838f616,0x1b492e4961980e2fd6,0x15775ff55d2454766,0x9463b96277403c2,-1,-1,1,1,-1,-1,1],
[-0x60272f6db2305200eedad8,0x7a013387d09e32f237b6,-0xa1f77b65ac11008a7a,-0x587601e71962464d77e,-0x181a35041402cd31d6,0x1c1afe8a5bd2f47456,0x14b88a30b123ed7a6,0x97a6d15e0e475c2,-1,-1,1,1,-1,-1,1],
[-0x76da6b70e46f2de03bb3c8,0x8a9e0c5a3bbea1cffc36,-0xdafd264dcc647d263a,-0x4684a62c8b713bb087e,-0x16873762983fd48696,0x1beb7ccbdda702f3d6,0x13dad81da411a5be6,0x9d942d83169abc2,-1,-1,1,1,-1,-1,1],
[-0x96a760afd7ac42340cfc04,0x952c2080578df7378eb6,-0x11003d06f1e022488fa,-0x2f00683fe45532073fe,-0x16422ce6d2d7623f56,0x1ad1eba6e218db30d6,0x12e849a895b7ff2a6,0xa620173a12e5942,-1,-1,1,1,-1,-1,1],
[-0xbe5f63e53c836f57b32328,0x98b44c643bf9b97c14b6,-0x13a5a8ac4d53e5480ba,-0x14cd384166f40b7927e,-0x1773b779cc6b239916,0x18ca8d7a23e6e85fd6,0x11f2446eeff729066,0xb12cf3618e487c2,-1,-1,1,1,-1,-1,1],
[-0xe93140ee134ad89545bf68,0x94936ec1640e714ed4b6,-0x15377e4f1294a0d70fa,0x46d14500e9b939b482,-0x19f0c8d98d2a0ea5d6,0x15ae4327c50642de56,0x1116c01eb25d45ea6,0xbe806b71e692fc2,-1,-1,1,1,-1,-1,1],
[-0x10dd06dfd7f054eb2a273e8,0x8871d86a78910a659236,-0x1552607c1ea8e6fc53a,0x1880cfaf68f45089982,-0x1d481bb16e9bf25d96,0x113457999b17f52bd6,0x1083d14b863a6c0e6,0xcdbdfc018c37fc2,-1,-1,1,1,-1,-1,1],
[-0x11ec31b153f14b2c3a8bae8,0x7421b0e535fc46537fb6,-0x1397de7efbb68c4e1fa,0x2309dafe0f0d574e082,-0x20d9ca6917f36f8cd6,0xafd9d36d8587ba456,0x10793d6e4f14ab326,0xde696b1527a5fc2,-1,-1,1,1,-1,-1,1],
[-0x10b8765ed319ac81d685de8,0x575e483f96b333fe3e36,-0xfa9ef6049240cc48ba,0x1fcb671c944718ddf82,-0x23f74f303ca4e25016,0x2a80275c88b583bd6,0x1147c2c42b6063566,0xeff3a8a713abfc2,-1,-1,1,1,-1,-1,1],
[-0xc18a531d3b4c559fb065e8,0x31664e816a399e1861b6,-0x9210b0562bf305a37a,0xb190ec72571db1de82,-0x260a38cd3500c3cbd6,-0x8163d4ba69b6c85aa,0x134dbec1d961377a6,0x101d49bd19c93fc2,-1,-1,1,1,-1,-1,1],
[-0x2b8cd88023a59f51dc4de8,0x6ae91d8243630af236,0x84483feea774f93c6,-0x1db7b6729699953707e,-0x26bfdfb488900bd096,-0x154ca77dda0dfc082a,0x16f0ddd07417e79e6,0x113b45f07739bfc2,-1,-1,1,1,-1,-1,1]]

private def poly_root012 : List (List ℤ) := [[-0x4e08f794b8e4479fc839ec,-0x28463f19401f4c26498,-0x1c96ced985856334d8,-0x3b1d6489fb737e0f948,-0x1a3a7ce0a1333429e8,0xd73e5e9e1d3f496e8,0x15cb6db1cd70eb4a8,0xa6faed0408c6db8,-1,-1,1,1,-1,-1,1],
[-0x4ee0b90b5272a62570c3ac,0x19a2563d98847d22cb68,-0x190985d17022ca54d8,-0x4fb58a41e19737d4548,-0x1cda02b710415ba8e8,0x11cd606629faac78e8,0x163e84c5a282b8fa8,0x9eaeeb41d48b7b8,-1,-1,1,1,-1,-1,1],
[-0x50e9514efc714022e47fec,0x363a2da9eddb5a5b3b68,-0x2b87e46b415ec2ecd8,-0x5cac1eec02fa8d22d48,-0x1d18661b91de1f45e8,0x15cd69e675020ddce8,0x162c605bb20b61ea8,0x999238873a9fdb8,-1,-1,1,1,-1,-1,1],
[-0x556b9e43c76018cdb3c70c,0x51ecf391f29ca0136168,-0x5016aa1a3987024fd8,-0x611cb8aa3498ae8f948,-0x1bb3b5e63b95879be8,0x18d93cad1530723de8,0x15c5fe368fad5fca8,0x976034f193978b8,-1,-1,1,1,-1,-1,1],
[-0x5e1ded442a2d2710af5fec,0x6b43c8ff1fab9b155d68,-0x81cc3aed5d63d3f2d8,-0x5cb178c05b95d323548,-0x1997371fa68686f9e8,0x1ac706be7541921ae8,0x1526a21edf72418a8,0x97f17ce4f7afdb8,-1,-1,1,1,-1,-1,1],
[-0x6d07ea7c5a5e5b1a37e0ac,0x80c23899ab804f2f0368,-0xbae21f67b870514dd8,-0x4fdd15bb8e64d6ccf48,-0x17a2eb1fe32849e0e8,0x1ba6d817f87d2a84e8,0x145c07d09854e4ba8,0x9b3494e08eb6fb8,-1,-1,1,1,-1,-1,1],
[-0x841cada2c50ac0af2f36ec,0x9105ddc5fe4032da7b68,-0xf4f0e04dd370fc60d8,-0x3bf70af6a3f5d6ac148,-0x1684bcc87fbbc63de8,0x1b98e20866ee3fe8e8,0x136e474231c120aa8,0xa121f105970a5b8,-1,-1,1,1,-1,-1,1],
[-0xa46242719d96100839e47c,0x9ae4916ef7753192eee8,-0x12943a3550662759158,-0x233cede478557ae88c8,-0x16a1a05fb928110f68,0x1ab02cd49d3cd75568,0x126715faafed2e828,0xa9addabc9355338,-1,-1,1,1,-1,-1,1],
[-0xcca6226452863e19a03d6c,0x9d8314e02e33e73ebb68,-0x15130eda14cba0594d8,-0x8bbe9882e249dcad48,-0x180cf192ee000225e8,0x18e0e8d337abff7ae8,0x1158102b82f1198a8,0xb4bab6e40eb81b8,-1,-1,1,1,-1,-1,1],
[-0xf8131a85e82e557989746c,0x985e331354820718a168,-0x16665f0fe42f1b41cd8,0xfda9f7c4bb000368b8,-0x1a8c5b266b6fadaee8,0x15f98029efbe02a6e8,0x105fb4432c8082da8,0xc20e2ef467029b8,-1,-1,1,1,-1,-1,1],
[-0x11d53de2be8faffae99426c,0x8b4050d3e6cde0816768,-0x16311c8bff459a3f8d8,0x226e49db289047c06b8,-0x1da693d8abd03b39e8,0x11a58e5764009af8e8,0xfacbbada02b03aa8,0xd14bbf840ca79b8,-1,-1,1,1,-1,-1,1],
[-0x12ed8b4641fbfda275af66c,0x761d641c5047f4236868,-0x141de0b3820286d62d8,0x2acbc126d9c9ed7f3b8,-0x20bb3bff1ea0a1e6e8,0xb79e2b401830210e8,0xf7f7b775207797a8,0xe1f72e97a8159b8,-1,-1,1,1,-1,-1,1],
[-0x11befaae00dca275cf0ba6c,0x58cf4b0facef8bd18568,-0xfda214ac9cc42f2ad8,0x24fca78f0faa7901eb8,-0x2322276291a1d16de8,0x308b314c677b576e8,0x1028f787e7ae874a8,0xf3816c29941b9b8,-1,-1,1,1,-1,-1,1],
[-0xd1a911d20952d5fd35da6c,0x32ac7af35223478af168,-0x90be70bb803e0f75d8,0xda8556658ba7fcf6b8,-0x24505ee152d4cfaee8,-0x802dc456a7c370518,0x120753297f68971a8,0x105625f541d039b8,-1,-1,1,1,-1,-1,1],
[-0x3a23af53231500bff2da6c,0x1f2ff8b4686920d4f68,0xbf238e64b061b3b28,-0x1d858ff7e84d9afd548,-0x2401255d23195279e8,-0x15c2b6472ec25fb318,0x157f49918173a6ea8,0x117422289f40b9b8,-1,-1,1,1,-1,-1,1]]

private def poly_root013 : List (List ℤ) := [[-0x5c48d733c9698ced695c42,-0x13eaa2820a15d4df2e4,-0x2229ee60d2dce93444,-0x39bf312022ca22d53ec,-0x19cc0d18b61fd84ddc,0xc91b04ca5208317dc,0x15ab533282ef2a27c,0xab25fd2fff82194,-1,-1,1,1,-1,-1,1],
[-0x5cb3895138e8b8bd398ae2,0x1cbee848d2fcea656d1c,-0x23107664a09e574cc4,-0x4e1318a44f01e0c13ec,-0x1c03535446260c771c,0x110e9bbc08b6edcddc,0x160e7232f869adbbc,0xa2d9fb6dcb46b94,-1,-1,1,1,-1,-1,1],
[-0x5e8a835376cb0083a43542,0x3a9fcd30afeefab5721c,-0x3a207306df08c70344,-0x599bede0fcfccda6cec,-0x1c1c084506605dd1dc,0x150cb0ca11def4605c,0x15f1e247f7207a4fc,0x9dbd48b3315b194,-1,-1,1,1,-1,-1,1],
[-0x630f06e303e870286c07f2,0x571243b01d2ebf4e7c1c,-0x62c36b702adb193304,-0x5beefae12db85e5a6ec,-0x1ad2839be8c0aec61c,0x180ea87ef1e488da5c,0x158284844c664253c,0x9b8b451d8a52c94,-1,-1,1,1,-1,-1,1],
[-0x6bedf855e158b4edb34542,0x70a8edcb519faf2b869c,-0x978e97abdaa5cad5c4,-0x552ecb7497a7717e9ec,-0x1902d8c3ba9c2903dc,0x19fc586dca7134d2dc,0x14d8b75fc3a7e5b7c,0x9c1c8d10ee6b194,-1,-1,1,1,-1,-1,1],
[-0x7b25a5f5a8d122236baa62,0x85f6c71153f175cc969c,-0xd25bb18e855afd7a04,-0x463a27cc9435d4bfbec,-0x1776489bac7c71bd1c,0x1aee1a0752337faadc,0x14005cf6baec980bc,0x9f5fa50c8572394,-1,-1,1,1,-1,-1,1],
[-0x92a219780758435b26b7c2,0x95af06dd1f2814e1631c,-0x10c8a5deb921b550944,-0x30bfb5f1982d6553aec,-0x16c15d4fcb7b98e7dc,0x1b053c13cad692bf5c,0x1300925bd4565c9fc,0xa54d01318dc5994,-1,-1,1,1,-1,-1,1],
[-0xb3664e678c41b0befbba1a,0x9ec2e693d49a70d1af9c,-0x13f57930678396392c4,-0x173942797e647b7146c,-0x1730fbd583e94b379c,0x1a50a37effcbf4cedc,0x11e2c2b0b88723dbc,0xadd8eae88a10714,-1,-1,1,1,-1,-1,1],
[-0xdc40bf5999c91948dbb182,0xa077444324383a8cd01c,-0x16438612c566d5bcf44,0x32e4f1913e2af8c414,-0x18c4b69244f7ce7ddc,0x18bcc0a1056935d1dc,0x10b8c0baddced507c,0xb8e5c7100573594,-1,-1,1,1,-1,-1,1],
[-0x1085ec11874072eeb14b402,0x9a6c1a0313e82909ce1c,-0x1752582628832c31244,0x1ac76be5e981f0a1e14,-0x1b34acb25d2f50211c,0x160dfe2e6fdb6485dc,0xfa191a948068fbbc,0xc6393f205dbdd94,-1,-1,1,1,-1,-1,1],
[-0x12e68e8f71b0c3f51156902,0x8c8fc27e4ecf74e1a61c,-0x16cc51616e049db5d44,0x2b9990c4cf76c08d314,-0x1e0141b627660d59dc,0x11e4cefab97226ea5c,0xecc93c034fd702fc,0xd576cfb00362d94,-1,-1,1,1,-1,-1,1],
[-0x140bde86f217ef755e33b02,0x76f803042553886d151c,-0x1465fedbe2f567e4984,0x31ab60793701c76ca14,-0x208af8bb9ffbdce51c,0xbca7fb78fc44eef5c,0xe7aab9fa95b21a3c,0xe6223ec39ed0d94,-1,-1,1,1,-1,-1,1],
[-0x12e7a452d6e83448fc1dd02,0x599ad38766a6d6cf6d9c,-0xfd8fcf4dbd96217cc4,0x2954109ba076aee3614,-0x2230bf0a7a17a1dbdc,0x345f1dbbf2fc494dc,0xefd22d9d1dc8a17c,0xf7ac7c558ad6d94,-1,-1,1,1,-1,-1,1],
[-0xe445ad5bd482b1aa42c102,0x33e0dced3cb1cc57eb9c,-0x8d94127c5ea6bd5d84,0xf932cd087548b0ce14,-0x2272f168cca52f5f1c,-0x8089b238bc9614524,0x10b1e28e2cceda8bc,0x1098d6f8013bed94,-1,-1,1,1,-1,-1,1],
[-0x4b805318989ac30f631d02,0x40ba60f3328caa2ff1c,0xfc6024839a7b144bc,-0x1d94501b77c0d5742ec,-0x211967be6ed224c7dc,-0x16458d1c75c4bc1ea4,0x13fcb4be6fad4effc,0x11b6d32b5eac6d94,-1,-1,1,1,-1,-1,1]]

private def poly_root014 : List (List ℤ) := [[-0x6b2fae3d2f40c38681f643,0xfcecadc387169ec48,-0x287aedb9ba2463e7f8,-0x376a74aaae0f07b57e8,-0x19bfc237f7c96d2348,0xb6800a8afc2d5c388,0x15996a59eccc22388,0xafe7c774609cc18,-1,-1,1,1,-1,-1,1],
[-0x6b2a6349433b9468c1b503,0x1f7f4107b47c22d405c8,-0x2dc71d8a4e00abce98,-0x4b2e2b38d1f36959668,-0x1b8e94ba6cf88fa868,0x100472a182a4ae05c8,0x15ea9ded2d3636ee8,0xa79bc5b22c61618,-1,-1,1,1,-1,-1,1],
[-0x6cd4b9e81c31bca79f7443,0x3e45fdef5f475973bd88,-0x48f81bb6fec2156938,-0x55323d6dd22a5297ee8,-0x1b82139196f5359488,0x14001174d691bf4d08,0x15c1af2745a202648,0xa27f12f79275c18,-1,-1,1,1,-1,-1,1],
[-0x7162fc0101f296e911cfe3,0x5b1ba06d8f32079048c8,-0x74f7d548f1724ba458,-0x557fb35c4d95e425f68,-0x1a517509baed8ed6a8,0x16f965b102f2463048,0x1547626b3d126fca8,0xa04d0f61eb6d718,-1,-1,1,1,-1,-1,1],
[-0x7a74e2debbf9fdfd6a2843,0x74a13bf39d1fd4117588,-0xabf637f001289c2578,-0x4ca8fdd016fae2ab9e8,-0x18c7ce10f6525a91c8,0x18e8cf7a243c3ad288,0x149130e00657b0108,0xa0de57554f85c18,-1,-1,1,1,-1,-1,1],
[-0x89fdcb7daa7e1ca679fe03,0x897e178d6f3aad60a9c8,-0xe788a93c2b5b3f9d98,-0x3bee8318d439a00ba68,-0x1797266c5c500956e8,0x19ee512ba8536cdcc8,0x13a9230266854cc68,0xa4216f50e68ce18,-1,-1,1,1,-1,-1,1],
[-0xa1e3b1c331357b0eb59f43,0x987f9f2092d98e5b9588,-0x120f0527fda4bea17b8,-0x254a542845411d598e8,-0x173b3a0de3b116b308,0x1a2c1d26f1697e2408,0x12955b012a73753c8,0xaa0ecb75eee0418,-1,-1,1,1,-1,-1,1],
[-0xc32a25093b2fba379e0e13,0xa0b68338b22467c20f08,-0x15174a647b4895bf7d8,-0xb660a6c7a2415328e8,-0x17ea33113ce821c0a8,0x19ad0bf9c6df953ac8,0x115ef9989f2fd11a8,0xb29ab52ceb2b198,-1,-1,1,1,-1,-1,1],
[-0xeca67f877a7facc15ec7c3,0xa18affc48e46208890c8,-0x172bf8454987fac5ef8,0xe823131c04861d2818,-0x1991a7e5a8004c6c48,0x185620074baba12d88,0x10180822414223a88,0xbda79154668e018,-1,-1,1,1,-1,-1,1],
[-0x1198faf6e35d934c0f594c3,0x9ac24226a6fd9f78d0c8,-0x17f2861046b1105a898,0x24cc75c3f5dceaea398,-0x1bde292ae232691b68,0x15e23bde31c307a9c8,0xee0128d96a90afe8,0xcafb0964bed8818,-1,-1,1,1,-1,-1,1],
[-0x14092a69526566cf08988c3,0x8c6ee6fcb85ed089e888,-0x171dbd51660308cb638,0x33aabfd65b37015a918,-0x1e4baac742dd7e6588,0x11e73066e20c96cf08,0xde71bf7277326548,0xda3899f4647d818,-1,-1,1,1,-1,-1,1],
[-0x153ffb28b6c2a56fbf85ac3,0x76c68801379498598548,-0x146ccfab764792bbd58,0x37666c93110f6f8d998,-0x203d13bd1fa1288ea8,0xbe34814505b93e948,0xd6e989288d8eeaa8,0xeae40907ffeb818,-1,-1,1,1,-1,-1,1],
[-0x142bdfbda5e6cbdedad3cc3,0x59d65269f774a82f9808,-0xfa5dfcc34eb9f94c78,0x2caa8a2013686f3ce18,-0x211940458f586072c8,0x352744232f5c05488,0xdc8179c6ebb8d008,0xfc6e4699ebf1818,-1,-1,1,1,-1,-1,1],
[-0xf8fcc3f5f50065198c5ac3,0x35109e271db624f5fcc8,-0x88ad3d278071f43b98,0x10d1fccf8d2bc301798,-0x206bc1b6a3b32f91e8,-0x835be14aad9d23738,0xf514809b76cf9568,0x10e4f39c474d9818,-1,-1,1,1,-1,-1,1],
[-0x5f3ba478bdbfc4ab2e28c3,0x6ad7e65919c138d9088,0x138b88ac63cb32c348,-0x1dc98745b72ee66b8e8,-0x1e07a7bb312dd8ec08,-0x16e4451d43a144b1f8,0x126d02a865a5adac8,0x1202efcfa4be1818,-1,-1,1,1,-1,-1,1]]

private def poly_root0 : Planes := [poly_root00,poly_root01,poly_root02,poly_root03,poly_root04,poly_root05,poly_root06,poly_root07,poly_root08,poly_root09,poly_root010,poly_root011,poly_root012,poly_root013,poly_root014].map (fun p => p.map (fun row => recoverRow (poly_root0Scales.zipWith (· * ·) row)))

private theorem p_root0 : (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 = poly_root0 := by
  decide +kernel

private def t_root0s0 : SignTree := .split .z
  (.split .x
    (.polynomial)
    (.split .y
      (.polynomial)
      (.polynomial)))
  (.polynomial)

private def poly_root0s0Scales : List ℤ := [400222232510464,0x1e78000000000000,0x3ca50000000000000,0x1fa4000000000000,0x17bb0000000000000,0xbdd8000000000000,0x1347f0000000000000,0x16249da000000000000,0xe4037f7fca26e77da4000000000000000,0xff8a966dbd0172ea64000000000000000,0xf59238d1e2cbd6711c000000000000000,0x1785d2281566b0b9c1c000000000000000,0x19ed310af1d51699424000000000000000,0x6465a0f42cc26ccd464000000000000000,0x1b2367fd5159172e849c000000000000000]

private def poly_root0s00 : List (List ℤ) := [[-0x2321054dcad658e72c00000,-0x2ba43b4b223f2357000,-0x34128a81f6d52cdc00,-0x2344b0f49f5f15da800,-0x180f2f0f4f837a4400,0x13ba52bb557462000,0x16ba172ffcfe6fc00,0xa8f5f3fc52bc800,-1,-1,1,1,-1,-1,1],
[-0x24f49bc91469d8cf8700000,-0x44e14181e813bf50100,-0x2f36e2481a57e23100,-0x21dee1d224bb7c4d300,-0x1a7cca5582e55b0f00,0x23c7e80146a2ca700,0x172095f292adfaf00,0xa4cff31b389ed00,-1,-1,1,1,-1,-1,1],
[-0x28f36ed2bcde0f355440000,-0x59489a267b17f997900,-0x29bc95026b07d3fd00,-0x2241874b5625ec20f00,-0x1c8c3151c357ccab00,0x3db06640c5963e300,0x1755201ecaaaf3b00,0xa175c5fc0515100,-1,-1,1,1,-1,-1,1],
[-0x2f7f9890a7b76f226030000,-0x687d60ad719c6cc65a0,-0x241ab5fae941b6c8a0,-0x241bca33c5af0f9cae0,-0x1e177ad8bca089fc60,0x5c73949ce02998460,0x17640074a0e154160,0x9eded8a26331b20,-1,-1,1,1,-1,-1,1],
[-0x39144bc9da4037cdc250000,-0x725f34e45ef24e92e40,-0x1ebf2147d3e115a040,-0x270e9beec5d1b71cfc0,-0x1f0edaaf09d65c9bc0,0x7c3cd4aba2b42aec0,0x17573c8d3ffd355c0,0x9d046ad66a01c40,-1,-1,1,1,-1,-1,1],
[-0x464581969068e4475310000,-0x7703fa9400cc48d26d0,-0x1a0aa091e26d04f950,-0x2ab436c4b4de10cb870,-0x1f73f31f69672af930,0x9a3570b547c6e30b0,0x1736e6cb8cc2e8e30,0x9be155833f0c290,-1,-1,1,1,-1,-1,1],
[-0x57bad654da3b62c35d64000,-0x76af9240b38989c9870,-0x164e0df97c2c99a1f0,-0x2ea6ae86a8b466c9e10,-0x1f559c9cd39f002c10,0xb45b132a7b62b0dd0,0x17096f538fb0dc310,0x9b71bd8483ad2f0,-1,-1,1,1,-1,-1,1],
[-0x6e244cf9e1aa4fd3bcfc800,-0x71ca4bfcc850ed7ecf1,-0x13c84fe4c571172c49,-0x328597814b5e332f063,-0x1ecc20077fdf8a7eff,0xc95a4bf7089870ddf,0x16d3f35e26d310807,0x9bb2b8e7642dd3d,-1,-1,1,1,-1,-1,1],
[-0x8a28503473f302d8049f000,-0x68d6d54057e221c2a48,-0x12a508805c63c94708,-0x35fac9bfb9145937058,-0x1df5e02be4b78dc738,0xd86d0856488290338,0x169a8a3e69afee778,0x9ca1eba41f760a8,-1,-1,1,1,-1,-1,1],
[-0xac4b430e3bdec8dd2432800,-0x5c6862ba2d02a69eb04,-0x12fbd3bc9ea57b7464,-0x38be469f3041530434c,-0x1cf46f12bf09c696bc,0xe13ce1cea988a7b3c,0x16608f6e29363e9dc,0x9e3d20d4de39534,-1,-1,1,1,-1,-1,1],
[-0xd4d21ba0dc19e7f35dd8c00,-0x4d19d70d616c8ce00d8,-0x14cfee91510d829118,-0x3a9946b4640e2351588,-0x1bea0bb92c72bb58a8,0xe3c928f9a5dd48b28,0x1628e8f6f5940f268,0xa081e56eb07cf78,-1,-1,1,1,-1,-1,1],
[-0x103a28dc722d62fbd0084200,-0x3b86a76f4824d46ee4a,-0x1810225182d64b9cba,-0x3b6876034208da7427e,-0x1af784c7e51cf86716,0xe05090bd802636bd6,0x15f6498d13de4fa66,0xa36d298188573c2,-1,-1,1,1,-1,-1,1],
[-0x13823de52e3911e7f20e7b00,-0x28463f19401f4c26498,-0x1c96ced985856334d8,-0x3b1d6489fb737e0f948,-0x1a3a7ce0a1333429e8,0xd73e5e9e1d3f496e8,0x15cb6db1cd70eb4a8,0xa6faed0408c6db8,-1,-1,1,1,-1,-1,1],
[-0x171235ccf25a633b5a571080,-0x13eaa2820a15d4df2e4,-0x2229ee60d2dce93444,-0x39bf312022ca22d53ec,-0x19cc0d18b61fd84ddc,0xc91b04ca5208317dc,0x15ab533282ef2a27c,0xab25fd2fff82194,-1,-1,1,1,-1,-1,1],
[-0x1acbeb8f4bd030e1a07d90c0,0xfcecadc387169ec48,-0x287aedb9ba2463e7f8,-0x376a74aaae0f07b57e8,-0x19bfc237f7c96d2348,0xb6800a8afc2d5c388,0x15996a59eccc22388,0xafe7c774609cc18,-1,-1,1,1,-1,-1,1]]

private def poly_root0s01 : List (List ℤ) := [[-0x24f49bc91469d8cf8700000,-0x44e14181e813bf50100,-0x2f36e2481a57e23100,-0x21dee1d224bb7c4d300,-0x1a7cca5582e55b0f00,0x23c7e80146a2ca700,0x172095f292adfaf00,0xa4cff31b389ed00,-1,-1,1,1,-1,-1,1],
[-0x27d69b86f1fbd0f5e0d0000,-0x4e97a9e0908e4c7b200,-0x27dd2c6701ea39d000,-0x22087645f0bbff4ee00,-0x1d3bf6c82c33432200,0x382ccc8354f7ece00,0x178259c49cda47600,0xa0a9f23a1e81200,-1,-1,1,1,-1,-1,1],
[-0x2cb00afd349734a78790000,-0x50fd6851abccf34f800,-0x2076719f6e88942b00,-0x2404cccf1e32fecda00,-0x1f70aa0409b8715500,0x55181207bfa28fe00,0x17b38c24dd055cd00,0x9d4fc51aeaf7600,-1,-1,1,1,-1,-1,1],
[-0x33df210a332f8d66ad62000,-0x4c1d484be763870b2a0,-0x197c7544ddcc4962a0,-0x276fc4c12f20280ebe0,-0x2100c6986a01c38b60,0x75eceb36a8680ff60,0x17bff43d56513c6e0,0x9ab8d7c14914020,-1,-1,1,1,-1,-1,1],
[-0x3dddb592d6cbc9a9e824000,-0x40468a8606eb4935540,-0x135b6ecf2e3dd70f80,-0x2bdb726562f7fb8ccc0,-0x21e5f6a70845ada080,0x972772dc2e136fc40,0x17b12787297b38100,0x98de69f54fe4140,-1,-1,1,1,-1,-1,1],
[-0x4b40ac37e6ba959cb3e9000,-0x2e04f3d40ee72d637d0,-0xe6eb3e12f1a7c04d0,-0x30d70a2eba7124ecd70,-0x222948437c7022cf50,0xb630b982ab8b1d930,0x178eda5db2c3ba9d0,0x97bb54a224ee790,-1,-1,1,1,-1,-1,1],
[-0x5cb278986ae39219f12f000,-0x1616ed1518549cbb830,-0xafe595f945511e7e0,-0x35f4e6424814bbdc9d0,-0x21df3bea992af2b7c0,0xd136ea857babe6330,0x175f2f9366e807020,0x974bbca3698f7f0,-1,-1,1,1,-1,-1,1],
[-0x72e77b4c9a9ed77b3039500,0x69d8ada9831651a6cf,-0x93da6622820180e19,-0x3acfac549e203d392a3,-0x212441a8c41217116f,0xe7096d4198d95057f,0x1727065dd915b6497,0x978cb8064a1023d,-1,-1,1,1,-1,-1,1],
[-0x8e8b972149e9c2d40581800,0x27165a379cd6d1df3b8,-0x94a33c9134ee312c8,-0x3f0e99dd2a480bdd458,-0x2019a18654436f1af8,0xf6f8e7096f339b9b8,0x16ea45ee53bfbd6b8,0x987beac305585a8,-1,-1,1,1,-1,-1,1],
[-0xb029585498e59c1f7f49c00,0x4a407381ff9513d2cfc,-0xb2b934015dbe49624,-0x4268fca04fe9487714c,-0x1ee2cbd1037965d53c,0x100bb028138639e4bc,0x16ac260c6e3cc36dc,0x9a171ff3c41ba34,-1,-1,1,1,-1,-1,1],
[-0xd80c307c6b76e0b42c20400,0x6f01e7c8b6f57241aa8,-0xed3587988e1fe96f8,-0x44a8dd911139cfc4608,-0x1da30dd97de0001a08,0x10451e10937ecbd2e8,0x166f7408091690688,0x9c5be48d965f478,-1,-1,1,1,-1,-1,1],
[-0x10620551238db280ec93a400,0x9442232273a995d7636,-0x141d5f6b0356d5d85a,-0x45ace40b18052e94dfe,-0x1c7ba7bc1cd3cf9d76,0x101f71adb2ef538616,0x1636d3581af25e086,0x9f4728a06e398c2,-1,-1,1,1,-1,-1,1],
[-0x139d3614016addb8a71fb300,0xb8ef926024144303368,-0x1ad02a557ad416c4d8,-0x45697765ee855af1f48,-0x1b8a3fcbd8ba47e968,0xfa0a32805e75087e8,0x1604f93bb7f9d2228,0xa2d4ec22eea92b8,-1,-1,1,1,-1,-1,1],
[-0x171f8c10a04a48b5545ce480,0xdc01f10592dc68bbd1c,-0x229d3262b9bda04084,-0x43e924e238e601cb3ec,-0x1ae7b0367e22f2627c,0xed0260456ebb872dc,0x15dce2b2bdac6bf1c,0xa6fffc4ee564694,-1,-1,1,1,-1,-1,1],
[-0x1acb4230ce4f8afde87568c0,0xfc787e9485a4a1ef908,-0x2b2105a2041287db48,-0x414c4ff1c0013887728,-0x1aa72b793260fe65d8,0xdb639a51933c1e4a8,0x15c204238d012c938,0xabc1c693467f118,-1,-1,1,1,-1,-1,1]]

private def poly_root0s02 : List (List ℤ) := [[-0x28f36ed2bcde0f355440000,-0x59489a267b17f997900,-0x29bc95026b07d3fd00,-0x2241874b5625ec20f00,-0x1c8c3151c357ccab00,0x3db06640c5963e300,0x1755201ecaaaf3b00,0xa175c5fc0515100,-1,-1,1,1,-1,-1,1],
[-0x2cb00afd349734a78790000,-0x50fd6851abccf34f800,-0x2076719f6e88942b00,-0x2404cccf1e32fecda00,-0x1f70aa0409b8715500,0x55181207bfa28fe00,0x17b38c24dd055cd00,0x9d4fc51aeaf7600,-1,-1,1,1,-1,-1,1],
[-0x3229ae725456d35f2b10000,-0x3f777d1e0b120ebf100,-0x17c8b8897735c3aa00,-0x278229cdfebf54da600,-0x21a9ceab9f65356a00,0x73cb505bd6e0d2e00,0x17e2c9ddb90fea600,0x99f597fbb76da00,-1,-1,1,1,-1,-1,1],
[-0x39bfa2755837cd1bd40a000,-0x252c00bf0a60d821da0,-0x1026bdca5eedcd18a0,-0x2c49165dabd5e786be0,-0x2327bccd64f109d260,0x958d60eacf2e492e0,0x17ee1cdd6922a4a60,0x975eaaa2158a420,-1,-1,1,1,-1,-1,1],
[-0x43eef771da8ac0ffcff4000,-0x2d8323bec830945400,-0x9f312c3fef7f1a2c0,-0x31e315a5adb8ca696c0,-0x23ec29004eb21edac0,0xb7284b7964bef5440,0x17deaa7d040c16140,0x95843cd61c5a540,-1,-1,1,1,-1,-1,1],
[-0x51518397c6bc2ffd182d000,0x2687b5dbbcd638cd8b0,-0x57cab662551e78cd0,-0x37da10ffdc3b5f8d430,-0x240643cd08e0893210,0xd642a1f22c1ffc390,0x17bbc9105d88c3170,0x94612782f164b90,-1,-1,1,1,-1,-1,1],
[-0x6297efe2928fe2a083db000,0x55c380be723809dbac0,-0x2fcf366558c305ed0,-0x3dbdd7731352d6ecf10,-0x238f0cb1952cd476b0,0xf139482e684b1d650,0x178b4e185694c4030,0x93f18f843605bf0,-1,-1,1,1,-1,-1,1],
[-0x787d993dc38705b284a1900,0x898311c66b6a7a8429f,-0x296ae432e831a2069,-0x4328c788f16bc8acba3,-0x22a60fdfedfe0061ff,0x106fd261e2dbb7aaff,0x1751dac7377f49b27,0x94328ae7168663d,-1,-1,1,1,-1,-1,1],
[-0x93b5abd541b404212573800,0xc052daeae55e6a9a078,-0x4557cdd4e425f1788,-0x47c3a97f7013b971b58,-0x216e8b4ebb8665a1b8,0x116f4a8f52973ecb38,0x1713262c7da7d56f8,0x9521bda3d1ce9a8,-1,-1,1,1,-1,-1,1],
[-0xb4d1d8d8cb54b495dedac00,0xf8afec617e26a81a1bc,-0x82de36f8d61577ae4,-0x4b48bfd727855835ecc,-0x200cf7b326deff6e7c,0x120e0f80162e71dd7c,0x16d2445d86ccecbdc,0x96bcf2d49091e34,-1,-1,1,1,-1,-1,1],
[-0xdc242fe19e75ade82bd6400,0x13112de7404167109d88,-0xdfdaab06b25b089d8,-0x4d86143f0da644f8c88,-0x1ea4f1fad75896eee8,0x124c6c1d14fb1a7928,0x1691e9f083d4119a8,0x9901b76e62d5878,-1,-1,1,1,-1,-1,1],
[-0x1099eb07c77e0c0597184c00,0x167f8d4971d1f768c2d6,-0x158c76e683ba9c7afa,-0x4e5f06de81052fab2fe,-0x1d5781dd26324d7696,0x122da864e90166cf16,0x1654ab1f1cf2c7ca6,0x9becfb813aafcc2,-1,-1,1,1,-1,-1,1],
[-0x13cb3bafa5a3ad40d8e41300,0x19be9d8ce2b897f79b68,-0x1e8c6fb9e9ca6eb2d8,-0x4dcd25fe70671eb6c48,-0x1c41ba1a94e502b068,0x11b704272ab2d6d968,0x161d35e631206fca8,0x9f7abf03bb1f6b8,-1,-1,1,1,-1,-1,1],
[-0x1743a6d29b205feeb80a7480,0x1cb7bce68d51dc8c965c,-0x289ad38c3cc897b444,-0x4be054126f72ac7fa2c,-0x1b7baf01923313c37c,0x10eee623b21b54c4fc,0x15ee86781ab8bffbc,0xa3a5cf2fb1daa94,-1,-1,1,1,-1,-1,1],
[-0x1ae592eb7d1e9a8ffa4d48c0,0x1f5513b2691e04216d58,-0x334051215539f43b98,-0x48be422289080b400e8,-0x1b17bfcf9a2bf08228,0xfdc3dd822e77c4708,0x15cc1556e336a49e8,0xa867997412f5518,-1,-1,1,1,-1,-1,1]]

private def poly_root0s03 : List (List ℤ) := [[-0x2f7f9890a7b76f226030000,-0x687d60ad719c6cc65a0,-0x241ab5fae941b6c8a0,-0x241bca33c5af0f9cae0,-0x1e177ad8bca089fc60,0x5c73949ce02998460,0x17640074a0e154160,0x9eded8a26331b20,-1,-1,1,1,-1,-1,1],
[-0x33df210a332f8d66ad62000,-0x4c1d484be763870b2a0,-0x197c7544ddcc4962a0,-0x276fc4c12f20280ebe0,-0x2100c6986a01c38b60,0x75eceb36a8680ff60,0x17bff43d56513c6e0,0x9ab8d7c14914020,-1,-1,1,1,-1,-1,1],
[-0x39bfa2755837cd1bd40a000,-0x252c00bf0a60d821da0,-0x1026bdca5eedcd18a0,-0x2c49165dabd5e786be0,-0x2327bccd64f109d260,0x958d60eacf2e492e0,0x17ee1cdd6922a4a60,0x975eaaa2158a420,-1,-1,1,1,-1,-1,1],
[-0x41858d491addcb020097400,0xb79462820332fc4480,-0x87f20b0bf96c68800,-0x3230d2dd1e9eac4c680,-0x248542857efc103f90,0xb774e3ed489ecf5c0,0x17f93a52eae39c1c0,0x94c7bd4873a6e40,-1,-1,1,1,-1,-1,1],
[-0x4bb4b5779537c3bf1b9a800,0x44accd8773c8d0b4020,-0x2d82c4fc142d76020,-0x38ad63f898ddf7f0c80,-0x2521c75229053b99e0,0xd8b89cbdf94bf4420,0x17ea01d6e873e5de0,0x92ed4f7c7a76f60,-1,-1,1,1,-1,-1,1],
[-0x58eed0af966635043a35a00,0x850a32faefbe5838050,0x90fc28817a28d318,-0x3f4859690c9e3b7d170,-0x2511705f4381e2e7b0,0xf73a59c5c8bac9330,0x17c76bb5ad0c1fdf0,0x91ca3a294f815b0,-1,-1,1,1,-1,-1,1],
[-0x69ecffe29fbadf3e247d600,0xcafa2dae22bc0521018,0x19620167784e27450,-0x45936762244c5175ed0,-0x2470adb9f3abf7d5c0,0x11183eeef1b4316010,0x1797001e85e737da0,0x915aa22a9422610,-1,-1,1,1,-1,-1,1],
[-0x7f732ecbc0dda3aa8fa5c20,0x114bf5bfc23409023287,0x28ad10ef9b0ec40f,-0x4b2c996e10ab7512323,-0x2361365e89d693adbf,0x126a66ddf0a3c88c3f,0x175d22407075f6797,0x919b9d8d74a305d,-1,-1,1,1,-1,-1,1],
[-0x9a3cb4904f354ba8145c900,0x1608360aa7a787796478,-0x3ae2bf5f6ca0f7d28,-0x4fc1bfab1d908605378,-0x220767a48514e5ebd8,0x1361d1b74b16959a18,0x171d59091d0469598,0x928ad04a2feb3c8,-1,-1,1,1,-1,-1,1],
[-0xbae29acc46efd605c5ce080,0x1ac638ecb667a2ca5afc,-0x9cdd2de995f3f2b54,-0x53131c6bddf3683b5ec,-0x2088049fc06301829c,0x13fb40733e88e9dbdc,0x16da94dbafb8f47bc,0x9426057aeeae854,-1,-1,1,1,-1,-1,1],
[-0xe1bd1943e5f023e5a594700,0x1f67c6353d901403d158,-0x11fef8a4390ae30b78,-0x54f5583abfe54ee8ba8,-0x1f06520dd58005dca8,0x143722940c02a847c8,0x16977194a9d4d3c28,0x966aca14c0f2298,-1,-1,1,1,-1,-1,1],
[-0x10ec2dfc71ae60980d7ea740,0x23cf30b7197c2adff986,-0x1bf47689d1507eb98a,-0x5552c241d8fac2490de,-0x1da28b66c1a920ab66,0x14186eb911838ba3b6,0x16567430651dd50a6,0x99560e2798cc6e2,-1,-1,1,1,-1,-1,1],
[-0x141695a73b67809a33de5e00,0x27dfc36ade3746396228,-0x274c36f53a7221a938,-0x542be317bbb82f70948,-0x1c78ada7d864e59248,0x13a3b02f9a7f52bac8,0x161a43698b5913788,0x9ce3d1aa193c0d8,-1,-1,1,1,-1,-1,1],
[-0x1788902026e36946c3752500,0x2b7df73e90aa222a24dc,-0x339002c26f95abaaec,-0x519767f2268fd18cfac,-0x1b9f9470108e78bddc,0x12de47cbbcd8d64f9c,0x15e5daa4f3be7c93c,0xa10ee1d60ff74b4,-1,-1,1,1,-1,-1,1],
[-0x1b24800e927bda6d05ba0fc0,0x2e8f6583b4d69dba2fe0,-0x40360dd8d23bde6678,-0x4dc16c3f5cffc3f5ee8,-0x1b286604b7d0097618,0x11cdde5397cb0c7d88,0x15bcb680504ce7bf8,0xa5d0ac1a7111f38,-1,-1,1,1,-1,-1,1]]

private def poly_root0s04 : List (List ℤ) := [[-0x39144bc9da4037cdc250000,-0x725f34e45ef24e92e40,-0x1ebf2147d3e115a040,-0x270e9beec5d1b71cfc0,-0x1f0edaaf09d65c9bc0,0x7c3cd4aba2b42aec0,0x17573c8d3ffd355c0,0x9d046ad66a01c40,-1,-1,1,1,-1,-1,1],
[-0x3dddb592d6cbc9a9e824000,-0x40468a8606eb4935540,-0x135b6ecf2e3dd70f80,-0x2bdb726562f7fb8ccc0,-0x21e5f6a70845ada080,0x972772dc2e136fc40,0x17b12787297b38100,0x98de69f54fe4140,-1,-1,1,1,-1,-1,1],
[-0x43eef771da8ac0ffcff4000,-0x2d8323bec830945400,-0x9f312c3fef7f1a2c0,-0x31e315a5adb8ca696c0,-0x23ec29004eb21edac0,0xb7284b7964bef5440,0x17deaa7d040c16140,0x95843cd61c5a540,-1,-1,1,1,-1,-1,1],
[-0x4bb4b5779537c3bf1b9a800,0x44accd8773c8d0b4020,-0x2d82c4fc142d76020,-0x38ad63f898ddf7f0c80,-0x2521c75229053b99e0,0xd8b89cbdf94bf4420,0x17ea01d6e873e5de0,0x92ed4f7c7a76f60,-1,-1,1,1,-1,-1,1],
[-0x55bbf938e8d3babd0941000,0x94c2a484db2b7f0ecd0,0x1b79549d955428ba0,-0x3fc25bbfd3a8ec9e900,-0x2594c82fad3d216280,0xf935e3a783a05d380,0x17db72add9a3a3180,0x9112e1b08147080,-1,-1,1,1,-1,-1,1],
[-0x62b02b70c05e9c9977d9400,0xeba7340de2d30e94e88,0x394f03c34d5603f78,-0x46af659871c6c556f70,-0x255d322cafd73d0ff0,0x116bae63b578a63230,0x17b997469a50053b0,0x8fefcc5d56516d0,-1,-1,1,1,-1,-1,1],
[-0x73541b9aab5062f231e3c00,0x147685198276063fef34,0x2b02bde7c88106360,-0x4d0bd6e3a56183db750,-0x2499f11ec8a9e96710,0x12ffca0083400ec410,0x1789aa7ee3f2cf690,0x8f80345e9af2730,-1,-1,1,1,-1,-1,1],
[-0x8874e3de497cc0cf08a1e40,0x1a5f10f926aa76dacac3,-0xee88561ed1e140e1,-0x527cb2b65bdd1ee8f43,-0x236e0e31745c6c29ff,0x1442af58a21fd23d5f,0x174fd182691e621c7,0x8fc12fc17b7317d,-1,-1,1,1,-1,-1,1],
[-0xa2d618000e79c22db45d200,0x205174b8810d19fe5488,-0x7274d4075a24b46c8,-0x56b7af308dcf415ed18,-0x21fe47645eaccebbf8,0x152d51315d9dd681f8,0x170f631d0d0b57438,0x90b0627e36bb4e8,-1,-1,1,1,-1,-1,1],
[-0xc317a844b5b70c834a85100,0x262a8c09f5dfcd9ed05c,-0xfc33ed39e3e0bb374,-0x5985853d12c087ce18c,-0x206f030ae1b30f64bc,0x15bd15bf10641cf9fc,0x16cb2bffba47f15dc,0x924b97aef57e974,-1,-1,1,1,-1,-1,1],
[-0xe9970a1c825db4d7722b200,0x2bc76dd7ed970d23d270,-0x1a756bdf2112e5fcb8,-0x5ac390bac9460bd0648,-0x1ee29be3c6512842e8,0x15f28ce3cbb5280e68,0x1685af4d427126328,0x94905c48c7c23b8,-1,-1,1,1,-1,-1,1],
[-0x1164e43be700fcad92679880,0x310609ca63b85282b8be,-0x26dbf5ad0590cd7a4a,-0x5a64c70fe4020c85c9e,-0x1d78026051ff68fc96,0x15d05c057796018016,0x164162c4b0dd0db66,0x977ba05b9f9c802,-1,-1,1,1,-1,-1,1],
[-0x148b40a7bcd40fad39931100,0x35c599e474b52394f108,-0x3481323f911c8fb478,-0x58720a282c1a8399388,-0x1c49afb1ae24a03da8,0x155a5dc5c11ce54ba8,0x1600e5de7a1e7db68,0x9b0963de200c1f8,-1,-1,1,1,-1,-1,1],
[-0x17fa00913d9b23a21e30b180,0x39e6dc2ab1146d8ede54,-0x42dcabf89159d201cc,-0x5509dddf09b4762ab6c,-0x1b6ce733b52992131c,0x1494f3e62c5394ccdc,0x15c73331f2499adfc,0x9f34740a16c75d4,-1,-1,1,1,-1,-1,1],
[-0x1b9359a6d6a4776ae3dbaec0,0x3d4c0842fc3bd07c30d4,-0x5153d9740b1a55e508,-0x505f85d62302d0fee28,-0x1af142cc31773832c8,0x138489a29f1c55d3c8,0x1597cb7873e127b88,0xa3f63e4e77e2058,-1,-1,1,1,-1,-1,1]]

private def poly_root0s05 : List (List ℤ) := [[-0x464581969068e4475310000,-0x7703fa9400cc48d26d0,-0x1a0aa091e26d04f950,-0x2ab436c4b4de10cb870,-0x1f73f31f69672af930,0x9a3570b547c6e30b0,0x1736e6cb8cc2e8e30,0x9be155833f0c290,-1,-1,1,1,-1,-1,1],
[-0x4b40ac37e6ba959cb3e9000,-0x2e04f3d40ee72d637d0,-0xe6eb3e12f1a7c04d0,-0x30d70a2eba7124ecd70,-0x222948437c7022cf50,0xb630b982ab8b1d930,0x178eda5db2c3ba9d0,0x97bb54a224ee790,-1,-1,1,1,-1,-1,1],
[-0x51518397c6bc2ffd182d000,0x2687b5dbbcd638cd8b0,-0x57cab662551e78cd0,-0x37da10ffdc3b5f8d430,-0x240643cd08e0893210,0xd642a1f22c1ffc390,0x17bbc9105d88c3170,0x94612782f164b90,-1,-1,1,1,-1,-1,1],
[-0x58eed0af966635043a35a00,0x850a32faefbe5838050,0x90fc28817a28d318,-0x3f4859690c9e3b7d170,-0x2511705f4381e2e7b0,0xf73a59c5c8bac9330,0x17c76bb5ad0c1fdf0,0x91ca3a294f815b0,-1,-1,1,1,-1,-1,1],
[-0x62b02b70c05e9c9977d9400,0xeba7340de2d30e94e88,0x394f03c34d5603f78,-0x46af659871c6c556f70,-0x255d322cafd73d0ff0,0x116bae63b578a63230,0x17b997469a50053b0,0x8fefcc5d56516d0,-1,-1,1,1,-1,-1,1],
[-0x6f4b77596bf394885164500,0x1584acf2a149a0cabbd0,0x380a1faee1d442b2a,-0x4da3f4f1c2aecb908e0,-0x250477a130c146d260,0x13315c012b1f7541e0,0x179888005f85442a0,0x8eccb70a2b5bd20,-1,-1,1,1,-1,-1,1],
[-0x7f8d74dbdc3a0f55f08c300,0x1c8b522c396d19e454a2,0x5d04f58fcbaee5b4,-0x53c60fb2a2ae814aec0,-0x2427cc54350cc66f50,0x14b2942122ad8b6c00,0x17692b6f226475350,0x8e5d1f0b6ffcd80,-1,-1,1,1,-1,-1,1],
[-0x944c38272462c213a277b10,0x23a87f4c7f51ff491345,-0x5b567c19615ce477f,-0x58c45b03cc2d6341fb3,-0x22eacada0c1ae6c2bf,0x15e42ccaea58e2474f,0x172f68bb4aa190a67,0x8e9e1a6e507d7cd,-1,-1,1,1,-1,-1,1],
[-0xae52f63c5ac5c1ea9a84480,0x2ab548d12f9d7114bb50,-0xe7f20e9f59f94de78,-0x5c5ebb77db012e3a748,-0x2171ea0b6ed2da48a8,0x16c04837ca4eee81e8,0x16ee668eee61bcbe8,0x8f8d4d2b0bc5b38,-1,-1,1,1,-1,-1,1],
[-0xce479374463a820c2f87840,0x318a90a49b5e770f09d4,-0x19b2919b8030a24608,-0x5e684bf88709b64dbbc,-0x1fe0a25a490c50b20c,0x1744e890fa8feb03ec,0x16a8cde8be9b1a7ac,0x9128825bca88fc4,-1,-1,1,1,-1,-1,1],
[-0xf48b8781433c2f801d11180,0x3801c7028311b9248d1c,-0x26ed4bcaca542ba880,-0x5ec8af231f986e730b8,-0x1e57e7cacfa23c1a18,0x1772b9ded3257fbcf8,0x16610931dd4659878,0x936d46f59ccca08,-1,-1,1,1,-1,-1,1],
[-0x1211ab64c28599305f948ea0,0x3df58ae4e27b6799f6f2,-0x35b961946fb6200936,-0x5d7cc11518326fa558e,-0x1cf4f527ef5d62eac6,0x174c10738c23c7cee6,0x16197eec0749dbf16,0x96588b0874a6e52,-1,-1,1,1,-1,-1,1],
[-0x1536b6fab4511e3c5d272480,0x43421de973a8f4debc58,-0x458eba199074840240,-0x5a96afa9773bcf05578,-0x1bd0650a20e63b8058,0x16d41a1be2e3bac858,0x15d4c74d7c06322d8,0x99e64e8af516848,-1,-1,1,1,-1,-1,1],
[-0x18a52ad71b810874402ef6c0,0x47c59fa0af6c42e3d5a4,-0x55d43cb7411b9a9bce,-0x563d7f27f71b125705c,-0x1afd9547aded8e9b0c,0x160e405ff9e5fca18c,0x1595dc200c6bb80ec,0x9e115eb6ebd1c24,-1,-1,1,1,-1,-1,1],
[-0x1c3eede73c066bffa587e040,0x4b60043711a1e5db71ee,-0x65e0ad62c69aceae8c,-0x50ac0166aa63923a298,-0x1a8a516573bb5dae68,0x14fdba1ec8cd182df8,0x15604238bb811b3e8,0xa2d328fb4cec6a8,-1,-1,1,1,-1,-1,1]]

private def poly_root0s06 : List (List ℤ) := [[-0x57bad654da3b62c35d64000,-0x76af9240b38989c9870,-0x164e0df97c2c99a1f0,-0x2ea6ae86a8b466c9e10,-0x1f559c9cd39f002c10,0xb45b132a7b62b0dd0,0x17096f538fb0dc310,0x9b71bd8483ad2f0,-1,-1,1,1,-1,-1,1],
[-0x5cb278986ae39219f12f000,-0x1616ed1518549cbb830,-0xafe595f945511e7e0,-0x35f4e6424814bbdc9d0,-0x21df3bea992af2b7c0,0xd136ea857babe6330,0x175f2f9366e807020,0x974bbca3698f7f0,-1,-1,1,1,-1,-1,1],
[-0x6297efe2928fe2a083db000,0x55c380be723809dbac0,-0x2fcf366558c305ed0,-0x3dbdd7731352d6ecf10,-0x238f0cb1952cd476b0,0xf139482e684b1d650,0x178b4e185694c4030,0x93f18f843605bf0,-1,-1,1,1,-1,-1,1],
[-0x69ecffe29fbadf3e247d600,0xcafa2dae22bc0521018,0x19620167784e27450,-0x45936762244c5175ed0,-0x2470adb9f3abf7d5c0,0x11183eeef1b4316010,0x1797001e85e737da0,0x915aa22a9422610,-1,-1,1,1,-1,-1,1],
[-0x73541b9aab5062f231e3c00,0x147685198276063fef34,0x2b02bde7c88106360,-0x4d0bd6e3a56183db750,-0x2499f11ec8a9e96710,0x12ffca0083400ec410,0x1789aa7ee3f2cf690,0x8f80345e9af2730,-1,-1,1,1,-1,-1,1],
[-0x7f8d74dbdc3a0f55f08c300,0x1c8b522c396d19e454a2,0x5d04f58fcbaee5b4,-0x53c60fb2a2ae814aec0,-0x2427cc54350cc66f50,0x14b2942122ad8b6c00,0x17692b6f226475350,0x8e5d1f0b6ffcd80,-1,-1,1,1,-1,-1,1],
[-0x8f6f2a377b5073750b7b900,0x24c60c4fca46b1111bd1,-0x5408d92fa48c663b8,-0x596d3e3ec647e8d13a0,-0x233ba681b2ef68c6e0,0x1620fc69e1fc2da6a0,0x173a2329d333972e0,0x8ded870cb49dde0,-1,-1,1,1,-1,-1,1],
[-0xa3d764ccc15db2cd5aa9270,0x2cfd229da7cae20ce7d0,-0xdef195c3fea8565e5,-0x5dbbbdecd00a5b05953,-0x21f901c79586e51e1f,0x17419b33bbb4a4fcef,0x17003ad41335c56e7,0x8e2e826f951e82d,-1,-1,1,1,-1,-1,1],
[-0xbd97d7b7c44c0d42b441780,0x35065213b2f1f1f13e0c,-0x195f50d4de19d300b8,-0x607d5dca998b63a8768,-0x20837c06c8ccd8b448,0x180fb3289789c15008,0x16be68f62b7cb2888,0x8f1db52c5066b98,-1,-1,1,1,-1,-1,1],
[-0xdd5b0d1ebab038c26a1adc0,0x3cb77d9020aa212ba5fc,-0x272d3f78f196d98a8c,-0x619103b776baa69621c,-0x1efd23c1dd1e03903c,0x1889d91f4afa80722c,0x167732dc93665df7c,0x90b8ea5d0f2a024,-1,-1,1,1,-1,-1,1],
[-0x1038515c28ec9ba206c7b280,0x43e770b24d171806a0aa,-0x36e1bd00e5eaebe3d8,-0x60e9b401c3c21f6c298,-0x1d851dae6afcac4a98,0x18b0d10ceb6435ed78,0x162cea36bd47314d8,0x92fdaef6e16da68,-1,-1,1,1,-1,-1,1],
[-0x130123b4ac4129573b264c60,0x4a6e8191429c951f4b08,-0x47f3fa48ebd4288c52,-0x5e8f037a70b4434156e,-0x1c36978ddb264a7876,0x18869e55c6f3d0aac6,0x15e1e6491795d8ae6,0x95e8f309b947eb2,-1,-1,1,1,-1,-1,1],
[-0x16276e8250619f0be4a0f580,0x50270538bb05ffac7e00,-0x59cb02baf061702af8,-0x5a9cf9ff5b96d3cf5d8,-0x1b2804e49f2bf4c638,0x180dc5c859e5422b38,0x1598b807ac809f378,0x9976b68c39b78a8,-1,-1,1,1,-1,-1,1],
[-0x19983dd4fd935d5659002040,0x54ed8add611c7f7c3f2e,-0x6bbf0d04ee0ca2fa68,-0x55436b7d4959336dc3c,-0x1a6aa226e6bd0fd1bc,0x1748bf8c95800b06ec,0x1554586ec9d417e1c,0x9da1c6b83072c84,-1,-1,1,1,-1,-1,1],
[-0x1d35105864c4541ed1923140,0x58a0d1b918fd3c8c5533,-0x7d1a75e57121188af0,-0x4ec4cd6a4e45093d678,-0x1a0a3af1ddd3bad358,0x16399751ce3ff06358,0x1518506f1b1adb798,0xa26390fc918d708,-1,-1,1,1,-1,-1,1]]

private def poly_root0s07 : List (List ℤ) := [[-0x6e244cf9e1aa4fd3bcfc800,-0x71ca4bfcc850ed7ecf1,-0x13c84fe4c571172c49,-0x328597814b5e332f063,-0x1ecc20077fdf8a7eff,0xc95a4bf7089870ddf,0x16d3f35e26d310807,0x9bb2b8e7642dd3d,-1,-1,1,1,-1,-1,1],
[-0x72e77b4c9a9ed77b3039500,0x69d8ada9831651a6cf,-0x93da6622820180e19,-0x3acfac549e203d392a3,-0x212441a8c41217116f,0xe7096d4198d95057f,0x1727065dd915b6497,0x978cb8064a1023d,-1,-1,1,1,-1,-1,1],
[-0x787d993dc38705b284a1900,0x898311c66b6a7a8429f,-0x296ae432e831a2069,-0x4328c788f16bc8acba3,-0x22a60fdfedfe0061ff,0x106fd261e2dbb7aaff,0x1751dac7377f49b27,0x94328ae7168663d,-1,-1,1,1,-1,-1,1],
[-0x7f732ecbc0dda3aa8fa5c20,0x114bf5bfc23409023287,0x28ad10ef9b0ec40f,-0x4b2c996e10ab7512323,-0x2361365e89d693adbf,0x126a66ddf0a3c88c3f,0x175d22407075f6797,0x919b9d8d74a305d,-1,-1,1,1,-1,-1,1],
[-0x8874e3de497cc0cf08a1e40,0x1a5f10f926aa76dacac3,-0xee88561ed1e140e1,-0x527cb2b65bdd1ee8f43,-0x236e0e31745c6c29ff,0x1442af58a21fd23d5f,0x174fd182691e621c7,0x8fc12fc17b7317d,-1,-1,1,1,-1,-1,1],
[-0x944c38272462c213a277b10,0x23a87f4c7f51ff491345,-0x5b567c19615ce477f,-0x58c45b03cc2d6341fb3,-0x22eacada0c1ae6c2bf,0x15e42ccaea58e2474f,0x172f68bb4aa190a67,0x8e9e1a6e507d7cd,-1,-1,1,1,-1,-1,1],
[-0xa3d764ccc15db2cd5aa9270,0x2cfd229da7cae20ce7d0,-0xdef195c3fea8565e5,-0x5dbbbdecd00a5b05953,-0x21f901c79586e51e1f,0x17419b33bbb4a4fcef,0x17003ad41335c56e7,0x8e2e826f951e82d,-1,-1,1,1,-1,-1,1],
[-0xb7fb38c8172ddf93cc55b65,0x3630a3a7a535f9975f9b,-0x1949653dbf24117c48,-0x612a7479cf3c5d438c6,-0x20bb88c7de2e5cf42e,0x18533fcfdbbacee93e,0x16c5b2ee94d2285ee,0x8e6f7dd2759f27a,-1,-1,1,1,-1,-1,1],
[-0xd18e613bad1e54a2c0077e8,0x3f16559e6ed7cef34f6b,-0x275dc6c25e290f7931,-0x62e9711c279397ed27b,-0x1f54a8062b2830ca77,0x19156eb67481578917,0x168297714b74f85bf,0x8f5eb08f30e75e5,-1,-1,1,1,-1,-1,1],
[-0xf13e8942882769230d567d4,0x47820fec0c97fa72b913,-0x37b2dcf93984f58711,-0x62e4541f72b94e586af,-0x1de49c2f7ef3cf22ab,0x19874624b92e8902fb,0x163949f674e4135f3,0x90f9e5bfefaaa71,-1,-1,1,1,-1,-1,1],
[-0x11770e59d7599bd903b2c538,0x4f48f1f9d1ae7305fb49,-0x49be12f29fe2409499,-0x611a2e95e5b38cebfeb,-0x1c88655342f8152bc7,0x19a99dc2f2ffe88f67,0x15ec0373d3cf9cdef,0x933eaa59c1ee4b5,-1,-1,1,1,-1,-1,1],
[-0x14420cbf8374f3e2bf28a652,0x564204f679d06e2194bf,-0x5ce55ab880ba7ba93f,-0x5d9db9c09aaa2153281,-0x1b58df1760d0f20515,0x197e282d4c44fb4435,0x159d0bf0883e8b17d,0x9629ee6c99c88ff,-1,-1,1,1,-1,-1,1],
[-0x176bf88206901fcf71a21c78,0x5c46af89ef2e72174d6f,-0x7080d5bac30a147759,-0x589508f4957ba69938b,-0x1a6a1ed6d79b47a267,0x1906c50aaebceaf587,0x154eed1e672ce3cef,0x99b7b1ef1a382f5,-1,-1,1,1,-1,-1,1],
[-0x1ae188707183948608cde7b4,0x6132ef677f953cc79909,-0x83dc45795d55f09d37,-0x5238bbfd53b1748bdef,-0x19cb1441d96e8660eb,0x184501fc0ac60edebb,0x15049f2c3b4371233,0x9de2c21b10f36d1,-1,-1,1,1,-1,-1,1],
[-0x1e83c26846eea68c76b64f98,0x64e54caf470320900572,-0x96381f360850b706a5,-0x4ad2b7fdb86141c3beb,-0x198569167d33805bf7,0x1739c8ae5cce5bc5e7,0x14c1af265890b703f,0xa2a48c5f720e155,-1,-1,1,1,-1,-1,1]]

private def poly_root0s08 : List (List ℤ) := [[-0x8a28503473f302d8049f000,-0x68d6d54057e221c2a48,-0x12a508805c63c94708,-0x35fac9bfb9145937058,-0x1df5e02be4b78dc738,0xd86d0856488290338,0x169a8a3e69afee778,0x9ca1eba41f760a8,-1,-1,1,1,-1,-1,1],
[-0x8e8b972149e9c2d40581800,0x27165a379cd6d1df3b8,-0x94a33c9134ee312c8,-0x3f0e99dd2a480bdd458,-0x2019a18654436f1af8,0xf6f8e7096f339b9b8,0x16ea45ee53bfbd6b8,0x987beac305585a8,-1,-1,1,1,-1,-1,1],
[-0x93b5abd541b404212573800,0xc052daeae55e6a9a078,-0x4557cdd4e425f1788,-0x47c3a97f7013b971b58,-0x216e8b4ebb8665a1b8,0x116f4a8f52973ecb38,0x1713262c7da7d56f8,0x9521bda3d1ce9a8,-1,-1,1,1,-1,-1,1],
[-0x9a3cb4904f354ba8145c900,0x1608360aa7a787796478,-0x3ae2bf5f6ca0f7d28,-0x4fc1bfab1d908605378,-0x220767a48514e5ebd8,0x1361d1b74b16959a18,0x171d59091d0469598,0x928ad04a2feb3c8,-1,-1,1,1,-1,-1,1],
[-0xa2d618000e79c22db45d200,0x205174b8810d19fe5488,-0x7274d4075a24b46c8,-0x56b7af308dcf415ed18,-0x21fe47645eaccebbf8,0x152d51315d9dd681f8,0x170f631d0d0b57438,0x90b0627e36bb4e8,-1,-1,1,1,-1,-1,1],
[-0xae52f63c5ac5c1ea9a84480,0x2ab548d12f9d7114bb50,-0xe7f20e9f59f94de78,-0x5c5ebb77db012e3a748,-0x2171ea0b6ed2da48a8,0x16c04837ca4eee81e8,0x16ee668eee61bcbe8,0x8f8d4d2b0bc5b38,-1,-1,1,1,-1,-1,1],
[-0xbd97d7b7c44c0d42b441780,0x35065213b2f1f1f13e0c,-0x195f50d4de19d300b8,-0x607d5dca998b63a8768,-0x20837c06c8ccd8b448,0x180fb3289789c15008,0x16be68f62b7cb2888,0x8f1db52c5066b98,-1,-1,1,1,-1,-1,1],
[-0xd18e613bad1e54a2c0077e8,0x3f16559e6ed7cef34f6b,-0x275dc6c25e290f7931,-0x62e9711c279397ed27b,-0x1f54a8062b2830ca77,0x19156eb67481578917,0x168297714b74f85bf,0x8f5eb08f30e75e5,-1,-1,1,1,-1,-1,1],
[-0xeb107c6451594285b221540,0x48b723c4744d9541c380,-0x37fdfdb9e201af2210,-0x6389ca516195243feb0,-0x1e05f7e914fc241270,0x19ced162708c9cae70,0x163d8844fd35596f0,0x904de34bec2f950,-1,-1,1,1,-1,-1,1],
[-0x10acd5e49d0a2d492fad19a0,0x51bb72ef801eaf1657b4,-0x4ab2a9784bbe16976c,-0x625743088c8d10c93a4,-0x1cb581dd3e175345b4,0x1a3b7988dca1b0a4f4,0x15f1795944eb92394,0x91e9187caaf2ddc,-1,-1,1,1,-1,-1,1],
[-0x13129feeb10fc0594fa9a7c0,0x59f7a37f756e7c9d01a8,-0x5edf8eb0c8e3af1020,-0x5f5d3ce2464bf83efe0,-0x1b7dde457e48003a60,0x1a5c4e4bac6ad06760,0x15a08aea35a380160,0x942ddd167d36820,-1,-1,1,1,-1,-1,1],
[-0x15e1f9f425ce5f6c298a2c10,0x614260981a84a54bd7f6,-0x73db66e91df13ecd82,-0x5ab9a34c4c7c927ea16,-0x1a7563002fee8a508e,0x1a32b1a4ac63d99e8e,0x154cf5c1a0f46359e,0x971921295510c6a,-1,-1,1,1,-1,-1,1],
[-0x1911b8e8bf27d095db19a8c0,0x677511cdde2c439867c0,-0x88f1aabb4144889360,-0x549c71ceeaedb5844a0,-0x19ada0a41a09a27220,0x19bfe1e9e26f6cd220,0x14f93c4f26a7fc720,0x9aa6e4abd580660,-1,-1,1,1,-1,-1,1],
[-0x1c8e344c5dafceb603154520,0x6c6c11a26bf78cef49fc,-0x9d641d461ea52599ac,-0x4d46c4dde1ae9c1e9c4,-0x19331e4aedebb3b454,0x1904890e6e52b1e414,0x14a855f40e434ca34,0x9ed1f4d7cc3ba3c,-1,-1,1,1,-1,-1,1],
[-0x2037f1f8ec8cd9edfb724180,0x70069cc1d5b997d2cb6c,-0xb06bf3975cc28d6940,-0x45097b2d938c41be740,-0x190d508064c8fdaa80,0x180077ea3f86c289c0,0x145dd3d85458c3000,0xa393bf1c2d564c0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s09 : List (List ℤ) := [[-0xac4b430e3bdec8dd2432800,-0x5c6862ba2d02a69eb04,-0x12fbd3bc9ea57b7464,-0x38be469f3041530434c,-0x1cf46f12bf09c696bc,0xe13ce1cea988a7b3c,0x16608f6e29363e9dc,0x9e3d20d4de39534,-1,-1,1,1,-1,-1,1],
[-0xb029585498e59c1f7f49c00,0x4a407381ff9513d2cfc,-0xb2b934015dbe49624,-0x4268fca04fe9487714c,-0x1ee2cbd1037965d53c,0x100bb028138639e4bc,0x16ac260c6e3cc36dc,0x9a171ff3c41ba34,-1,-1,1,1,-1,-1,1],
[-0xb4d1d8d8cb54b495dedac00,0xf8afec617e26a81a1bc,-0x82de36f8d61577ae4,-0x4b48bfd727855835ecc,-0x200cf7b326deff6e7c,0x120e0f80162e71dd7c,0x16d2445d86ccecbdc,0x96bcf2d49091e34,-1,-1,1,1,-1,-1,1],
[-0xbae29acc46efd605c5ce080,0x1ac638ecb667a2ca5afc,-0x9cdd2de995f3f2b54,-0x53131c6bddf3683b5ec,-0x2088049fc06301829c,0x13fb40733e88e9dbdc,0x16da94dbafb8f47bc,0x9426057aeeae854,-1,-1,1,1,-1,-1,1],
[-0xc317a844b5b70c834a85100,0x262a8c09f5dfcd9ed05c,-0xfc33ed39e3e0bb374,-0x5985853d12c087ce18c,-0x206f030ae1b30f64bc,0x15bd15bf10641cf9fc,0x16cb2bffba47f15dc,0x924b97aef57e974,-1,-1,1,1,-1,-1,1],
[-0xce479374463a820c2f87840,0x318a90a49b5e770f09d4,-0x19b2919b8030a24608,-0x5e684bf88709b64dbbc,-0x1fe0a25a490c50b20c,0x1744e890fa8feb03ec,0x16a8cde8be9b1a7ac,0x9128825bca88fc4,-1,-1,1,1,-1,-1,1],
[-0xdd5b0d1ebab038c26a1adc0,0x3cb77d9020aa212ba5fc,-0x272d3f78f196d98a8c,-0x619103b776baa69621c,-0x1efd23c1dd1e03903c,0x1889d91f4afa80722c,0x167732dc93665df7c,0x90b8ea5d0f2a024,-1,-1,1,1,-1,-1,1],
[-0xf13e8942882769230d567d4,0x47820fec0c97fa72b913,-0x37b2dcf93984f58711,-0x62e4541f72b94e586af,-0x1de49c2f7ef3cf22ab,0x19874624b92e8902fb,0x163949f674e4135f3,0x90f9e5bfefaaa71,-1,-1,1,1,-1,-1,1],
[-0x10acd5e49d0a2d492fad19a0,0x51bb72ef801eaf1657b4,-0x4ab2a9784bbe16976c,-0x625743088c8d10c93a4,-0x1cb581dd3e175345b4,0x1a3b7988dca1b0a4f4,0x15f1795944eb92394,0x91e9187caaf2ddc,-1,-1,1,1,-1,-1,1],
[-0x12ab6c54fd4f8ec899620850,0x5b361b71be71f701a028,-0x5f8d689e0b6f8ee320,-0x5feffaa9a4105403898,-0x1b8b8220fb18729f78,0x1aa6887fe442766578,0x15a1db3ace12757b8,0x93844dad69b6268,-1,-1,1,1,-1,-1,1],
[-0x1515e4aef3d42eb70101bee0,0x63c68b20767882811544,-0x7597659e91fb11c36c,-0x5bc6124ba7bb507f7d4,-0x1a7e9c1084abd41584,0x1ac9656be4b4551564,0x154c771d73c054664,0x95c912473bf9cac,-1,-1,1,1,-1,-1,1],
[-0x17eba4b60a0a3270786039c8,0x6b43ef5493ede7731dc2,-0x8c1a7b07531db08ae6,-0x56025f849816e9fca0a,-0x19a27c913b8f18b6b2,0x1aa521ca12a9455692,0x14f3768db91cb9662,0x98b4565a13d40f6,-1,-1,1,1,-1,-1,1],
[-0x1b233a75108cd26aef2fbee0,0x71888f765e8230e57b04,-0xa257f9e2f7c198200c,-0x4ede55fb1ee6613ef14,-0x1906186a49624328a4,0x1a3a5e763ec79cc4a4,0x149954b908bf1f904,0x9c4219dc9443aec,-1,-1,1,1,-1,-1,1],
[-0x1ea89c4574f8a999a0e37650,0x7671fee1ad48b3048a30,-0xb78a4afdc8c882dc34,-0x46a2fbb38a96adfe238,-0x18b380f076a5cda838,0x1988e88ee88b4deb98,0x144108332708bf4f8,0xa06d2a088afeec8,-1,-1,1,1,-1,-1,1],
[-0x225bd230d9b254df83dfb220,0x79e1063af4c7c5412294,-0xcae62514831cd22044,-0x3da777e6fe825066874,-0x18afefe2ac0cebac54,0x188f81443d918cbea4,0x13ee263fb90ff2d94,0xa52ef44cec1994c,-1,-1,1,1,-1,-1,1]]

private def poly_root0s010 : List (List ℤ) := [[-0xd4d21ba0dc19e7f35dd8c00,-0x4d19d70d616c8ce00d8,-0x14cfee91510d829118,-0x3a9946b4640e2351588,-0x1bea0bb92c72bb58a8,0xe3c928f9a5dd48b28,0x1628e8f6f5940f268,0xa081e56eb07cf78,-1,-1,1,1,-1,-1,1],
[-0xd80c307c6b76e0b42c20400,0x6f01e7c8b6f57241aa8,-0xed3587988e1fe96f8,-0x44a8dd911139cfc4608,-0x1da30dd97de0001a08,0x10451e10937ecbd2e8,0x166f7408091690688,0x9c5be48d965f478,-1,-1,1,1,-1,-1,1],
[-0xdc242fe19e75ade82bd6400,0x13112de7404167109d88,-0xdfdaab06b25b089d8,-0x4d86143f0da644f8c88,-0x1ea4f1fad75896eee8,0x124c6c1d14fb1a7928,0x1691e9f083d4119a8,0x9901b76e62d5878,-1,-1,1,1,-1,-1,1],
[-0xe1bd1943e5f023e5a594700,0x1f67c6353d901403d158,-0x11fef8a4390ae30b78,-0x54f5583abfe54ee8ba8,-0x1f06520dd58005dca8,0x143722940c02a847c8,0x16977194a9d4d3c28,0x966aca14c0f2298,-1,-1,1,1,-1,-1,1],
[-0xe9970a1c825db4d7722b200,0x2bc76dd7ed970d23d270,-0x1a756bdf2112e5fcb8,-0x5ac390bac9460bd0648,-0x1ee29be3c6512842e8,0x15f28ce3cbb5280e68,0x1685af4d427126328,0x94905c48c7c23b8,-1,-1,1,1,-1,-1,1],
[-0xf48b8781433c2f801d11180,0x3801c7028311b9248d1c,-0x26ed4bcaca542ba880,-0x5ec8af231f986e730b8,-0x1e57e7cacfa23c1a18,0x1772b9ded3257fbcf8,0x16610931dd4659878,0x936d46f59ccca08,-1,-1,1,1,-1,-1,1],
[-0x1038515c28ec9ba206c7b280,0x43e770b24d171806a0aa,-0x36e1bd00e5eaebe3d8,-0x60e9b401c3c21f6c298,-0x1d851dae6afcac4a98,0x18b0d10ceb6435ed78,0x162cea36bd47314d8,0x92fdaef6e16da68,-1,-1,1,1,-1,-1,1],
[-0x11770e59d7599bd903b2c538,0x4f48f1f9d1ae7305fb49,-0x49be12f29fe2409499,-0x611a2e95e5b38cebfeb,-0x1c88655342f8152bc7,0x19a99dc2f2ffe88f67,0x15ec0373d3cf9cdef,0x933eaa59c1ee4b5,-1,-1,1,1,-1,-1,1],
[-0x13129feeb10fc0594fa9a7c0,0x59f7a37f756e7c9d01a8,-0x5edf8eb0c8e3af1020,-0x5f5d3ce2464bf83efe0,-0x1b7dde457e48003a60,0x1a5c4e4bac6ad06760,0x15a08aea35a380160,0x942ddd167d36820,-1,-1,1,1,-1,-1,1],
[-0x1515e4aef3d42eb70101bee0,0x63c68b20767882811544,-0x7597659e91fb11c36c,-0x5bc6124ba7bb507f7d4,-0x1a7e9c1084abd41584,0x1ac9656be4b4551564,0x154c771d73c054664,0x95c912473bf9cac,-1,-1,1,1,-1,-1,1],
[-0x1786f095082df9c6d9796f40,0x6c8b1da90121537d4c54,-0x8d2cead8b3bcd59610,-0x56780ac41cf0a9d1110,-0x199fe35749f075d1d0,0x1af1dc8c4805b55450,0x14f1b6d641e96af50,0x980dd6e10e3d6f0,-1,-1,1,1,-1,-1,1],
[-0x1a64f46160b4ab8f7bd43b30,0x741dda9224997b102e42,-0xa4dfb61ada1c7e7962,-0x4fa6508408a42084fc6,-0x18f2a4642b3318b1de,0x1ad674d33950c724fe,0x14926463d4d69846e,0x9af91af3e617b3a,-1,-1,1,1,-1,-1,1],
[-0x1da6379a8d251cb39a27e440,0x7a5ab5b66de674b147a0,-0xbbe9a2ed2e41669550,-0x47931a519c8af7871d0,-0x18832fc76a94b95390,0x1a773579029fd39790,0x1430f3b161ed12190,0x9e86de766687530,-1,-1,1,1,-1,-1,1],
[-0x2136561546632a614dd79060,0x7f2142edef7e78a36888,-0xd18082e3d7a7ab8444,-0x3e8e8857a944c172bb4,-0x1859219b558dc16184,0x19d315a0b37591e564,0x13d05a852a6a47fc4,0xa2b1eea25d4290c,-1,-1,1,1,-1,-1,1],
[-0x24f4e55e1ef9ac21ab17cb00,0x825497827bd884386056,-0xe4d75dba4ddb3d0f80,-0x34f5258c8f9063aea70,-0x18778005221150d810,0x18e7d00002ac458e30,0x1374323e7be87f490,0xa773b8e6be5d390,-1,-1,1,1,-1,-1,1]]

private def poly_root0s011 : List (List ℤ) := [[-0x103a28dc722d62fbd0084200,-0x3b86a76f4824d46ee4a,-0x1810225182d64b9cba,-0x3b6876034208da7427e,-0x1af784c7e51cf86716,0xe05090bd802636bd6,0x15f6498d13de4fa66,0xa36d298188573c2,-1,-1,1,1,-1,-1,1],
[-0x10620551238db280ec93a400,0x9442232273a995d7636,-0x141d5f6b0356d5d85a,-0x45ace40b18052e94dfe,-0x1c7ba7bc1cd3cf9d76,0x101f71adb2ef538616,0x1636d3581af25e086,0x9f4728a06e398c2,-1,-1,1,1,-1,-1,1],
[-0x1099eb07c77e0c0597184c00,0x167f8d4971d1f768c2d6,-0x158c76e683ba9c7afa,-0x4e5f06de81052fab2fe,-0x1d5781dd26324d7696,0x122da864e90166cf16,0x1654ab1f1cf2c7ca6,0x9becfb813aafcc2,-1,-1,1,1,-1,-1,1],
[-0x10ec2dfc71ae60980d7ea740,0x23cf30b7197c2adff986,-0x1bf47689d1507eb98a,-0x5552c241d8fac2490de,-0x1da28b66c1a920ab66,0x14186eb911838ba3b6,0x16567430651dd50a6,0x99560e2798cc6e2,-1,-1,1,1,-1,-1,1],
[-0x1164e43be700fcad92679880,0x310609ca63b85282b8be,-0x26dbf5ad0590cd7a4a,-0x5a64c70fe4020c85c9e,-0x1d78026051ff68fc96,0x15d05c057796018016,0x164162c4b0dd0db66,0x977ba05b9f9c802,-1,-1,1,1,-1,-1,1],
[-0x1211ab64c28599305f948ea0,0x3df58ae4e27b6799f6f2,-0x35b961946fb6200936,-0x5d7cc11518326fa558e,-0x1cf4f527ef5d62eac6,0x174c10738c23c7cee6,0x16197eec0749dbf16,0x96588b0874a6e52,-1,-1,1,1,-1,-1,1],
[-0x130123b4ac4129573b264c60,0x4a6e8191429c951f4b08,-0x47f3fa48ebd4288c52,-0x5e8f037a70b4434156e,-0x1c36978ddb264a7876,0x18869e55c6f3d0aac6,0x15e1e6491795d8ae6,0x95e8f309b947eb2,-1,-1,1,1,-1,-1,1],
[-0x14420cbf8374f3e2bf28a652,0x564204f679d06e2194bf,-0x5ce55ab880ba7ba93f,-0x5d9db9c09aaa2153281,-0x1b58df1760d0f20515,0x197e282d4c44fb4435,0x159d0bf0883e8b17d,0x9629ee6c99c88ff,-1,-1,1,1,-1,-1,1],
[-0x15e1f9f425ce5f6c298a2c10,0x614260981a84a54bd7f6,-0x73db66e91df13ecd82,-0x5ab9a34c4c7c927ea16,-0x1a7563002fee8a508e,0x1a32b1a4ac63d99e8e,0x154cf5c1a0f46359e,0x971921295510c6a,-1,-1,1,1,-1,-1,1],
[-0x17eba4b60a0a3270786039c8,0x6b43ef5493ede7731dc2,-0x8c1a7b07531db08ae6,-0x56025f849816e9fca0a,-0x19a27c913b8f18b6b2,0x1aa521ca12a9455692,0x14f3768db91cb9662,0x98b4565a13d40f6,-1,-1,1,1,-1,-1,1],
[-0x1a64f46160b4ab8f7bd43b30,0x741dda9224997b102e42,-0xa4dfb61ada1c7e7962,-0x4fa6508408a42084fc6,-0x18f2a4642b3318b1de,0x1ad674d33950c724fe,0x14926463d4d69846e,0x9af91af3e617b3a,-1,-1,1,1,-1,-1,1],
[-0x1d4ce5449e4fc92241885af4,0x7baab18b45d44689f620,-0xbd633b2acd1fdc0fec,-0x47e21a5d5c5a7d9733c,-0x1874092a6979c5b43c,0x1ac71bb57795d4cfac,0x142bca55da6a1e98c,0x9de45f06bdf1f84,-1,-1,1,1,-1,-1,1],
[-0x209980c457633b74a968b4b0,0x81c8ccab5638df356aae,-0xd4da439b621f4de5a2,-0x3effc4f4aae4de81466,-0x18305c8edcbb8a66fe,0x1a7687dc3f86e93bbe,0x13c2150cca0a3cc0e,0xa17222893e6197a,-1,-1,1,1,-1,-1,1],
[-0x2436173649168609759b4008,0x865a70ec49b642efbf8e,-0xea78dd8f04e71cccb2,-0x3555866dc8f86a841ca,-0x182cd2c955c0125ef2,0x19e2e14860fd7a5352,0x1358398161d099762,0xa59d32b5351cd56,-1,-1,1,1,-1,-1,1],
[-0x2801df724f60a49f081e8430,0x8945a7262560de37c0d4,-0xfd733114a91564386a,-0x2b443c30b9a58374e86,-0x186a517ac0bf7b55ce,0x1908e5626729d0713e,0x12f1d52e97db6533e,0xaa5efcf996377da,-1,-1,1,1,-1,-1,1]]

private def poly_root0s012 : List (List ℤ) := [[-0x13823de52e3911e7f20e7b00,-0x28463f19401f4c26498,-0x1c96ced985856334d8,-0x3b1d6489fb737e0f948,-0x1a3a7ce0a1333429e8,0xd73e5e9e1d3f496e8,0x15cb6db1cd70eb4a8,0xa6faed0408c6db8,-1,-1,1,1,-1,-1,1],
[-0x139d3614016addb8a71fb300,0xb8ef926024144303368,-0x1ad02a557ad416c4d8,-0x45697765ee855af1f48,-0x1b8a3fcbd8ba47e968,0xfa0a32805e75087e8,0x1604f93bb7f9d2228,0xa2d4ec22eea92b8,-1,-1,1,1,-1,-1,1],
[-0x13cb3bafa5a3ad40d8e41300,0x19be9d8ce2b897f79b68,-0x1e8c6fb9e9ca6eb2d8,-0x4dcd25fe70671eb6c48,-0x1c41ba1a94e502b068,0x11b704272ab2d6d968,0x161d35e631206fca8,0x9f7abf03bb1f6b8,-1,-1,1,1,-1,-1,1],
[-0x141695a73b67809a33de5e00,0x27dfc36ade3746396228,-0x274c36f53a7221a938,-0x542be317bbb82f70948,-0x1c78ada7d864e59248,0x13a3b02f9a7f52bac8,0x161a43698b5913788,0x9ce3d1aa193c0d8,-1,-1,1,1,-1,-1,1],
[-0x148b40a7bcd40fad39931100,0x35c599e474b52394f108,-0x3481323f911c8fb478,-0x58720a282c1a8399388,-0x1c49afb1ae24a03da8,0x155a5dc5c11ce54ba8,0x1600e5de7a1e7db68,0x9b0963de200c1f8,-1,-1,1,1,-1,-1,1],
[-0x1536b6fab4511e3c5d272480,0x43421de973a8f4debc58,-0x458eba199074840240,-0x5a96afa9773bcf05578,-0x1bd0650a20e63b8058,0x16d41a1be2e3bac858,0x15d4c74d7c06322d8,0x99e64e8af516848,-1,-1,1,1,-1,-1,1],
[-0x16276e8250619f0be4a0f580,0x50270538bb05ffac7e00,-0x59cb02baf061702af8,-0x5a9cf9ff5b96d3cf5d8,-0x1b2804e49f2bf4c638,0x180dc5c859e5422b38,0x1598b807ac809f378,0x9976b68c39b78a8,-1,-1,1,1,-1,-1,1],
[-0x176bf88206901fcf71a21c78,0x5c46af89ef2e72174d6f,-0x7080d5bac30a147759,-0x589508f4957ba69938b,-0x1a6a1ed6d79b47a267,0x1906c50aaebceaf587,0x154eed1e672ce3cef,0x99b7b1ef1a382f5,-1,-1,1,1,-1,-1,1],
[-0x1911b8e8bf27d095db19a8c0,0x677511cdde2c439867c0,-0x88f1aabb4144889360,-0x549c71ceeaedb5844a0,-0x19ada0a41a09a27220,0x19bfe1e9e26f6cd220,0x14f93c4f26a7fc720,0x9aa6e4abd580660,-1,-1,1,1,-1,-1,1],
[-0x1b233a75108cd26aef2fbee0,0x71888f765e8230e57b04,-0xa257f9e2f7c198200c,-0x4ede55fb1ee6613ef14,-0x1906186a49624328a4,0x1a3a5e763ec79cc4a4,0x149954b908bf1f904,0x9c4219dc9443aec,-1,-1,1,1,-1,-1,1],
[-0x1da6379a8d251cb39a27e440,0x7a5ab5b66de674b147a0,-0xbbe9a2ed2e41669550,-0x47931a519c8af7871d0,-0x18832fc76a94b95390,0x1a773579029fd39790,0x1430f3b161ed12190,0x9e86de766687530,-1,-1,1,1,-1,-1,1],
[-0x209980c457633b74a968b4b0,0x81c8ccab5638df356aae,-0xd4da439b621f4de5a2,-0x3effc4f4aae4de81466,-0x18305c8edcbb8a66fe,0x1a7687dc3f86e93bbe,0x13c2150cca0a3cc0e,0xa17222893e6197a,-1,-1,1,1,-1,-1,1],
[-0x23f2f1bb34be4cdccdfe9940,0x87b4325f9f05ee6a2450,-0xec5d5851ad82eb5490,-0x357507c8f9aac043410,-0x1814c3a546aa7560d0,0x1a3735153e2fc8cbd0,0x134f1e320c174a950,0xa4ffe60bbed1370,-1,-1,1,1,-1,-1,1],
[-0x279da64d4a7fad8603ac3860,0x8c02739891e888d0ece4,-0x101a801a7f4844df1c4,-0x2b4dfd8957a985f2474,-0x18334a9a4613d2d284,0x19b69cdbbf1aa0e604,0x12db034c630a19724,0xa92af637b58c74c,-1,-1,1,1,-1,-1,1],
[-0x2b7891c795b9933162793000,0x8e9d165f181bfcb6ac08,-0x113f249b9b1913a29e0,-0x20ee9f76635bf1d3ab0,-0x188ad496ec748e60f0,0x18f088786ce6b40ef0,0x126965f26d84c4f70,0xadecc07c16a71d0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s013 : List (List ℤ) := [[-0x171235ccf25a633b5a571080,-0x13eaa2820a15d4df2e4,-0x2229ee60d2dce93444,-0x39bf312022ca22d53ec,-0x19cc0d18b61fd84ddc,0xc91b04ca5208317dc,0x15ab533282ef2a27c,0xab25fd2fff82194,-1,-1,1,1,-1,-1,1],
[-0x171f8c10a04a48b5545ce480,0xdc01f10592dc68bbd1c,-0x229d3262b9bda04084,-0x43e924e238e601cb3ec,-0x1ae7b0367e22f2627c,0xed0260456ebb872dc,0x15dce2b2bdac6bf1c,0xa6fffc4ee564694,-1,-1,1,1,-1,-1,1],
[-0x1743a6d29b205feeb80a7480,0x1cb7bce68d51dc8c965c,-0x289ad38c3cc897b444,-0x4be054126f72ac7fa2c,-0x1b7baf01923313c37c,0x10eee623b21b54c4fc,0x15ee86781ab8bffbc,0xa3a5cf2fb1daa94,-1,-1,1,1,-1,-1,1],
[-0x1788902026e36946c3752500,0x2b7df73e90aa222a24dc,-0x339002c26f95abaaec,-0x519767f2268fd18cfac,-0x1b9f9470108e78bddc,0x12de47cbbcd8d64f9c,0x15e5daa4f3be7c93c,0xa10ee1d60ff74b4,-1,-1,1,1,-1,-1,1],
[-0x17fa00913d9b23a21e30b180,0x39e6dc2ab1146d8ede54,-0x42dcabf89159d201cc,-0x5509dddf09b4762ab6c,-0x1b6ce733b52992131c,0x1494f3e62c5394ccdc,0x15c73331f2499adfc,0x9f34740a16c75d4,-1,-1,1,1,-1,-1,1],
[-0x18a52ad71b810874402ef6c0,0x47c59fa0af6c42e3d5a4,-0x55d43cb7411b9a9bce,-0x563d7f27f71b125705c,-0x1afd9547aded8e9b0c,0x160e405ff9e5fca18c,0x1595dc200c6bb80ec,0x9e115eb6ebd1c24,-1,-1,1,1,-1,-1,1],
[-0x19983dd4fd935d5659002040,0x54ed8add611c7f7c3f2e,-0x6bbf0d04ee0ca2fa68,-0x55436b7d4959336dc3c,-0x1a6aa226e6bd0fd1bc,0x1748bf8c95800b06ec,0x1554586ec9d417e1c,0x9da1c6b83072c84,-1,-1,1,1,-1,-1,1],
[-0x1ae188707183948608cde7b4,0x6132ef677f953cc79909,-0x83dc45795d55f09d37,-0x5238bbfd53b1748bdef,-0x19cb1441d96e8660eb,0x184501fc0ac60edebb,0x15049f2c3b4371233,0x9de2c21b10f36d1,-1,-1,1,1,-1,-1,1],
[-0x1c8e344c5dafceb603154520,0x6c6c11a26bf78cef49fc,-0x9d641d461ea52599ac,-0x4d46c4dde1ae9c1e9c4,-0x19331e4aedebb3b454,0x1904890e6e52b1e414,0x14a855f40e434ca34,0x9ed1f4d7cc3ba3c,-1,-1,1,1,-1,-1,1],
[-0x1ea89c4574f8a999a0e37650,0x7671fee1ad48b3048a30,-0xb78a4afdc8c882dc34,-0x46a2fbb38a96adfe238,-0x18b380f076a5cda838,0x1988e88ee88b4deb98,0x144108332708bf4f8,0xa06d2a088afeec8,-1,-1,1,1,-1,-1,1],
[-0x2136561546632a614dd79060,0x7f2142edef7e78a36888,-0xd18082e3d7a7ab8444,-0x3e8e8857a944c172bb4,-0x1859219b558dc16184,0x19d315a0b37591e564,0x13d05a852a6a47fc4,0xa2b1eea25d4290c,-1,-1,1,1,-1,-1,1],
[-0x2436173649168609759b4008,0x865a70ec49b642efbf8e,-0xea78dd8f04e71cccb2,-0x3555866dc8f86a841ca,-0x182cd2c955c0125ef2,0x19e2e14860fd7a5352,0x1358398161d099762,0xa59d32b5351cd56,-1,-1,1,1,-1,-1,1],
[-0x279da64d4a7fad8603ac3860,0x8c02739891e888d0ece4,-0x101a801a7f4844df1c4,-0x2b4dfd8957a985f2474,-0x18334a9a4613d2d284,0x19b69cdbbf1aa0e604,0x12db034c630a19724,0xa92af637b58c74c,-1,-1,1,1,-1,-1,1],
[-0x2b5808b496818cf0090cf050,0x900298c3846a4c511e28,-0x11646eb8e0eb86b865e,-0x20d695f46e6f37373d8,-0x186d4426e0bc3252b8,0x194ae6a2af43e6f338,0x125bab43e5e8dcf38,0xad560663ac47b28,-1,-1,1,1,-1,-1,1],
[-0x2f440f371803bd29fc5127a0,0x92484c05858e3905063a,-0x127942dac606fa1a9b8,-0x165510188088e7f1114,-0x18d7c8388c2c1ff2d4,0x189a9cf346a07e77e4,0x11ddd71a3192eabb4,0xb217d0a80d625ac,-1,-1,1,1,-1,-1,1]]

private def poly_root0s014 : List (List ℤ) := [[-0x1acbeb8f4bd030e1a07d90c0,0xfcecadc387169ec48,-0x287aedb9ba2463e7f8,-0x376a74aaae0f07b57e8,-0x19bfc237f7c96d2348,0xb6800a8afc2d5c388,0x15996a59eccc22388,0xafe7c774609cc18,-1,-1,1,1,-1,-1,1],
[-0x1acb4230ce4f8afde87568c0,0xfc787e9485a4a1ef908,-0x2b2105a2041287db48,-0x414c4ff1c0013887728,-0x1aa72b793260fe65d8,0xdb639a51933c1e4a8,0x15c204238d012c938,0xabc1c693467f118,-1,-1,1,1,-1,-1,1],
[-0x1ae592eb7d1e9a8ffa4d48c0,0x1f5513b2691e04216d58,-0x334051215539f43b98,-0x48be422289080b400e8,-0x1b17bfcf9a2bf08228,0xfdc3dd822e77c4708,0x15cc1556e336a49e8,0xa867997412f5518,-1,-1,1,1,-1,-1,1],
[-0x1b24800e927bda6d05ba0fc0,0x2e8f6583b4d69dba2fe0,-0x40360dd8d23bde6678,-0x4dc16c3f5cffc3f5ee8,-0x1b286604b7d0097618,0x11cdde5397cb0c7d88,0x15bcb680504ce7bf8,0xa5d0ac1a7111f38,-1,-1,1,1,-1,-1,1],
[-0x1b9359a6d6a4776ae3dbaec0,0x3d4c0842fc3bd07c30d4,-0x5153d9740b1a55e508,-0x505f85d62302d0fee28,-0x1af142cc31773832c8,0x138489a29f1c55d3c8,0x1597cb7873e127b88,0xa3f63e4e77e2058,-1,-1,1,1,-1,-1,1],
[-0x1c3eede73c066bffa587e040,0x4b60043711a1e5db71ee,-0x65e0ad62c69aceae8c,-0x50ac0166aa63923a298,-0x1a8a516573bb5dae68,0x14fdba1ec8cd182df8,0x15604238bb811b3e8,0xa2d328fb4cec6a8,-1,-1,1,1,-1,-1,1],
[-0x1d35105864c4541ed1923140,0x58a0d1b918fd3c8c5533,-0x7d1a75e57121188af0,-0x4ec4cd6a4e45093d678,-0x1a0a3af1ddd3bad358,0x16399751ce3ff06358,0x1518506f1b1adb798,0xa26390fc918d708,-1,-1,1,1,-1,-1,1],
[-0x1e83c26846eea68c76b64f98,0x64e54caf470320900572,-0x96381f360850b706a5,-0x4ad2b7fdb86141c3beb,-0x198569167d33805bf7,0x1739c8ae5cce5bc5e7,0x14c1af265890b703f,0xa2a48c5f720e155,-1,-1,1,1,-1,-1,1],
[-0x2037f1f8ec8cd9edfb724180,0x70069cc1d5b997d2cb6c,-0xb06bf3975cc28d6940,-0x45097b2d938c41be740,-0x190d508064c8fdaa80,0x180077ea3f86c289c0,0x145dd3d85458c3000,0xa393bf1c2d564c0,-1,-1,1,1,-1,-1,1],
[-0x225bd230d9b254df83dfb220,0x79e1063af4c7c5412294,-0xcae62514831cd22044,-0x3da777e6fe825066874,-0x18afefe2ac0cebac54,0x188f81443d918cbea4,0x13ee263fb90ff2d94,0xa52ef44cec1994c,-1,-1,1,1,-1,-1,1],
[-0x24f4e55e1ef9ac21ab17cb00,0x825497827bd884386056,-0xe4d75dba4ddb3d0f80,-0x34f5258c8f9063aea70,-0x18778005221150d810,0x18e7d00002ac458e30,0x1374323e7be87f490,0xa773b8e6be5d390,-1,-1,1,1,-1,-1,1],
[-0x2801df724f60a49f081e8430,0x8945a7262560de37c0d4,-0xfd733114a91564386a,-0x2b443c30b9a58374e86,-0x186a517ac0bf7b55ce,0x1908e5626729d0713e,0x12f1d52e97db6533e,0xaa5efcf996377da,-1,-1,1,1,-1,-1,1],
[-0x2b7891c795b9933162793000,0x8e9d165f181bfcb6ac08,-0x113f249b9b1913a29e0,-0x20ee9f76635bf1d3ab0,-0x188ad496ec748e60f0,0x18f088786ce6b40ef0,0x126965f26d84c4f70,0xadecc07c16a71d0,-1,-1,1,1,-1,-1,1],
[-0x2f440f371803bd29fc5127a0,0x92484c05858e3905063a,-0x127942dac606fa1a9b8,-0x165510188088e7f1114,-0x18d7c8388c2c1ff2d4,0x189a9cf346a07e77e4,0x11ddd71a3192eabb4,0xb217d0a80d625ac,-1,-1,1,1,-1,-1,1],
[-0x33432afabd672cef38e156c0,0x9438dbe323e0ec1a5eb9,-0x137a07460a4c10a0988,-0xbddaa197ee1b6ac750,-0x194c8c02066863c5d0,0x18011f63bf1f467010,0x1152d273d3afc8650,0xb6d99aec6e7d030,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0 : Planes := [poly_root0s00,poly_root0s01,poly_root0s02,poly_root0s03,poly_root0s04,poly_root0s05,poly_root0s06,poly_root0s07,poly_root0s08,poly_root0s09,poly_root0s010,poly_root0s011,poly_root0s012,poly_root0s013,poly_root0s014].map (fun p => p.map (fun row => recoverRow (poly_root0s0Scales.zipWith (· * ·) row)))

private theorem p_root0s0 : (bisectPair rootPolyDegree poly_root0 .y).1 = poly_root0s0 := by
  decide +kernel

private def t_root0s0s0 : SignTree := .split .x
  (.polynomial)
  (.split .y
    (.polynomial)
    (.polynomial))

private def poly_root0s0s0Scales : List ℤ := [0x5b00000000000000,0x3cf0000000000000000,0x3ca50000000000000000,0xfd2000000000000000,0x5eec000000000000000,0x17bb000000000000000,0x1347f000000000000000,0xb124ed00000000000000,0x3900dfdff289b9df6900000000000000000,0x1ff152cdb7a02e5d4c80000000000000000,0xf59238d1e2cbd6711c0000000000000000,0xbc2e9140ab3585ce0e0000000000000000,0x67b4c42bc7545a65090000000000000000,0xc8cb41e85984d99a8c8000000000000000,0x1b2367fd5159172e849c000000000000000]

private def poly_root0s0s00 : List (List ℤ) := [[-0x2321054dcad658e72c00000,-0x2ba43b4b223f2357000,-0x34128a81f6d52cdc00,-0x2344b0f49f5f15da800,-0x180f2f0f4f837a4400,0x13ba52bb557462000,0x16ba172ffcfe6fc00,0xa8f5f3fc52bc800,-1,-1,1,1,-1,-1,1],
[-0x24f49bc91469d8cf8700000,-0x44e14181e813bf50100,-0x2f36e2481a57e23100,-0x21dee1d224bb7c4d300,-0x1a7cca5582e55b0f00,0x23c7e80146a2ca700,0x172095f292adfaf00,0xa4cff31b389ed00,-1,-1,1,1,-1,-1,1],
[-0x28f36ed2bcde0f355440000,-0x59489a267b17f997900,-0x29bc95026b07d3fd00,-0x2241874b5625ec20f00,-0x1c8c3151c357ccab00,0x3db06640c5963e300,0x1755201ecaaaf3b00,0xa175c5fc0515100,-1,-1,1,1,-1,-1,1],
[-0x2f7f9890a7b76f226030000,-0x687d60ad719c6cc65a0,-0x241ab5fae941b6c8a0,-0x241bca33c5af0f9cae0,-0x1e177ad8bca089fc60,0x5c73949ce02998460,0x17640074a0e154160,0x9eded8a26331b20,-1,-1,1,1,-1,-1,1],
[-0x39144bc9da4037cdc250000,-0x725f34e45ef24e92e40,-0x1ebf2147d3e115a040,-0x270e9beec5d1b71cfc0,-0x1f0edaaf09d65c9bc0,0x7c3cd4aba2b42aec0,0x17573c8d3ffd355c0,0x9d046ad66a01c40,-1,-1,1,1,-1,-1,1],
[-0x464581969068e4475310000,-0x7703fa9400cc48d26d0,-0x1a0aa091e26d04f950,-0x2ab436c4b4de10cb870,-0x1f73f31f69672af930,0x9a3570b547c6e30b0,0x1736e6cb8cc2e8e30,0x9be155833f0c290,-1,-1,1,1,-1,-1,1],
[-0x57bad654da3b62c35d64000,-0x76af9240b38989c9870,-0x164e0df97c2c99a1f0,-0x2ea6ae86a8b466c9e10,-0x1f559c9cd39f002c10,0xb45b132a7b62b0dd0,0x17096f538fb0dc310,0x9b71bd8483ad2f0,-1,-1,1,1,-1,-1,1],
[-0x6e244cf9e1aa4fd3bcfc800,-0x71ca4bfcc850ed7ecf1,-0x13c84fe4c571172c49,-0x328597814b5e332f063,-0x1ecc20077fdf8a7eff,0xc95a4bf7089870ddf,0x16d3f35e26d310807,0x9bb2b8e7642dd3d,-1,-1,1,1,-1,-1,1],
[-0x8a28503473f302d8049f000,-0x68d6d54057e221c2a48,-0x12a508805c63c94708,-0x35fac9bfb9145937058,-0x1df5e02be4b78dc738,0xd86d0856488290338,0x169a8a3e69afee778,0x9ca1eba41f760a8,-1,-1,1,1,-1,-1,1],
[-0xac4b430e3bdec8dd2432800,-0x5c6862ba2d02a69eb04,-0x12fbd3bc9ea57b7464,-0x38be469f3041530434c,-0x1cf46f12bf09c696bc,0xe13ce1cea988a7b3c,0x16608f6e29363e9dc,0x9e3d20d4de39534,-1,-1,1,1,-1,-1,1],
[-0xd4d21ba0dc19e7f35dd8c00,-0x4d19d70d616c8ce00d8,-0x14cfee91510d829118,-0x3a9946b4640e2351588,-0x1bea0bb92c72bb58a8,0xe3c928f9a5dd48b28,0x1628e8f6f5940f268,0xa081e56eb07cf78,-1,-1,1,1,-1,-1,1],
[-0x103a28dc722d62fbd0084200,-0x3b86a76f4824d46ee4a,-0x1810225182d64b9cba,-0x3b6876034208da7427e,-0x1af784c7e51cf86716,0xe05090bd802636bd6,0x15f6498d13de4fa66,0xa36d298188573c2,-1,-1,1,1,-1,-1,1],
[-0x13823de52e3911e7f20e7b00,-0x28463f19401f4c26498,-0x1c96ced985856334d8,-0x3b1d6489fb737e0f948,-0x1a3a7ce0a1333429e8,0xd73e5e9e1d3f496e8,0x15cb6db1cd70eb4a8,0xa6faed0408c6db8,-1,-1,1,1,-1,-1,1],
[-0x171235ccf25a633b5a571080,-0x13eaa2820a15d4df2e4,-0x2229ee60d2dce93444,-0x39bf312022ca22d53ec,-0x19cc0d18b61fd84ddc,0xc91b04ca5208317dc,0x15ab533282ef2a27c,0xab25fd2fff82194,-1,-1,1,1,-1,-1,1],
[-0x1acbeb8f4bd030e1a07d90c0,0xfcecadc387169ec48,-0x287aedb9ba2463e7f8,-0x376a74aaae0f07b57e8,-0x19bfc237f7c96d2348,0xb6800a8afc2d5c388,0x15996a59eccc22388,0xafe7c774609cc18,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s01 : List (List ℤ) := [[-0x24f49bc91469d8cf8700000,-0x44e14181e813bf50100,-0x2f36e2481a57e23100,-0x21dee1d224bb7c4d300,-0x1a7cca5582e55b0f00,0x23c7e80146a2ca700,0x172095f292adfaf00,0xa4cff31b389ed00,-1,-1,1,1,-1,-1,1],
[-0x27d69b86f1fbd0f5e0d0000,-0x4e97a9e0908e4c7b200,-0x27dd2c6701ea39d000,-0x22087645f0bbff4ee00,-0x1d3bf6c82c33432200,0x382ccc8354f7ece00,0x178259c49cda47600,0xa0a9f23a1e81200,-1,-1,1,1,-1,-1,1],
[-0x2cb00afd349734a78790000,-0x50fd6851abccf34f800,-0x2076719f6e88942b00,-0x2404cccf1e32fecda00,-0x1f70aa0409b8715500,0x55181207bfa28fe00,0x17b38c24dd055cd00,0x9d4fc51aeaf7600,-1,-1,1,1,-1,-1,1],
[-0x33df210a332f8d66ad62000,-0x4c1d484be763870b2a0,-0x197c7544ddcc4962a0,-0x276fc4c12f20280ebe0,-0x2100c6986a01c38b60,0x75eceb36a8680ff60,0x17bff43d56513c6e0,0x9ab8d7c14914020,-1,-1,1,1,-1,-1,1],
[-0x3dddb592d6cbc9a9e824000,-0x40468a8606eb4935540,-0x135b6ecf2e3dd70f80,-0x2bdb726562f7fb8ccc0,-0x21e5f6a70845ada080,0x972772dc2e136fc40,0x17b12787297b38100,0x98de69f54fe4140,-1,-1,1,1,-1,-1,1],
[-0x4b40ac37e6ba959cb3e9000,-0x2e04f3d40ee72d637d0,-0xe6eb3e12f1a7c04d0,-0x30d70a2eba7124ecd70,-0x222948437c7022cf50,0xb630b982ab8b1d930,0x178eda5db2c3ba9d0,0x97bb54a224ee790,-1,-1,1,1,-1,-1,1],
[-0x5cb278986ae39219f12f000,-0x1616ed1518549cbb830,-0xafe595f945511e7e0,-0x35f4e6424814bbdc9d0,-0x21df3bea992af2b7c0,0xd136ea857babe6330,0x175f2f9366e807020,0x974bbca3698f7f0,-1,-1,1,1,-1,-1,1],
[-0x72e77b4c9a9ed77b3039500,0x69d8ada9831651a6cf,-0x93da6622820180e19,-0x3acfac549e203d392a3,-0x212441a8c41217116f,0xe7096d4198d95057f,0x1727065dd915b6497,0x978cb8064a1023d,-1,-1,1,1,-1,-1,1],
[-0x8e8b972149e9c2d40581800,0x27165a379cd6d1df3b8,-0x94a33c9134ee312c8,-0x3f0e99dd2a480bdd458,-0x2019a18654436f1af8,0xf6f8e7096f339b9b8,0x16ea45ee53bfbd6b8,0x987beac305585a8,-1,-1,1,1,-1,-1,1],
[-0xb029585498e59c1f7f49c00,0x4a407381ff9513d2cfc,-0xb2b934015dbe49624,-0x4268fca04fe9487714c,-0x1ee2cbd1037965d53c,0x100bb028138639e4bc,0x16ac260c6e3cc36dc,0x9a171ff3c41ba34,-1,-1,1,1,-1,-1,1],
[-0xd80c307c6b76e0b42c20400,0x6f01e7c8b6f57241aa8,-0xed3587988e1fe96f8,-0x44a8dd911139cfc4608,-0x1da30dd97de0001a08,0x10451e10937ecbd2e8,0x166f7408091690688,0x9c5be48d965f478,-1,-1,1,1,-1,-1,1],
[-0x10620551238db280ec93a400,0x9442232273a995d7636,-0x141d5f6b0356d5d85a,-0x45ace40b18052e94dfe,-0x1c7ba7bc1cd3cf9d76,0x101f71adb2ef538616,0x1636d3581af25e086,0x9f4728a06e398c2,-1,-1,1,1,-1,-1,1],
[-0x139d3614016addb8a71fb300,0xb8ef926024144303368,-0x1ad02a557ad416c4d8,-0x45697765ee855af1f48,-0x1b8a3fcbd8ba47e968,0xfa0a32805e75087e8,0x1604f93bb7f9d2228,0xa2d4ec22eea92b8,-1,-1,1,1,-1,-1,1],
[-0x171f8c10a04a48b5545ce480,0xdc01f10592dc68bbd1c,-0x229d3262b9bda04084,-0x43e924e238e601cb3ec,-0x1ae7b0367e22f2627c,0xed0260456ebb872dc,0x15dce2b2bdac6bf1c,0xa6fffc4ee564694,-1,-1,1,1,-1,-1,1],
[-0x1acb4230ce4f8afde87568c0,0xfc787e9485a4a1ef908,-0x2b2105a2041287db48,-0x414c4ff1c0013887728,-0x1aa72b793260fe65d8,0xdb639a51933c1e4a8,0x15c204238d012c938,0xabc1c693467f118,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s02 : List (List ℤ) := [[-0x28f36ed2bcde0f355440000,-0x59489a267b17f997900,-0x29bc95026b07d3fd00,-0x2241874b5625ec20f00,-0x1c8c3151c357ccab00,0x3db06640c5963e300,0x1755201ecaaaf3b00,0xa175c5fc0515100,-1,-1,1,1,-1,-1,1],
[-0x2cb00afd349734a78790000,-0x50fd6851abccf34f800,-0x2076719f6e88942b00,-0x2404cccf1e32fecda00,-0x1f70aa0409b8715500,0x55181207bfa28fe00,0x17b38c24dd055cd00,0x9d4fc51aeaf7600,-1,-1,1,1,-1,-1,1],
[-0x3229ae725456d35f2b10000,-0x3f777d1e0b120ebf100,-0x17c8b8897735c3aa00,-0x278229cdfebf54da600,-0x21a9ceab9f65356a00,0x73cb505bd6e0d2e00,0x17e2c9ddb90fea600,0x99f597fbb76da00,-1,-1,1,1,-1,-1,1],
[-0x39bfa2755837cd1bd40a000,-0x252c00bf0a60d821da0,-0x1026bdca5eedcd18a0,-0x2c49165dabd5e786be0,-0x2327bccd64f109d260,0x958d60eacf2e492e0,0x17ee1cdd6922a4a60,0x975eaaa2158a420,-1,-1,1,1,-1,-1,1],
[-0x43eef771da8ac0ffcff4000,-0x2d8323bec830945400,-0x9f312c3fef7f1a2c0,-0x31e315a5adb8ca696c0,-0x23ec29004eb21edac0,0xb7284b7964bef5440,0x17deaa7d040c16140,0x95843cd61c5a540,-1,-1,1,1,-1,-1,1],
[-0x51518397c6bc2ffd182d000,0x2687b5dbbcd638cd8b0,-0x57cab662551e78cd0,-0x37da10ffdc3b5f8d430,-0x240643cd08e0893210,0xd642a1f22c1ffc390,0x17bbc9105d88c3170,0x94612782f164b90,-1,-1,1,1,-1,-1,1],
[-0x6297efe2928fe2a083db000,0x55c380be723809dbac0,-0x2fcf366558c305ed0,-0x3dbdd7731352d6ecf10,-0x238f0cb1952cd476b0,0xf139482e684b1d650,0x178b4e185694c4030,0x93f18f843605bf0,-1,-1,1,1,-1,-1,1],
[-0x787d993dc38705b284a1900,0x898311c66b6a7a8429f,-0x296ae432e831a2069,-0x4328c788f16bc8acba3,-0x22a60fdfedfe0061ff,0x106fd261e2dbb7aaff,0x1751dac7377f49b27,0x94328ae7168663d,-1,-1,1,1,-1,-1,1],
[-0x93b5abd541b404212573800,0xc052daeae55e6a9a078,-0x4557cdd4e425f1788,-0x47c3a97f7013b971b58,-0x216e8b4ebb8665a1b8,0x116f4a8f52973ecb38,0x1713262c7da7d56f8,0x9521bda3d1ce9a8,-1,-1,1,1,-1,-1,1],
[-0xb4d1d8d8cb54b495dedac00,0xf8afec617e26a81a1bc,-0x82de36f8d61577ae4,-0x4b48bfd727855835ecc,-0x200cf7b326deff6e7c,0x120e0f80162e71dd7c,0x16d2445d86ccecbdc,0x96bcf2d49091e34,-1,-1,1,1,-1,-1,1],
[-0xdc242fe19e75ade82bd6400,0x13112de7404167109d88,-0xdfdaab06b25b089d8,-0x4d86143f0da644f8c88,-0x1ea4f1fad75896eee8,0x124c6c1d14fb1a7928,0x1691e9f083d4119a8,0x9901b76e62d5878,-1,-1,1,1,-1,-1,1],
[-0x1099eb07c77e0c0597184c00,0x167f8d4971d1f768c2d6,-0x158c76e683ba9c7afa,-0x4e5f06de81052fab2fe,-0x1d5781dd26324d7696,0x122da864e90166cf16,0x1654ab1f1cf2c7ca6,0x9becfb813aafcc2,-1,-1,1,1,-1,-1,1],
[-0x13cb3bafa5a3ad40d8e41300,0x19be9d8ce2b897f79b68,-0x1e8c6fb9e9ca6eb2d8,-0x4dcd25fe70671eb6c48,-0x1c41ba1a94e502b068,0x11b704272ab2d6d968,0x161d35e631206fca8,0x9f7abf03bb1f6b8,-1,-1,1,1,-1,-1,1],
[-0x1743a6d29b205feeb80a7480,0x1cb7bce68d51dc8c965c,-0x289ad38c3cc897b444,-0x4be054126f72ac7fa2c,-0x1b7baf01923313c37c,0x10eee623b21b54c4fc,0x15ee86781ab8bffbc,0xa3a5cf2fb1daa94,-1,-1,1,1,-1,-1,1],
[-0x1ae592eb7d1e9a8ffa4d48c0,0x1f5513b2691e04216d58,-0x334051215539f43b98,-0x48be422289080b400e8,-0x1b17bfcf9a2bf08228,0xfdc3dd822e77c4708,0x15cc1556e336a49e8,0xa867997412f5518,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s03 : List (List ℤ) := [[-0x2f7f9890a7b76f226030000,-0x687d60ad719c6cc65a0,-0x241ab5fae941b6c8a0,-0x241bca33c5af0f9cae0,-0x1e177ad8bca089fc60,0x5c73949ce02998460,0x17640074a0e154160,0x9eded8a26331b20,-1,-1,1,1,-1,-1,1],
[-0x33df210a332f8d66ad62000,-0x4c1d484be763870b2a0,-0x197c7544ddcc4962a0,-0x276fc4c12f20280ebe0,-0x2100c6986a01c38b60,0x75eceb36a8680ff60,0x17bff43d56513c6e0,0x9ab8d7c14914020,-1,-1,1,1,-1,-1,1],
[-0x39bfa2755837cd1bd40a000,-0x252c00bf0a60d821da0,-0x1026bdca5eedcd18a0,-0x2c49165dabd5e786be0,-0x2327bccd64f109d260,0x958d60eacf2e492e0,0x17ee1cdd6922a4a60,0x975eaaa2158a420,-1,-1,1,1,-1,-1,1],
[-0x41858d491addcb020097400,0xb79462820332fc4480,-0x87f20b0bf96c68800,-0x3230d2dd1e9eac4c680,-0x248542857efc103f90,0xb774e3ed489ecf5c0,0x17f93a52eae39c1c0,0x94c7bd4873a6e40,-1,-1,1,1,-1,-1,1],
[-0x4bb4b5779537c3bf1b9a800,0x44accd8773c8d0b4020,-0x2d82c4fc142d76020,-0x38ad63f898ddf7f0c80,-0x2521c75229053b99e0,0xd8b89cbdf94bf4420,0x17ea01d6e873e5de0,0x92ed4f7c7a76f60,-1,-1,1,1,-1,-1,1],
[-0x58eed0af966635043a35a00,0x850a32faefbe5838050,0x90fc28817a28d318,-0x3f4859690c9e3b7d170,-0x2511705f4381e2e7b0,0xf73a59c5c8bac9330,0x17c76bb5ad0c1fdf0,0x91ca3a294f815b0,-1,-1,1,1,-1,-1,1],
[-0x69ecffe29fbadf3e247d600,0xcafa2dae22bc0521018,0x19620167784e27450,-0x45936762244c5175ed0,-0x2470adb9f3abf7d5c0,0x11183eeef1b4316010,0x1797001e85e737da0,0x915aa22a9422610,-1,-1,1,1,-1,-1,1],
[-0x7f732ecbc0dda3aa8fa5c20,0x114bf5bfc23409023287,0x28ad10ef9b0ec40f,-0x4b2c996e10ab7512323,-0x2361365e89d693adbf,0x126a66ddf0a3c88c3f,0x175d22407075f6797,0x919b9d8d74a305d,-1,-1,1,1,-1,-1,1],
[-0x9a3cb4904f354ba8145c900,0x1608360aa7a787796478,-0x3ae2bf5f6ca0f7d28,-0x4fc1bfab1d908605378,-0x220767a48514e5ebd8,0x1361d1b74b16959a18,0x171d59091d0469598,0x928ad04a2feb3c8,-1,-1,1,1,-1,-1,1],
[-0xbae29acc46efd605c5ce080,0x1ac638ecb667a2ca5afc,-0x9cdd2de995f3f2b54,-0x53131c6bddf3683b5ec,-0x2088049fc06301829c,0x13fb40733e88e9dbdc,0x16da94dbafb8f47bc,0x9426057aeeae854,-1,-1,1,1,-1,-1,1],
[-0xe1bd1943e5f023e5a594700,0x1f67c6353d901403d158,-0x11fef8a4390ae30b78,-0x54f5583abfe54ee8ba8,-0x1f06520dd58005dca8,0x143722940c02a847c8,0x16977194a9d4d3c28,0x966aca14c0f2298,-1,-1,1,1,-1,-1,1],
[-0x10ec2dfc71ae60980d7ea740,0x23cf30b7197c2adff986,-0x1bf47689d1507eb98a,-0x5552c241d8fac2490de,-0x1da28b66c1a920ab66,0x14186eb911838ba3b6,0x16567430651dd50a6,0x99560e2798cc6e2,-1,-1,1,1,-1,-1,1],
[-0x141695a73b67809a33de5e00,0x27dfc36ade3746396228,-0x274c36f53a7221a938,-0x542be317bbb82f70948,-0x1c78ada7d864e59248,0x13a3b02f9a7f52bac8,0x161a43698b5913788,0x9ce3d1aa193c0d8,-1,-1,1,1,-1,-1,1],
[-0x1788902026e36946c3752500,0x2b7df73e90aa222a24dc,-0x339002c26f95abaaec,-0x519767f2268fd18cfac,-0x1b9f9470108e78bddc,0x12de47cbbcd8d64f9c,0x15e5daa4f3be7c93c,0xa10ee1d60ff74b4,-1,-1,1,1,-1,-1,1],
[-0x1b24800e927bda6d05ba0fc0,0x2e8f6583b4d69dba2fe0,-0x40360dd8d23bde6678,-0x4dc16c3f5cffc3f5ee8,-0x1b286604b7d0097618,0x11cdde5397cb0c7d88,0x15bcb680504ce7bf8,0xa5d0ac1a7111f38,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s04 : List (List ℤ) := [[-0x39144bc9da4037cdc250000,-0x725f34e45ef24e92e40,-0x1ebf2147d3e115a040,-0x270e9beec5d1b71cfc0,-0x1f0edaaf09d65c9bc0,0x7c3cd4aba2b42aec0,0x17573c8d3ffd355c0,0x9d046ad66a01c40,-1,-1,1,1,-1,-1,1],
[-0x3dddb592d6cbc9a9e824000,-0x40468a8606eb4935540,-0x135b6ecf2e3dd70f80,-0x2bdb726562f7fb8ccc0,-0x21e5f6a70845ada080,0x972772dc2e136fc40,0x17b12787297b38100,0x98de69f54fe4140,-1,-1,1,1,-1,-1,1],
[-0x43eef771da8ac0ffcff4000,-0x2d8323bec830945400,-0x9f312c3fef7f1a2c0,-0x31e315a5adb8ca696c0,-0x23ec29004eb21edac0,0xb7284b7964bef5440,0x17deaa7d040c16140,0x95843cd61c5a540,-1,-1,1,1,-1,-1,1],
[-0x4bb4b5779537c3bf1b9a800,0x44accd8773c8d0b4020,-0x2d82c4fc142d76020,-0x38ad63f898ddf7f0c80,-0x2521c75229053b99e0,0xd8b89cbdf94bf4420,0x17ea01d6e873e5de0,0x92ed4f7c7a76f60,-1,-1,1,1,-1,-1,1],
[-0x55bbf938e8d3babd0941000,0x94c2a484db2b7f0ecd0,0x1b79549d955428ba0,-0x3fc25bbfd3a8ec9e900,-0x2594c82fad3d216280,0xf935e3a783a05d380,0x17db72add9a3a3180,0x9112e1b08147080,-1,-1,1,1,-1,-1,1],
[-0x62b02b70c05e9c9977d9400,0xeba7340de2d30e94e88,0x394f03c34d5603f78,-0x46af659871c6c556f70,-0x255d322cafd73d0ff0,0x116bae63b578a63230,0x17b997469a50053b0,0x8fefcc5d56516d0,-1,-1,1,1,-1,-1,1],
[-0x73541b9aab5062f231e3c00,0x147685198276063fef34,0x2b02bde7c88106360,-0x4d0bd6e3a56183db750,-0x2499f11ec8a9e96710,0x12ffca0083400ec410,0x1789aa7ee3f2cf690,0x8f80345e9af2730,-1,-1,1,1,-1,-1,1],
[-0x8874e3de497cc0cf08a1e40,0x1a5f10f926aa76dacac3,-0xee88561ed1e140e1,-0x527cb2b65bdd1ee8f43,-0x236e0e31745c6c29ff,0x1442af58a21fd23d5f,0x174fd182691e621c7,0x8fc12fc17b7317d,-1,-1,1,1,-1,-1,1],
[-0xa2d618000e79c22db45d200,0x205174b8810d19fe5488,-0x7274d4075a24b46c8,-0x56b7af308dcf415ed18,-0x21fe47645eaccebbf8,0x152d51315d9dd681f8,0x170f631d0d0b57438,0x90b0627e36bb4e8,-1,-1,1,1,-1,-1,1],
[-0xc317a844b5b70c834a85100,0x262a8c09f5dfcd9ed05c,-0xfc33ed39e3e0bb374,-0x5985853d12c087ce18c,-0x206f030ae1b30f64bc,0x15bd15bf10641cf9fc,0x16cb2bffba47f15dc,0x924b97aef57e974,-1,-1,1,1,-1,-1,1],
[-0xe9970a1c825db4d7722b200,0x2bc76dd7ed970d23d270,-0x1a756bdf2112e5fcb8,-0x5ac390bac9460bd0648,-0x1ee29be3c6512842e8,0x15f28ce3cbb5280e68,0x1685af4d427126328,0x94905c48c7c23b8,-1,-1,1,1,-1,-1,1],
[-0x1164e43be700fcad92679880,0x310609ca63b85282b8be,-0x26dbf5ad0590cd7a4a,-0x5a64c70fe4020c85c9e,-0x1d78026051ff68fc96,0x15d05c057796018016,0x164162c4b0dd0db66,0x977ba05b9f9c802,-1,-1,1,1,-1,-1,1],
[-0x148b40a7bcd40fad39931100,0x35c599e474b52394f108,-0x3481323f911c8fb478,-0x58720a282c1a8399388,-0x1c49afb1ae24a03da8,0x155a5dc5c11ce54ba8,0x1600e5de7a1e7db68,0x9b0963de200c1f8,-1,-1,1,1,-1,-1,1],
[-0x17fa00913d9b23a21e30b180,0x39e6dc2ab1146d8ede54,-0x42dcabf89159d201cc,-0x5509dddf09b4762ab6c,-0x1b6ce733b52992131c,0x1494f3e62c5394ccdc,0x15c73331f2499adfc,0x9f34740a16c75d4,-1,-1,1,1,-1,-1,1],
[-0x1b9359a6d6a4776ae3dbaec0,0x3d4c0842fc3bd07c30d4,-0x5153d9740b1a55e508,-0x505f85d62302d0fee28,-0x1af142cc31773832c8,0x138489a29f1c55d3c8,0x1597cb7873e127b88,0xa3f63e4e77e2058,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s05 : List (List ℤ) := [[-0x464581969068e4475310000,-0x7703fa9400cc48d26d0,-0x1a0aa091e26d04f950,-0x2ab436c4b4de10cb870,-0x1f73f31f69672af930,0x9a3570b547c6e30b0,0x1736e6cb8cc2e8e30,0x9be155833f0c290,-1,-1,1,1,-1,-1,1],
[-0x4b40ac37e6ba959cb3e9000,-0x2e04f3d40ee72d637d0,-0xe6eb3e12f1a7c04d0,-0x30d70a2eba7124ecd70,-0x222948437c7022cf50,0xb630b982ab8b1d930,0x178eda5db2c3ba9d0,0x97bb54a224ee790,-1,-1,1,1,-1,-1,1],
[-0x51518397c6bc2ffd182d000,0x2687b5dbbcd638cd8b0,-0x57cab662551e78cd0,-0x37da10ffdc3b5f8d430,-0x240643cd08e0893210,0xd642a1f22c1ffc390,0x17bbc9105d88c3170,0x94612782f164b90,-1,-1,1,1,-1,-1,1],
[-0x58eed0af966635043a35a00,0x850a32faefbe5838050,0x90fc28817a28d318,-0x3f4859690c9e3b7d170,-0x2511705f4381e2e7b0,0xf73a59c5c8bac9330,0x17c76bb5ad0c1fdf0,0x91ca3a294f815b0,-1,-1,1,1,-1,-1,1],
[-0x62b02b70c05e9c9977d9400,0xeba7340de2d30e94e88,0x394f03c34d5603f78,-0x46af659871c6c556f70,-0x255d322cafd73d0ff0,0x116bae63b578a63230,0x17b997469a50053b0,0x8fefcc5d56516d0,-1,-1,1,1,-1,-1,1],
[-0x6f4b77596bf394885164500,0x1584acf2a149a0cabbd0,0x380a1faee1d442b2a,-0x4da3f4f1c2aecb908e0,-0x250477a130c146d260,0x13315c012b1f7541e0,0x179888005f85442a0,0x8eccb70a2b5bd20,-1,-1,1,1,-1,-1,1],
[-0x7f8d74dbdc3a0f55f08c300,0x1c8b522c396d19e454a2,0x5d04f58fcbaee5b4,-0x53c60fb2a2ae814aec0,-0x2427cc54350cc66f50,0x14b2942122ad8b6c00,0x17692b6f226475350,0x8e5d1f0b6ffcd80,-1,-1,1,1,-1,-1,1],
[-0x944c38272462c213a277b10,0x23a87f4c7f51ff491345,-0x5b567c19615ce477f,-0x58c45b03cc2d6341fb3,-0x22eacada0c1ae6c2bf,0x15e42ccaea58e2474f,0x172f68bb4aa190a67,0x8e9e1a6e507d7cd,-1,-1,1,1,-1,-1,1],
[-0xae52f63c5ac5c1ea9a84480,0x2ab548d12f9d7114bb50,-0xe7f20e9f59f94de78,-0x5c5ebb77db012e3a748,-0x2171ea0b6ed2da48a8,0x16c04837ca4eee81e8,0x16ee668eee61bcbe8,0x8f8d4d2b0bc5b38,-1,-1,1,1,-1,-1,1],
[-0xce479374463a820c2f87840,0x318a90a49b5e770f09d4,-0x19b2919b8030a24608,-0x5e684bf88709b64dbbc,-0x1fe0a25a490c50b20c,0x1744e890fa8feb03ec,0x16a8cde8be9b1a7ac,0x9128825bca88fc4,-1,-1,1,1,-1,-1,1],
[-0xf48b8781433c2f801d11180,0x3801c7028311b9248d1c,-0x26ed4bcaca542ba880,-0x5ec8af231f986e730b8,-0x1e57e7cacfa23c1a18,0x1772b9ded3257fbcf8,0x16610931dd4659878,0x936d46f59ccca08,-1,-1,1,1,-1,-1,1],
[-0x1211ab64c28599305f948ea0,0x3df58ae4e27b6799f6f2,-0x35b961946fb6200936,-0x5d7cc11518326fa558e,-0x1cf4f527ef5d62eac6,0x174c10738c23c7cee6,0x16197eec0749dbf16,0x96588b0874a6e52,-1,-1,1,1,-1,-1,1],
[-0x1536b6fab4511e3c5d272480,0x43421de973a8f4debc58,-0x458eba199074840240,-0x5a96afa9773bcf05578,-0x1bd0650a20e63b8058,0x16d41a1be2e3bac858,0x15d4c74d7c06322d8,0x99e64e8af516848,-1,-1,1,1,-1,-1,1],
[-0x18a52ad71b810874402ef6c0,0x47c59fa0af6c42e3d5a4,-0x55d43cb7411b9a9bce,-0x563d7f27f71b125705c,-0x1afd9547aded8e9b0c,0x160e405ff9e5fca18c,0x1595dc200c6bb80ec,0x9e115eb6ebd1c24,-1,-1,1,1,-1,-1,1],
[-0x1c3eede73c066bffa587e040,0x4b60043711a1e5db71ee,-0x65e0ad62c69aceae8c,-0x50ac0166aa63923a298,-0x1a8a516573bb5dae68,0x14fdba1ec8cd182df8,0x15604238bb811b3e8,0xa2d328fb4cec6a8,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s06 : List (List ℤ) := [[-0x57bad654da3b62c35d64000,-0x76af9240b38989c9870,-0x164e0df97c2c99a1f0,-0x2ea6ae86a8b466c9e10,-0x1f559c9cd39f002c10,0xb45b132a7b62b0dd0,0x17096f538fb0dc310,0x9b71bd8483ad2f0,-1,-1,1,1,-1,-1,1],
[-0x5cb278986ae39219f12f000,-0x1616ed1518549cbb830,-0xafe595f945511e7e0,-0x35f4e6424814bbdc9d0,-0x21df3bea992af2b7c0,0xd136ea857babe6330,0x175f2f9366e807020,0x974bbca3698f7f0,-1,-1,1,1,-1,-1,1],
[-0x6297efe2928fe2a083db000,0x55c380be723809dbac0,-0x2fcf366558c305ed0,-0x3dbdd7731352d6ecf10,-0x238f0cb1952cd476b0,0xf139482e684b1d650,0x178b4e185694c4030,0x93f18f843605bf0,-1,-1,1,1,-1,-1,1],
[-0x69ecffe29fbadf3e247d600,0xcafa2dae22bc0521018,0x19620167784e27450,-0x45936762244c5175ed0,-0x2470adb9f3abf7d5c0,0x11183eeef1b4316010,0x1797001e85e737da0,0x915aa22a9422610,-1,-1,1,1,-1,-1,1],
[-0x73541b9aab5062f231e3c00,0x147685198276063fef34,0x2b02bde7c88106360,-0x4d0bd6e3a56183db750,-0x2499f11ec8a9e96710,0x12ffca0083400ec410,0x1789aa7ee3f2cf690,0x8f80345e9af2730,-1,-1,1,1,-1,-1,1],
[-0x7f8d74dbdc3a0f55f08c300,0x1c8b522c396d19e454a2,0x5d04f58fcbaee5b4,-0x53c60fb2a2ae814aec0,-0x2427cc54350cc66f50,0x14b2942122ad8b6c00,0x17692b6f226475350,0x8e5d1f0b6ffcd80,-1,-1,1,1,-1,-1,1],
[-0x8f6f2a377b5073750b7b900,0x24c60c4fca46b1111bd1,-0x5408d92fa48c663b8,-0x596d3e3ec647e8d13a0,-0x233ba681b2ef68c6e0,0x1620fc69e1fc2da6a0,0x173a2329d333972e0,0x8ded870cb49dde0,-1,-1,1,1,-1,-1,1],
[-0xa3d764ccc15db2cd5aa9270,0x2cfd229da7cae20ce7d0,-0xdef195c3fea8565e5,-0x5dbbbdecd00a5b05953,-0x21f901c79586e51e1f,0x17419b33bbb4a4fcef,0x17003ad41335c56e7,0x8e2e826f951e82d,-1,-1,1,1,-1,-1,1],
[-0xbd97d7b7c44c0d42b441780,0x35065213b2f1f1f13e0c,-0x195f50d4de19d300b8,-0x607d5dca998b63a8768,-0x20837c06c8ccd8b448,0x180fb3289789c15008,0x16be68f62b7cb2888,0x8f1db52c5066b98,-1,-1,1,1,-1,-1,1],
[-0xdd5b0d1ebab038c26a1adc0,0x3cb77d9020aa212ba5fc,-0x272d3f78f196d98a8c,-0x619103b776baa69621c,-0x1efd23c1dd1e03903c,0x1889d91f4afa80722c,0x167732dc93665df7c,0x90b8ea5d0f2a024,-1,-1,1,1,-1,-1,1],
[-0x1038515c28ec9ba206c7b280,0x43e770b24d171806a0aa,-0x36e1bd00e5eaebe3d8,-0x60e9b401c3c21f6c298,-0x1d851dae6afcac4a98,0x18b0d10ceb6435ed78,0x162cea36bd47314d8,0x92fdaef6e16da68,-1,-1,1,1,-1,-1,1],
[-0x130123b4ac4129573b264c60,0x4a6e8191429c951f4b08,-0x47f3fa48ebd4288c52,-0x5e8f037a70b4434156e,-0x1c36978ddb264a7876,0x18869e55c6f3d0aac6,0x15e1e6491795d8ae6,0x95e8f309b947eb2,-1,-1,1,1,-1,-1,1],
[-0x16276e8250619f0be4a0f580,0x50270538bb05ffac7e00,-0x59cb02baf061702af8,-0x5a9cf9ff5b96d3cf5d8,-0x1b2804e49f2bf4c638,0x180dc5c859e5422b38,0x1598b807ac809f378,0x9976b68c39b78a8,-1,-1,1,1,-1,-1,1],
[-0x19983dd4fd935d5659002040,0x54ed8add611c7f7c3f2e,-0x6bbf0d04ee0ca2fa68,-0x55436b7d4959336dc3c,-0x1a6aa226e6bd0fd1bc,0x1748bf8c95800b06ec,0x1554586ec9d417e1c,0x9da1c6b83072c84,-1,-1,1,1,-1,-1,1],
[-0x1d35105864c4541ed1923140,0x58a0d1b918fd3c8c5533,-0x7d1a75e57121188af0,-0x4ec4cd6a4e45093d678,-0x1a0a3af1ddd3bad358,0x16399751ce3ff06358,0x1518506f1b1adb798,0xa26390fc918d708,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s07 : List (List ℤ) := [[-0x6e244cf9e1aa4fd3bcfc800,-0x71ca4bfcc850ed7ecf1,-0x13c84fe4c571172c49,-0x328597814b5e332f063,-0x1ecc20077fdf8a7eff,0xc95a4bf7089870ddf,0x16d3f35e26d310807,0x9bb2b8e7642dd3d,-1,-1,1,1,-1,-1,1],
[-0x72e77b4c9a9ed77b3039500,0x69d8ada9831651a6cf,-0x93da6622820180e19,-0x3acfac549e203d392a3,-0x212441a8c41217116f,0xe7096d4198d95057f,0x1727065dd915b6497,0x978cb8064a1023d,-1,-1,1,1,-1,-1,1],
[-0x787d993dc38705b284a1900,0x898311c66b6a7a8429f,-0x296ae432e831a2069,-0x4328c788f16bc8acba3,-0x22a60fdfedfe0061ff,0x106fd261e2dbb7aaff,0x1751dac7377f49b27,0x94328ae7168663d,-1,-1,1,1,-1,-1,1],
[-0x7f732ecbc0dda3aa8fa5c20,0x114bf5bfc23409023287,0x28ad10ef9b0ec40f,-0x4b2c996e10ab7512323,-0x2361365e89d693adbf,0x126a66ddf0a3c88c3f,0x175d22407075f6797,0x919b9d8d74a305d,-1,-1,1,1,-1,-1,1],
[-0x8874e3de497cc0cf08a1e40,0x1a5f10f926aa76dacac3,-0xee88561ed1e140e1,-0x527cb2b65bdd1ee8f43,-0x236e0e31745c6c29ff,0x1442af58a21fd23d5f,0x174fd182691e621c7,0x8fc12fc17b7317d,-1,-1,1,1,-1,-1,1],
[-0x944c38272462c213a277b10,0x23a87f4c7f51ff491345,-0x5b567c19615ce477f,-0x58c45b03cc2d6341fb3,-0x22eacada0c1ae6c2bf,0x15e42ccaea58e2474f,0x172f68bb4aa190a67,0x8e9e1a6e507d7cd,-1,-1,1,1,-1,-1,1],
[-0xa3d764ccc15db2cd5aa9270,0x2cfd229da7cae20ce7d0,-0xdef195c3fea8565e5,-0x5dbbbdecd00a5b05953,-0x21f901c79586e51e1f,0x17419b33bbb4a4fcef,0x17003ad41335c56e7,0x8e2e826f951e82d,-1,-1,1,1,-1,-1,1],
[-0xb7fb38c8172ddf93cc55b65,0x3630a3a7a535f9975f9b,-0x1949653dbf24117c48,-0x612a7479cf3c5d438c6,-0x20bb88c7de2e5cf42e,0x18533fcfdbbacee93e,0x16c5b2ee94d2285ee,0x8e6f7dd2759f27a,-1,-1,1,1,-1,-1,1],
[-0xd18e613bad1e54a2c0077e8,0x3f16559e6ed7cef34f6b,-0x275dc6c25e290f7931,-0x62e9711c279397ed27b,-0x1f54a8062b2830ca77,0x19156eb67481578917,0x168297714b74f85bf,0x8f5eb08f30e75e5,-1,-1,1,1,-1,-1,1],
[-0xf13e8942882769230d567d4,0x47820fec0c97fa72b913,-0x37b2dcf93984f58711,-0x62e4541f72b94e586af,-0x1de49c2f7ef3cf22ab,0x19874624b92e8902fb,0x163949f674e4135f3,0x90f9e5bfefaaa71,-1,-1,1,1,-1,-1,1],
[-0x11770e59d7599bd903b2c538,0x4f48f1f9d1ae7305fb49,-0x49be12f29fe2409499,-0x611a2e95e5b38cebfeb,-0x1c88655342f8152bc7,0x19a99dc2f2ffe88f67,0x15ec0373d3cf9cdef,0x933eaa59c1ee4b5,-1,-1,1,1,-1,-1,1],
[-0x14420cbf8374f3e2bf28a652,0x564204f679d06e2194bf,-0x5ce55ab880ba7ba93f,-0x5d9db9c09aaa2153281,-0x1b58df1760d0f20515,0x197e282d4c44fb4435,0x159d0bf0883e8b17d,0x9629ee6c99c88ff,-1,-1,1,1,-1,-1,1],
[-0x176bf88206901fcf71a21c78,0x5c46af89ef2e72174d6f,-0x7080d5bac30a147759,-0x589508f4957ba69938b,-0x1a6a1ed6d79b47a267,0x1906c50aaebceaf587,0x154eed1e672ce3cef,0x99b7b1ef1a382f5,-1,-1,1,1,-1,-1,1],
[-0x1ae188707183948608cde7b4,0x6132ef677f953cc79909,-0x83dc45795d55f09d37,-0x5238bbfd53b1748bdef,-0x19cb1441d96e8660eb,0x184501fc0ac60edebb,0x15049f2c3b4371233,0x9de2c21b10f36d1,-1,-1,1,1,-1,-1,1],
[-0x1e83c26846eea68c76b64f98,0x64e54caf470320900572,-0x96381f360850b706a5,-0x4ad2b7fdb86141c3beb,-0x198569167d33805bf7,0x1739c8ae5cce5bc5e7,0x14c1af265890b703f,0xa2a48c5f720e155,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s08 : List (List ℤ) := [[-0x8a28503473f302d8049f000,-0x68d6d54057e221c2a48,-0x12a508805c63c94708,-0x35fac9bfb9145937058,-0x1df5e02be4b78dc738,0xd86d0856488290338,0x169a8a3e69afee778,0x9ca1eba41f760a8,-1,-1,1,1,-1,-1,1],
[-0x8e8b972149e9c2d40581800,0x27165a379cd6d1df3b8,-0x94a33c9134ee312c8,-0x3f0e99dd2a480bdd458,-0x2019a18654436f1af8,0xf6f8e7096f339b9b8,0x16ea45ee53bfbd6b8,0x987beac305585a8,-1,-1,1,1,-1,-1,1],
[-0x93b5abd541b404212573800,0xc052daeae55e6a9a078,-0x4557cdd4e425f1788,-0x47c3a97f7013b971b58,-0x216e8b4ebb8665a1b8,0x116f4a8f52973ecb38,0x1713262c7da7d56f8,0x9521bda3d1ce9a8,-1,-1,1,1,-1,-1,1],
[-0x9a3cb4904f354ba8145c900,0x1608360aa7a787796478,-0x3ae2bf5f6ca0f7d28,-0x4fc1bfab1d908605378,-0x220767a48514e5ebd8,0x1361d1b74b16959a18,0x171d59091d0469598,0x928ad04a2feb3c8,-1,-1,1,1,-1,-1,1],
[-0xa2d618000e79c22db45d200,0x205174b8810d19fe5488,-0x7274d4075a24b46c8,-0x56b7af308dcf415ed18,-0x21fe47645eaccebbf8,0x152d51315d9dd681f8,0x170f631d0d0b57438,0x90b0627e36bb4e8,-1,-1,1,1,-1,-1,1],
[-0xae52f63c5ac5c1ea9a84480,0x2ab548d12f9d7114bb50,-0xe7f20e9f59f94de78,-0x5c5ebb77db012e3a748,-0x2171ea0b6ed2da48a8,0x16c04837ca4eee81e8,0x16ee668eee61bcbe8,0x8f8d4d2b0bc5b38,-1,-1,1,1,-1,-1,1],
[-0xbd97d7b7c44c0d42b441780,0x35065213b2f1f1f13e0c,-0x195f50d4de19d300b8,-0x607d5dca998b63a8768,-0x20837c06c8ccd8b448,0x180fb3289789c15008,0x16be68f62b7cb2888,0x8f1db52c5066b98,-1,-1,1,1,-1,-1,1],
[-0xd18e613bad1e54a2c0077e8,0x3f16559e6ed7cef34f6b,-0x275dc6c25e290f7931,-0x62e9711c279397ed27b,-0x1f54a8062b2830ca77,0x19156eb67481578917,0x168297714b74f85bf,0x8f5eb08f30e75e5,-1,-1,1,1,-1,-1,1],
[-0xeb107c6451594285b221540,0x48b723c4744d9541c380,-0x37fdfdb9e201af2210,-0x6389ca516195243feb0,-0x1e05f7e914fc241270,0x19ced162708c9cae70,0x163d8844fd35596f0,0x904de34bec2f950,-1,-1,1,1,-1,-1,1],
[-0x10acd5e49d0a2d492fad19a0,0x51bb72ef801eaf1657b4,-0x4ab2a9784bbe16976c,-0x625743088c8d10c93a4,-0x1cb581dd3e175345b4,0x1a3b7988dca1b0a4f4,0x15f1795944eb92394,0x91e9187caaf2ddc,-1,-1,1,1,-1,-1,1],
[-0x13129feeb10fc0594fa9a7c0,0x59f7a37f756e7c9d01a8,-0x5edf8eb0c8e3af1020,-0x5f5d3ce2464bf83efe0,-0x1b7dde457e48003a60,0x1a5c4e4bac6ad06760,0x15a08aea35a380160,0x942ddd167d36820,-1,-1,1,1,-1,-1,1],
[-0x15e1f9f425ce5f6c298a2c10,0x614260981a84a54bd7f6,-0x73db66e91df13ecd82,-0x5ab9a34c4c7c927ea16,-0x1a7563002fee8a508e,0x1a32b1a4ac63d99e8e,0x154cf5c1a0f46359e,0x971921295510c6a,-1,-1,1,1,-1,-1,1],
[-0x1911b8e8bf27d095db19a8c0,0x677511cdde2c439867c0,-0x88f1aabb4144889360,-0x549c71ceeaedb5844a0,-0x19ada0a41a09a27220,0x19bfe1e9e26f6cd220,0x14f93c4f26a7fc720,0x9aa6e4abd580660,-1,-1,1,1,-1,-1,1],
[-0x1c8e344c5dafceb603154520,0x6c6c11a26bf78cef49fc,-0x9d641d461ea52599ac,-0x4d46c4dde1ae9c1e9c4,-0x19331e4aedebb3b454,0x1904890e6e52b1e414,0x14a855f40e434ca34,0x9ed1f4d7cc3ba3c,-1,-1,1,1,-1,-1,1],
[-0x2037f1f8ec8cd9edfb724180,0x70069cc1d5b997d2cb6c,-0xb06bf3975cc28d6940,-0x45097b2d938c41be740,-0x190d508064c8fdaa80,0x180077ea3f86c289c0,0x145dd3d85458c3000,0xa393bf1c2d564c0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s09 : List (List ℤ) := [[-0xac4b430e3bdec8dd2432800,-0x5c6862ba2d02a69eb04,-0x12fbd3bc9ea57b7464,-0x38be469f3041530434c,-0x1cf46f12bf09c696bc,0xe13ce1cea988a7b3c,0x16608f6e29363e9dc,0x9e3d20d4de39534,-1,-1,1,1,-1,-1,1],
[-0xb029585498e59c1f7f49c00,0x4a407381ff9513d2cfc,-0xb2b934015dbe49624,-0x4268fca04fe9487714c,-0x1ee2cbd1037965d53c,0x100bb028138639e4bc,0x16ac260c6e3cc36dc,0x9a171ff3c41ba34,-1,-1,1,1,-1,-1,1],
[-0xb4d1d8d8cb54b495dedac00,0xf8afec617e26a81a1bc,-0x82de36f8d61577ae4,-0x4b48bfd727855835ecc,-0x200cf7b326deff6e7c,0x120e0f80162e71dd7c,0x16d2445d86ccecbdc,0x96bcf2d49091e34,-1,-1,1,1,-1,-1,1],
[-0xbae29acc46efd605c5ce080,0x1ac638ecb667a2ca5afc,-0x9cdd2de995f3f2b54,-0x53131c6bddf3683b5ec,-0x2088049fc06301829c,0x13fb40733e88e9dbdc,0x16da94dbafb8f47bc,0x9426057aeeae854,-1,-1,1,1,-1,-1,1],
[-0xc317a844b5b70c834a85100,0x262a8c09f5dfcd9ed05c,-0xfc33ed39e3e0bb374,-0x5985853d12c087ce18c,-0x206f030ae1b30f64bc,0x15bd15bf10641cf9fc,0x16cb2bffba47f15dc,0x924b97aef57e974,-1,-1,1,1,-1,-1,1],
[-0xce479374463a820c2f87840,0x318a90a49b5e770f09d4,-0x19b2919b8030a24608,-0x5e684bf88709b64dbbc,-0x1fe0a25a490c50b20c,0x1744e890fa8feb03ec,0x16a8cde8be9b1a7ac,0x9128825bca88fc4,-1,-1,1,1,-1,-1,1],
[-0xdd5b0d1ebab038c26a1adc0,0x3cb77d9020aa212ba5fc,-0x272d3f78f196d98a8c,-0x619103b776baa69621c,-0x1efd23c1dd1e03903c,0x1889d91f4afa80722c,0x167732dc93665df7c,0x90b8ea5d0f2a024,-1,-1,1,1,-1,-1,1],
[-0xf13e8942882769230d567d4,0x47820fec0c97fa72b913,-0x37b2dcf93984f58711,-0x62e4541f72b94e586af,-0x1de49c2f7ef3cf22ab,0x19874624b92e8902fb,0x163949f674e4135f3,0x90f9e5bfefaaa71,-1,-1,1,1,-1,-1,1],
[-0x10acd5e49d0a2d492fad19a0,0x51bb72ef801eaf1657b4,-0x4ab2a9784bbe16976c,-0x625743088c8d10c93a4,-0x1cb581dd3e175345b4,0x1a3b7988dca1b0a4f4,0x15f1795944eb92394,0x91e9187caaf2ddc,-1,-1,1,1,-1,-1,1],
[-0x12ab6c54fd4f8ec899620850,0x5b361b71be71f701a028,-0x5f8d689e0b6f8ee320,-0x5feffaa9a4105403898,-0x1b8b8220fb18729f78,0x1aa6887fe442766578,0x15a1db3ace12757b8,0x93844dad69b6268,-1,-1,1,1,-1,-1,1],
[-0x1515e4aef3d42eb70101bee0,0x63c68b20767882811544,-0x7597659e91fb11c36c,-0x5bc6124ba7bb507f7d4,-0x1a7e9c1084abd41584,0x1ac9656be4b4551564,0x154c771d73c054664,0x95c912473bf9cac,-1,-1,1,1,-1,-1,1],
[-0x17eba4b60a0a3270786039c8,0x6b43ef5493ede7731dc2,-0x8c1a7b07531db08ae6,-0x56025f849816e9fca0a,-0x19a27c913b8f18b6b2,0x1aa521ca12a9455692,0x14f3768db91cb9662,0x98b4565a13d40f6,-1,-1,1,1,-1,-1,1],
[-0x1b233a75108cd26aef2fbee0,0x71888f765e8230e57b04,-0xa257f9e2f7c198200c,-0x4ede55fb1ee6613ef14,-0x1906186a49624328a4,0x1a3a5e763ec79cc4a4,0x149954b908bf1f904,0x9c4219dc9443aec,-1,-1,1,1,-1,-1,1],
[-0x1ea89c4574f8a999a0e37650,0x7671fee1ad48b3048a30,-0xb78a4afdc8c882dc34,-0x46a2fbb38a96adfe238,-0x18b380f076a5cda838,0x1988e88ee88b4deb98,0x144108332708bf4f8,0xa06d2a088afeec8,-1,-1,1,1,-1,-1,1],
[-0x225bd230d9b254df83dfb220,0x79e1063af4c7c5412294,-0xcae62514831cd22044,-0x3da777e6fe825066874,-0x18afefe2ac0cebac54,0x188f81443d918cbea4,0x13ee263fb90ff2d94,0xa52ef44cec1994c,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s010 : List (List ℤ) := [[-0xd4d21ba0dc19e7f35dd8c00,-0x4d19d70d616c8ce00d8,-0x14cfee91510d829118,-0x3a9946b4640e2351588,-0x1bea0bb92c72bb58a8,0xe3c928f9a5dd48b28,0x1628e8f6f5940f268,0xa081e56eb07cf78,-1,-1,1,1,-1,-1,1],
[-0xd80c307c6b76e0b42c20400,0x6f01e7c8b6f57241aa8,-0xed3587988e1fe96f8,-0x44a8dd911139cfc4608,-0x1da30dd97de0001a08,0x10451e10937ecbd2e8,0x166f7408091690688,0x9c5be48d965f478,-1,-1,1,1,-1,-1,1],
[-0xdc242fe19e75ade82bd6400,0x13112de7404167109d88,-0xdfdaab06b25b089d8,-0x4d86143f0da644f8c88,-0x1ea4f1fad75896eee8,0x124c6c1d14fb1a7928,0x1691e9f083d4119a8,0x9901b76e62d5878,-1,-1,1,1,-1,-1,1],
[-0xe1bd1943e5f023e5a594700,0x1f67c6353d901403d158,-0x11fef8a4390ae30b78,-0x54f5583abfe54ee8ba8,-0x1f06520dd58005dca8,0x143722940c02a847c8,0x16977194a9d4d3c28,0x966aca14c0f2298,-1,-1,1,1,-1,-1,1],
[-0xe9970a1c825db4d7722b200,0x2bc76dd7ed970d23d270,-0x1a756bdf2112e5fcb8,-0x5ac390bac9460bd0648,-0x1ee29be3c6512842e8,0x15f28ce3cbb5280e68,0x1685af4d427126328,0x94905c48c7c23b8,-1,-1,1,1,-1,-1,1],
[-0xf48b8781433c2f801d11180,0x3801c7028311b9248d1c,-0x26ed4bcaca542ba880,-0x5ec8af231f986e730b8,-0x1e57e7cacfa23c1a18,0x1772b9ded3257fbcf8,0x16610931dd4659878,0x936d46f59ccca08,-1,-1,1,1,-1,-1,1],
[-0x1038515c28ec9ba206c7b280,0x43e770b24d171806a0aa,-0x36e1bd00e5eaebe3d8,-0x60e9b401c3c21f6c298,-0x1d851dae6afcac4a98,0x18b0d10ceb6435ed78,0x162cea36bd47314d8,0x92fdaef6e16da68,-1,-1,1,1,-1,-1,1],
[-0x11770e59d7599bd903b2c538,0x4f48f1f9d1ae7305fb49,-0x49be12f29fe2409499,-0x611a2e95e5b38cebfeb,-0x1c88655342f8152bc7,0x19a99dc2f2ffe88f67,0x15ec0373d3cf9cdef,0x933eaa59c1ee4b5,-1,-1,1,1,-1,-1,1],
[-0x13129feeb10fc0594fa9a7c0,0x59f7a37f756e7c9d01a8,-0x5edf8eb0c8e3af1020,-0x5f5d3ce2464bf83efe0,-0x1b7dde457e48003a60,0x1a5c4e4bac6ad06760,0x15a08aea35a380160,0x942ddd167d36820,-1,-1,1,1,-1,-1,1],
[-0x1515e4aef3d42eb70101bee0,0x63c68b20767882811544,-0x7597659e91fb11c36c,-0x5bc6124ba7bb507f7d4,-0x1a7e9c1084abd41584,0x1ac9656be4b4551564,0x154c771d73c054664,0x95c912473bf9cac,-1,-1,1,1,-1,-1,1],
[-0x1786f095082df9c6d9796f40,0x6c8b1da90121537d4c54,-0x8d2cead8b3bcd59610,-0x56780ac41cf0a9d1110,-0x199fe35749f075d1d0,0x1af1dc8c4805b55450,0x14f1b6d641e96af50,0x980dd6e10e3d6f0,-1,-1,1,1,-1,-1,1],
[-0x1a64f46160b4ab8f7bd43b30,0x741dda9224997b102e42,-0xa4dfb61ada1c7e7962,-0x4fa6508408a42084fc6,-0x18f2a4642b3318b1de,0x1ad674d33950c724fe,0x14926463d4d69846e,0x9af91af3e617b3a,-1,-1,1,1,-1,-1,1],
[-0x1da6379a8d251cb39a27e440,0x7a5ab5b66de674b147a0,-0xbbe9a2ed2e41669550,-0x47931a519c8af7871d0,-0x18832fc76a94b95390,0x1a773579029fd39790,0x1430f3b161ed12190,0x9e86de766687530,-1,-1,1,1,-1,-1,1],
[-0x2136561546632a614dd79060,0x7f2142edef7e78a36888,-0xd18082e3d7a7ab8444,-0x3e8e8857a944c172bb4,-0x1859219b558dc16184,0x19d315a0b37591e564,0x13d05a852a6a47fc4,0xa2b1eea25d4290c,-1,-1,1,1,-1,-1,1],
[-0x24f4e55e1ef9ac21ab17cb00,0x825497827bd884386056,-0xe4d75dba4ddb3d0f80,-0x34f5258c8f9063aea70,-0x18778005221150d810,0x18e7d00002ac458e30,0x1374323e7be87f490,0xa773b8e6be5d390,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s011 : List (List ℤ) := [[-0x103a28dc722d62fbd0084200,-0x3b86a76f4824d46ee4a,-0x1810225182d64b9cba,-0x3b6876034208da7427e,-0x1af784c7e51cf86716,0xe05090bd802636bd6,0x15f6498d13de4fa66,0xa36d298188573c2,-1,-1,1,1,-1,-1,1],
[-0x10620551238db280ec93a400,0x9442232273a995d7636,-0x141d5f6b0356d5d85a,-0x45ace40b18052e94dfe,-0x1c7ba7bc1cd3cf9d76,0x101f71adb2ef538616,0x1636d3581af25e086,0x9f4728a06e398c2,-1,-1,1,1,-1,-1,1],
[-0x1099eb07c77e0c0597184c00,0x167f8d4971d1f768c2d6,-0x158c76e683ba9c7afa,-0x4e5f06de81052fab2fe,-0x1d5781dd26324d7696,0x122da864e90166cf16,0x1654ab1f1cf2c7ca6,0x9becfb813aafcc2,-1,-1,1,1,-1,-1,1],
[-0x10ec2dfc71ae60980d7ea740,0x23cf30b7197c2adff986,-0x1bf47689d1507eb98a,-0x5552c241d8fac2490de,-0x1da28b66c1a920ab66,0x14186eb911838ba3b6,0x16567430651dd50a6,0x99560e2798cc6e2,-1,-1,1,1,-1,-1,1],
[-0x1164e43be700fcad92679880,0x310609ca63b85282b8be,-0x26dbf5ad0590cd7a4a,-0x5a64c70fe4020c85c9e,-0x1d78026051ff68fc96,0x15d05c057796018016,0x164162c4b0dd0db66,0x977ba05b9f9c802,-1,-1,1,1,-1,-1,1],
[-0x1211ab64c28599305f948ea0,0x3df58ae4e27b6799f6f2,-0x35b961946fb6200936,-0x5d7cc11518326fa558e,-0x1cf4f527ef5d62eac6,0x174c10738c23c7cee6,0x16197eec0749dbf16,0x96588b0874a6e52,-1,-1,1,1,-1,-1,1],
[-0x130123b4ac4129573b264c60,0x4a6e8191429c951f4b08,-0x47f3fa48ebd4288c52,-0x5e8f037a70b4434156e,-0x1c36978ddb264a7876,0x18869e55c6f3d0aac6,0x15e1e6491795d8ae6,0x95e8f309b947eb2,-1,-1,1,1,-1,-1,1],
[-0x14420cbf8374f3e2bf28a652,0x564204f679d06e2194bf,-0x5ce55ab880ba7ba93f,-0x5d9db9c09aaa2153281,-0x1b58df1760d0f20515,0x197e282d4c44fb4435,0x159d0bf0883e8b17d,0x9629ee6c99c88ff,-1,-1,1,1,-1,-1,1],
[-0x15e1f9f425ce5f6c298a2c10,0x614260981a84a54bd7f6,-0x73db66e91df13ecd82,-0x5ab9a34c4c7c927ea16,-0x1a7563002fee8a508e,0x1a32b1a4ac63d99e8e,0x154cf5c1a0f46359e,0x971921295510c6a,-1,-1,1,1,-1,-1,1],
[-0x17eba4b60a0a3270786039c8,0x6b43ef5493ede7731dc2,-0x8c1a7b07531db08ae6,-0x56025f849816e9fca0a,-0x19a27c913b8f18b6b2,0x1aa521ca12a9455692,0x14f3768db91cb9662,0x98b4565a13d40f6,-1,-1,1,1,-1,-1,1],
[-0x1a64f46160b4ab8f7bd43b30,0x741dda9224997b102e42,-0xa4dfb61ada1c7e7962,-0x4fa6508408a42084fc6,-0x18f2a4642b3318b1de,0x1ad674d33950c724fe,0x14926463d4d69846e,0x9af91af3e617b3a,-1,-1,1,1,-1,-1,1],
[-0x1d4ce5449e4fc92241885af4,0x7baab18b45d44689f620,-0xbd633b2acd1fdc0fec,-0x47e21a5d5c5a7d9733c,-0x1874092a6979c5b43c,0x1ac71bb57795d4cfac,0x142bca55da6a1e98c,0x9de45f06bdf1f84,-1,-1,1,1,-1,-1,1],
[-0x209980c457633b74a968b4b0,0x81c8ccab5638df356aae,-0xd4da439b621f4de5a2,-0x3effc4f4aae4de81466,-0x18305c8edcbb8a66fe,0x1a7687dc3f86e93bbe,0x13c2150cca0a3cc0e,0xa17222893e6197a,-1,-1,1,1,-1,-1,1],
[-0x2436173649168609759b4008,0x865a70ec49b642efbf8e,-0xea78dd8f04e71cccb2,-0x3555866dc8f86a841ca,-0x182cd2c955c0125ef2,0x19e2e14860fd7a5352,0x1358398161d099762,0xa59d32b5351cd56,-1,-1,1,1,-1,-1,1],
[-0x2801df724f60a49f081e8430,0x8945a7262560de37c0d4,-0xfd733114a91564386a,-0x2b443c30b9a58374e86,-0x186a517ac0bf7b55ce,0x1908e5626729d0713e,0x12f1d52e97db6533e,0xaa5efcf996377da,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s012 : List (List ℤ) := [[-0x13823de52e3911e7f20e7b00,-0x28463f19401f4c26498,-0x1c96ced985856334d8,-0x3b1d6489fb737e0f948,-0x1a3a7ce0a1333429e8,0xd73e5e9e1d3f496e8,0x15cb6db1cd70eb4a8,0xa6faed0408c6db8,-1,-1,1,1,-1,-1,1],
[-0x139d3614016addb8a71fb300,0xb8ef926024144303368,-0x1ad02a557ad416c4d8,-0x45697765ee855af1f48,-0x1b8a3fcbd8ba47e968,0xfa0a32805e75087e8,0x1604f93bb7f9d2228,0xa2d4ec22eea92b8,-1,-1,1,1,-1,-1,1],
[-0x13cb3bafa5a3ad40d8e41300,0x19be9d8ce2b897f79b68,-0x1e8c6fb9e9ca6eb2d8,-0x4dcd25fe70671eb6c48,-0x1c41ba1a94e502b068,0x11b704272ab2d6d968,0x161d35e631206fca8,0x9f7abf03bb1f6b8,-1,-1,1,1,-1,-1,1],
[-0x141695a73b67809a33de5e00,0x27dfc36ade3746396228,-0x274c36f53a7221a938,-0x542be317bbb82f70948,-0x1c78ada7d864e59248,0x13a3b02f9a7f52bac8,0x161a43698b5913788,0x9ce3d1aa193c0d8,-1,-1,1,1,-1,-1,1],
[-0x148b40a7bcd40fad39931100,0x35c599e474b52394f108,-0x3481323f911c8fb478,-0x58720a282c1a8399388,-0x1c49afb1ae24a03da8,0x155a5dc5c11ce54ba8,0x1600e5de7a1e7db68,0x9b0963de200c1f8,-1,-1,1,1,-1,-1,1],
[-0x1536b6fab4511e3c5d272480,0x43421de973a8f4debc58,-0x458eba199074840240,-0x5a96afa9773bcf05578,-0x1bd0650a20e63b8058,0x16d41a1be2e3bac858,0x15d4c74d7c06322d8,0x99e64e8af516848,-1,-1,1,1,-1,-1,1],
[-0x16276e8250619f0be4a0f580,0x50270538bb05ffac7e00,-0x59cb02baf061702af8,-0x5a9cf9ff5b96d3cf5d8,-0x1b2804e49f2bf4c638,0x180dc5c859e5422b38,0x1598b807ac809f378,0x9976b68c39b78a8,-1,-1,1,1,-1,-1,1],
[-0x176bf88206901fcf71a21c78,0x5c46af89ef2e72174d6f,-0x7080d5bac30a147759,-0x589508f4957ba69938b,-0x1a6a1ed6d79b47a267,0x1906c50aaebceaf587,0x154eed1e672ce3cef,0x99b7b1ef1a382f5,-1,-1,1,1,-1,-1,1],
[-0x1911b8e8bf27d095db19a8c0,0x677511cdde2c439867c0,-0x88f1aabb4144889360,-0x549c71ceeaedb5844a0,-0x19ada0a41a09a27220,0x19bfe1e9e26f6cd220,0x14f93c4f26a7fc720,0x9aa6e4abd580660,-1,-1,1,1,-1,-1,1],
[-0x1b233a75108cd26aef2fbee0,0x71888f765e8230e57b04,-0xa257f9e2f7c198200c,-0x4ede55fb1ee6613ef14,-0x1906186a49624328a4,0x1a3a5e763ec79cc4a4,0x149954b908bf1f904,0x9c4219dc9443aec,-1,-1,1,1,-1,-1,1],
[-0x1da6379a8d251cb39a27e440,0x7a5ab5b66de674b147a0,-0xbbe9a2ed2e41669550,-0x47931a519c8af7871d0,-0x18832fc76a94b95390,0x1a773579029fd39790,0x1430f3b161ed12190,0x9e86de766687530,-1,-1,1,1,-1,-1,1],
[-0x209980c457633b74a968b4b0,0x81c8ccab5638df356aae,-0xd4da439b621f4de5a2,-0x3effc4f4aae4de81466,-0x18305c8edcbb8a66fe,0x1a7687dc3f86e93bbe,0x13c2150cca0a3cc0e,0xa17222893e6197a,-1,-1,1,1,-1,-1,1],
[-0x23f2f1bb34be4cdccdfe9940,0x87b4325f9f05ee6a2450,-0xec5d5851ad82eb5490,-0x357507c8f9aac043410,-0x1814c3a546aa7560d0,0x1a3735153e2fc8cbd0,0x134f1e320c174a950,0xa4ffe60bbed1370,-1,-1,1,1,-1,-1,1],
[-0x279da64d4a7fad8603ac3860,0x8c02739891e888d0ece4,-0x101a801a7f4844df1c4,-0x2b4dfd8957a985f2474,-0x18334a9a4613d2d284,0x19b69cdbbf1aa0e604,0x12db034c630a19724,0xa92af637b58c74c,-1,-1,1,1,-1,-1,1],
[-0x2b7891c795b9933162793000,0x8e9d165f181bfcb6ac08,-0x113f249b9b1913a29e0,-0x20ee9f76635bf1d3ab0,-0x188ad496ec748e60f0,0x18f088786ce6b40ef0,0x126965f26d84c4f70,0xadecc07c16a71d0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s013 : List (List ℤ) := [[-0x171235ccf25a633b5a571080,-0x13eaa2820a15d4df2e4,-0x2229ee60d2dce93444,-0x39bf312022ca22d53ec,-0x19cc0d18b61fd84ddc,0xc91b04ca5208317dc,0x15ab533282ef2a27c,0xab25fd2fff82194,-1,-1,1,1,-1,-1,1],
[-0x171f8c10a04a48b5545ce480,0xdc01f10592dc68bbd1c,-0x229d3262b9bda04084,-0x43e924e238e601cb3ec,-0x1ae7b0367e22f2627c,0xed0260456ebb872dc,0x15dce2b2bdac6bf1c,0xa6fffc4ee564694,-1,-1,1,1,-1,-1,1],
[-0x1743a6d29b205feeb80a7480,0x1cb7bce68d51dc8c965c,-0x289ad38c3cc897b444,-0x4be054126f72ac7fa2c,-0x1b7baf01923313c37c,0x10eee623b21b54c4fc,0x15ee86781ab8bffbc,0xa3a5cf2fb1daa94,-1,-1,1,1,-1,-1,1],
[-0x1788902026e36946c3752500,0x2b7df73e90aa222a24dc,-0x339002c26f95abaaec,-0x519767f2268fd18cfac,-0x1b9f9470108e78bddc,0x12de47cbbcd8d64f9c,0x15e5daa4f3be7c93c,0xa10ee1d60ff74b4,-1,-1,1,1,-1,-1,1],
[-0x17fa00913d9b23a21e30b180,0x39e6dc2ab1146d8ede54,-0x42dcabf89159d201cc,-0x5509dddf09b4762ab6c,-0x1b6ce733b52992131c,0x1494f3e62c5394ccdc,0x15c73331f2499adfc,0x9f34740a16c75d4,-1,-1,1,1,-1,-1,1],
[-0x18a52ad71b810874402ef6c0,0x47c59fa0af6c42e3d5a4,-0x55d43cb7411b9a9bce,-0x563d7f27f71b125705c,-0x1afd9547aded8e9b0c,0x160e405ff9e5fca18c,0x1595dc200c6bb80ec,0x9e115eb6ebd1c24,-1,-1,1,1,-1,-1,1],
[-0x19983dd4fd935d5659002040,0x54ed8add611c7f7c3f2e,-0x6bbf0d04ee0ca2fa68,-0x55436b7d4959336dc3c,-0x1a6aa226e6bd0fd1bc,0x1748bf8c95800b06ec,0x1554586ec9d417e1c,0x9da1c6b83072c84,-1,-1,1,1,-1,-1,1],
[-0x1ae188707183948608cde7b4,0x6132ef677f953cc79909,-0x83dc45795d55f09d37,-0x5238bbfd53b1748bdef,-0x19cb1441d96e8660eb,0x184501fc0ac60edebb,0x15049f2c3b4371233,0x9de2c21b10f36d1,-1,-1,1,1,-1,-1,1],
[-0x1c8e344c5dafceb603154520,0x6c6c11a26bf78cef49fc,-0x9d641d461ea52599ac,-0x4d46c4dde1ae9c1e9c4,-0x19331e4aedebb3b454,0x1904890e6e52b1e414,0x14a855f40e434ca34,0x9ed1f4d7cc3ba3c,-1,-1,1,1,-1,-1,1],
[-0x1ea89c4574f8a999a0e37650,0x7671fee1ad48b3048a30,-0xb78a4afdc8c882dc34,-0x46a2fbb38a96adfe238,-0x18b380f076a5cda838,0x1988e88ee88b4deb98,0x144108332708bf4f8,0xa06d2a088afeec8,-1,-1,1,1,-1,-1,1],
[-0x2136561546632a614dd79060,0x7f2142edef7e78a36888,-0xd18082e3d7a7ab8444,-0x3e8e8857a944c172bb4,-0x1859219b558dc16184,0x19d315a0b37591e564,0x13d05a852a6a47fc4,0xa2b1eea25d4290c,-1,-1,1,1,-1,-1,1],
[-0x2436173649168609759b4008,0x865a70ec49b642efbf8e,-0xea78dd8f04e71cccb2,-0x3555866dc8f86a841ca,-0x182cd2c955c0125ef2,0x19e2e14860fd7a5352,0x1358398161d099762,0xa59d32b5351cd56,-1,-1,1,1,-1,-1,1],
[-0x279da64d4a7fad8603ac3860,0x8c02739891e888d0ece4,-0x101a801a7f4844df1c4,-0x2b4dfd8957a985f2474,-0x18334a9a4613d2d284,0x19b69cdbbf1aa0e604,0x12db034c630a19724,0xa92af637b58c74c,-1,-1,1,1,-1,-1,1],
[-0x2b5808b496818cf0090cf050,0x900298c3846a4c511e28,-0x11646eb8e0eb86b865e,-0x20d695f46e6f37373d8,-0x186d4426e0bc3252b8,0x194ae6a2af43e6f338,0x125bab43e5e8dcf38,0xad560663ac47b28,-1,-1,1,1,-1,-1,1],
[-0x2f440f371803bd29fc5127a0,0x92484c05858e3905063a,-0x127942dac606fa1a9b8,-0x165510188088e7f1114,-0x18d7c8388c2c1ff2d4,0x189a9cf346a07e77e4,0x11ddd71a3192eabb4,0xb217d0a80d625ac,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s014 : List (List ℤ) := [[-0x1acbeb8f4bd030e1a07d90c0,0xfcecadc387169ec48,-0x287aedb9ba2463e7f8,-0x376a74aaae0f07b57e8,-0x19bfc237f7c96d2348,0xb6800a8afc2d5c388,0x15996a59eccc22388,0xafe7c774609cc18,-1,-1,1,1,-1,-1,1],
[-0x1acb4230ce4f8afde87568c0,0xfc787e9485a4a1ef908,-0x2b2105a2041287db48,-0x414c4ff1c0013887728,-0x1aa72b793260fe65d8,0xdb639a51933c1e4a8,0x15c204238d012c938,0xabc1c693467f118,-1,-1,1,1,-1,-1,1],
[-0x1ae592eb7d1e9a8ffa4d48c0,0x1f5513b2691e04216d58,-0x334051215539f43b98,-0x48be422289080b400e8,-0x1b17bfcf9a2bf08228,0xfdc3dd822e77c4708,0x15cc1556e336a49e8,0xa867997412f5518,-1,-1,1,1,-1,-1,1],
[-0x1b24800e927bda6d05ba0fc0,0x2e8f6583b4d69dba2fe0,-0x40360dd8d23bde6678,-0x4dc16c3f5cffc3f5ee8,-0x1b286604b7d0097618,0x11cdde5397cb0c7d88,0x15bcb680504ce7bf8,0xa5d0ac1a7111f38,-1,-1,1,1,-1,-1,1],
[-0x1b9359a6d6a4776ae3dbaec0,0x3d4c0842fc3bd07c30d4,-0x5153d9740b1a55e508,-0x505f85d62302d0fee28,-0x1af142cc31773832c8,0x138489a29f1c55d3c8,0x1597cb7873e127b88,0xa3f63e4e77e2058,-1,-1,1,1,-1,-1,1],
[-0x1c3eede73c066bffa587e040,0x4b60043711a1e5db71ee,-0x65e0ad62c69aceae8c,-0x50ac0166aa63923a298,-0x1a8a516573bb5dae68,0x14fdba1ec8cd182df8,0x15604238bb811b3e8,0xa2d328fb4cec6a8,-1,-1,1,1,-1,-1,1],
[-0x1d35105864c4541ed1923140,0x58a0d1b918fd3c8c5533,-0x7d1a75e57121188af0,-0x4ec4cd6a4e45093d678,-0x1a0a3af1ddd3bad358,0x16399751ce3ff06358,0x1518506f1b1adb798,0xa26390fc918d708,-1,-1,1,1,-1,-1,1],
[-0x1e83c26846eea68c76b64f98,0x64e54caf470320900572,-0x96381f360850b706a5,-0x4ad2b7fdb86141c3beb,-0x198569167d33805bf7,0x1739c8ae5cce5bc5e7,0x14c1af265890b703f,0xa2a48c5f720e155,-1,-1,1,1,-1,-1,1],
[-0x2037f1f8ec8cd9edfb724180,0x70069cc1d5b997d2cb6c,-0xb06bf3975cc28d6940,-0x45097b2d938c41be740,-0x190d508064c8fdaa80,0x180077ea3f86c289c0,0x145dd3d85458c3000,0xa393bf1c2d564c0,-1,-1,1,1,-1,-1,1],
[-0x225bd230d9b254df83dfb220,0x79e1063af4c7c5412294,-0xcae62514831cd22044,-0x3da777e6fe825066874,-0x18afefe2ac0cebac54,0x188f81443d918cbea4,0x13ee263fb90ff2d94,0xa52ef44cec1994c,-1,-1,1,1,-1,-1,1],
[-0x24f4e55e1ef9ac21ab17cb00,0x825497827bd884386056,-0xe4d75dba4ddb3d0f80,-0x34f5258c8f9063aea70,-0x18778005221150d810,0x18e7d00002ac458e30,0x1374323e7be87f490,0xa773b8e6be5d390,-1,-1,1,1,-1,-1,1],
[-0x2801df724f60a49f081e8430,0x8945a7262560de37c0d4,-0xfd733114a91564386a,-0x2b443c30b9a58374e86,-0x186a517ac0bf7b55ce,0x1908e5626729d0713e,0x12f1d52e97db6533e,0xaa5efcf996377da,-1,-1,1,1,-1,-1,1],
[-0x2b7891c795b9933162793000,0x8e9d165f181bfcb6ac08,-0x113f249b9b1913a29e0,-0x20ee9f76635bf1d3ab0,-0x188ad496ec748e60f0,0x18f088786ce6b40ef0,0x126965f26d84c4f70,0xadecc07c16a71d0,-1,-1,1,1,-1,-1,1],
[-0x2f440f371803bd29fc5127a0,0x92484c05858e3905063a,-0x127942dac606fa1a9b8,-0x165510188088e7f1114,-0x18d7c8388c2c1ff2d4,0x189a9cf346a07e77e4,0x11ddd71a3192eabb4,0xb217d0a80d625ac,-1,-1,1,1,-1,-1,1],
[-0x33432afabd672cef38e156c0,0x9438dbe323e0ec1a5eb9,-0x137a07460a4c10a0988,-0xbddaa197ee1b6ac750,-0x194c8c02066863c5d0,0x18011f63bf1f467010,0x1152d273d3afc8650,0xb6d99aec6e7d030,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0 : Planes := [poly_root0s0s00,poly_root0s0s01,poly_root0s0s02,poly_root0s0s03,poly_root0s0s04,poly_root0s0s05,poly_root0s0s06,poly_root0s0s07,poly_root0s0s08,poly_root0s0s09,poly_root0s0s010,poly_root0s0s011,poly_root0s0s012,poly_root0s0s013,poly_root0s0s014].map (fun p => p.map (fun row => recoverRow (poly_root0s0s0Scales.zipWith (· * ·) row)))

private theorem p_root0s0s0 : (bisectPair rootPolyDegree poly_root0s0 .z).1 = poly_root0s0s0 := by
  decide +kernel

private def t_root0s0s0s0 : SignTree := .polynomial

private theorem c_root0s0s0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0 .x).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x).1 t_root0s0s0s0 = true := by
  decide +kernel

private def t_root0s0s0s1 : SignTree := .split .y
  (.polynomial)
  (.polynomial)

private def poly_root0s0s0s1Scales : List ℤ := [0x16c000000000000000,0x1e7800000000000000000,0x1e52800000000000000000,0x7e900000000000000000,0x2f7600000000000000000,0xbdd80000000000000000,0x9a3f80000000000000000,0x5892768000000000000000,0xe4037f7fca26e77da400000000000000000000,0x7fc54b36de80b9753200000000000000000000,0x3d648e3478b2f59c4700000000000000000000,0x2f0ba4502acd61738380000000000000000000,0x19ed310af1d516994240000000000000000000,0x3232d07a16613666a320000000000000000000,0x6c8d9ff545645cba1270000000000000000000]

private def poly_root0s0s0s10 : List (List ℤ) := [[-0x77c3853dedcee82e02d1fba53,-0x3563d9798d3c592d03a48,-0xb0d487e5b2c07562d08,-0x18ef5c00303c64a1031d8,-0xf2518b244de9f600a38,0x5fc887870d0e9a211b8,0xb660de4bff70c83f78,0x4e71e6fa296fa1128,-1,-1,1,1,-1,-1,1],
[-0x7c3b97bb3f0f19ee108dc0a53,0x68f2644378868284b138,-0x62411a9bcce78813628,-0x1ce9cb2830b91d4df7658,-0x104df59523c7ace00f58,0x6ea15ac888ba3b260f8,0xb8f0abebc8181ab9d8,0x4c5ee6899c60c9128,-1,-1,1,1,-1,-1,1],
[-0x819f5a3d411f2616882ae4a53,0x4765517f6d990a18ed058,-0x31cb687aef2c4fec348,-0x20e99a264d15b2aee50d8,-0x110f3a186d4168c3f178,0x7ea8492062159dbe738,0xba3e84d8f1f6da3438,0x4ab1cffa029be9128,-1,-1,1,1,-1,-1,1],
[-0x887984960e5cfa2ba04278c53,0x8c164183d9c17a3ce7b28,-0x1f89e02229babf2a628,-0x24beaa9381e27d52de058,-0x116feace705bddcbca98,0x8e92db88370745d2478,0xba8ff644f03e649e98,0x4966594d31aa3a128,-1,-1,1,1,-1,-1,1],
[-0x917466f8e6fd0c0a2e0717e53,0xd37ca8e1031a097953cd0,-0x2af0ca0a3eac5e91148,-0x283b7fbfa955d9d0fdfd8,-0x117b7e657d35a50df4b8,0x9d7177cd3af62d848b8,0xba1ca5f6ec13e5e8f8,0x48792267351243128,-1,-1,1,1,-1,-1,1],
[-0x9d56caafc347999b283c95353,0x11c5c1b8b3c8794fdd6894,-0x52cae513b1d40106958,-0x2b372e6404df4f028e658,-0x1140723496a5e41e1dd8,0xaa9e29715c51cfdcff8,0xb91095602ebf7e6b58,0x47e797bd9f9775928,-1,-1,1,1,-1,-1,1],
[-0xacfbfe441e0fc69b57e832953,0x16567a67cbdca2c3333a5e,-0x953868db5a0a3bda6a8,-0x2d8ef791b2765012aded8,-0x10cf0bf83d56f2d6dbf8,0xb5ad410d006082a6638,0xb78e5bc8a9f348ddb8,0x47afcbbe41e7f8928,-1,-1,1,1,-1,-1,1],
[-0xc145dbb27f545138be2dea323,0x1ad48d65cfea742c18fa4e,-0xefb344243e6a3f3fb18,-0x2f2791dc75ec02132f9d8,-0x1038470ada69674d7098,0xbe5fbc8400cc3d152f8,0xb5b1523eed68849398,0x47d0496fb2284afa8,-1,-1,1,1,-1,-1,1],
[-0xdb08379cca672743a15a56cd3,0x1f2a6ccb486bc7dd4f9ad0,-0x15f176da589eeaa87108,-0x2fee23c23e876cc6659d8,-0xf8ceb644fb746776b38,0xc4976a609665e8cabb8,0xb38fabf6d91128ae78,0x4847e2ce0fcc66528,-1,-1,1,1,-1,-1,1],
[-0xfaee22a8250eb5a00f3146193,0x2342d033364882bc6d48b8,-0x1dfae1d8b5fddf7a37c8,-0x2fd8f24fd1337e4d8bc58,-0xedcccac33cf1809da58,0xc84cbaa6dc975ac8cf8,0xb13c75c25b1c24fad8,0x49157d666f2e0ab28,-1,-1,1,1,-1,-1,1],
[-0x1215a8f1b0efe0872fa5dc09d3,0x270915c907e347552b64e4,-0x26d3ac5f95b761985208,-0x2ee7c702ff86496b860d8,-0xe362faa3fbe9c19ba78,0xc9862f7398fc11e9938,0xaec9774f890a952b38,0x4a37dfb3584fdcd28,-1,-1,1,1,-1,-1,1],
[-0x14e46f8234afffd41bff772873,0x2a6992287eeb2577d55ee4,-0x30308a0dd8546e8d5ac8,-0x2d240fead3e8e60ba6f58,-0xda5546074c4e1055298,0xc8515fb8f298d86fd78,0xac48f0d763142b2498,0x4bad81bcc43cff228,-1,-1,1,1,-1,-1,1],
[-0x181233acb8ed40ac1a47f10dd3,0x2d51c907ea1b175541e828,-0x39bf7a96288aafaa1548,-0x2aa0bd061b275bbc31fd8,-0xd34231a8003782e2db8,0xc4bd7e6bc42a6643ab8,0xa9cf2fe89119150ff8,0x4d74637e0474ced28,-1,-1,1,1,-1,-1,1],
[-0x1b8b9b628108bb3ccf3855e793,0x2fb088a516101d0abff734,-0x43287d74ff3ce7c77c78,-0x2779dde0b3affdcc4e458,-0xce9fabde246880b60d8,0xbed758743503216f3f8,0xa773f5f9685fa3e458,0x4f89eb93ffd26db28,-1,-1,1,1,-1,-1,1],
[-0x1f319ff5f6ee4bfe17b0e003d3,0x3175e1ed585ec79061125a,-0x4c0e172a74cb3b190668,-0x23d402700ac9a0bd1d6d8,-0xccb9ea661fb7a1bccf8,0xb6a6bbb443f01a70038,0xa553ab6c895bf71cb8,0x51ead0b6305fc1d28,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s11 : List (List ℤ) := [[-0x84c2a0e2565c95b821c4b86ca,-0x33dabac488671ac843d5c,-0xaa49f6a0733fbce1afc,-0x19bd092b21def253537d4,-0xf047c02e1892c0d30e4,0x640ee7d2afa265f5164,0xb59a7a8f8c015bc9c4,0x4e96fa0c0c0c495ac,-1,-1,1,1,-1,-1,1],
[-0x8919cb5fee59c963c096e5eca,0xdd34579fa786d4efafa4,-0x5f478b0382953037cbc,-0x1def745575636f41462d4,-0x10218f2b5d63173f2b24,0x732497db76df2994ce4,0xb81d3e1e9d23e7e784,0x4c83f99b7efd715ac,-1,-1,1,1,-1,-1,1],
[-0x8e53edf1135c33bfc2a233eca,0x542ba756540155fea3964,-0x347d7d87ae31499cc7c,-0x220d87d7f09aad68504d4,-0x10d81351a8ab261ef7e4,0x8331432a17e487727e4,0xb963998d5e434ec544,0x4ad6e30be538915ac,-1,-1,1,1,-1,-1,1],
[-0x9500389f485502309c07fadca,0x9e177b4ce9989c618d244,-0x2996e5dfb20945d269c,-0x25e9a47b0b9d76c9ff6d4,-0x112ffb8ee53fe6a4ab24,0x92fdd40a5c9d6649264,0xb9b10bb55f690ab304,0x498b6c5f1446e25ac,-1,-1,1,1,-1,-1,1],
[-0x9dcd2fcc39bc3f211d7c7e4ca,0xea6410e8f4947c85626d4,-0x3d9e54f2839d61cbedc,-0x29592630ab380aa4e89d4,-0x11354f2d4778d98420e4,0xa1aa52b31edc4d6bc64,0xb93b79dda1ff2a10c4,0x489e357917aeeb5ac,-1,-1,1,1,-1,-1,1],
[-0xa985693afbb68f3c8d11d124a,0x137c8d6990f802f3bbc5ec,-0x6ef7ca899ca556e8554,-0x2c3636b4af3b3d1a8fed4,-0x10f6cd3069e6d3aa9d24,0xae9d0c47be4a0f0cde4,0xb82d6d594d3e334e84,0x480caacf82341ddac,-1,-1,1,1,-1,-1,1],
[-0xb90779cd9c1bf36788f5def4a,0x184ee04e3a3a413d991f60,-0xbb60f48b648b830076c,-0x2e614deae7a60b483e6d4,-0x1084bc10bd63e5db37e4,0xb9738bea88edbbc5ee4,0xb6a8482a03d396c044,0x47d4ded02484a0dac,-1,-1,1,1,-1,-1,1],
[-0xcd37e1fe38eabc67b664abae2,0x1d073b481695f550b950d0,-0x11ff68e10832657d4154,-0x2fc262fad8ef0b827ac54,-0xfefe3f59b8a88f1c4a4,0xc1f55832c1c5fcf2ee4,0xb4c66b5129fef2f984,0x47f55c8194c4f342c,-1,-1,1,1,-1,-1,1],
[-0xe6ec6777471f6e26a99adb18a,0x218f8fee42de017e613814,-0x1993db4a2e71fad6147c,-0x3049d129b7b52162d87d4,-0xf48b1b981abcd53e4e4,0xc8086758f0ebf375b64,0xb29d497b6b647063c4,0x486cf5dff2690e9ac,-1,-1,1,1,-1,-1,1],
[-0x106d1446787ffe06b4fad1152a,0x25d22c8b010c74456f42c4,-0x2233009f54a7992b178c,-0x2ff0f373041edd57d20d4,-0xe9e8103fa5c4c17f524,0xcba73c6c28b7b8754e4,0xb03f60b1cfd278c384,0x493a907851cab2fac,-1,-1,1,1,-1,-1,1],
[-0x12d49be15ecd227b37aed7db0a,0x29ba1d5ad6c44f6206725c,-0x2b9497861ffa038a745c,-0x2eba79e02d2fef6661cd4,-0xdff0bc4bbaf986983e4,0xccd89fe2eb5e9dad1e4,0xadbe15bbae390f5f44,0x4a5cf2c53aec851ac,-1,-1,1,1,-1,-1,1],
[-0x15a4ebf8cb2f6fb92d9a0014ba,0x2d337c5b99a3aa582e0c7c,-0x35696707fd178925886c,-0x2cb27b9fa45c14cd0ddd4,-0xd75fd5b8039efb30224,0xcba8e5da5c834adff64,0xab2b6bdccd110e7c04,0x4bd294cea6d9a76ac,-1,-1,1,1,-1,-1,1],
[-0x18d4ea7d356019283612b1290a,0x302ba9a3cc8f016bcf6ec4,-0x3f5c1761bc0db467fc5c,-0x29ee48dbc99ee8381b1d4,-0xd0ca7b820efe7145ce4,0xc824b4566a2fd602e64,0xa89b939aff718ee2c4,0x4d99768fe711771ac,-1,-1,1,1,-1,-1,1],
[-0x1c51160ae17377ccb53c58722a,0x3291663ab11e81f87b7dcc,-0x4911ed2e669eb8d906e4,-0x268bff52185ffc369b4d4,-0xcc9d8be75fbd4ae2f24,0xc2553bd598b1f3b3de4,0xa6264b368e11be2284,0x4faefea5e26f15fac,-1,-1,1,1,-1,-1,1],
[-0x1ffa309f840900d0b147ef960a,0x3454cb697056251b6126b8,-0x522b54523dbb997f8fcc,-0x22b1e4aafd6aa7a00a6d4,-0xcb1ce3984a0b3493be4,0xba3dd48b1cd15d900e4,0xa3e80b80bb75684244,0x520fe3c812fc6a1ac,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s12 : List (List ℤ) := [[-0x931a86ca8bd84a05137690f8c,-0x31d30cfe7137622732668,-0xa649056b057d1e61e28,-0x1a800df784589a7b68fb8,-0xedaec0234b7c65dd718,0x67ad18e0b19407ba018,0xb4ca022017551f4658,0x4ed1db8cc6568f948,-1,-1,1,1,-1,-1,1],
[-0x9746314eb39b7f17c91c49f8c,0x158ca177e882ec275d598,-0x5fa71ebf46376ee9d28,-0x1ee48d6631a2b6f52f3b8,-0xfeba75821befa746418,0x76fed2bcd3030773e18,0xb73e8cc44a5f89a158,0x4cbedb1c3947b7948,-1,-1,1,1,-1,-1,1],
[-0x9c4f7dcf1c7f23eb46a13df8c,0x6150ff6ea236901129c98,-0x3b350f0ae5de0da8c28,-0x231aa3c51a694dfc203b8,-0x109761e5afc959948f18,0x8712208ef1080754618,0xb87c3bda7c2c3c7c58,0x4b11c48c9f82d7948,-1,-1,1,1,-1,-1,1],
[-0xa2c9d9424454b7b39330a098c,0xb0561d0b7648e9941f718,-0x38311fc94c093cebea8,-0x26f77c922cec924a470b8,-0x10e6df4f464cd9b0be18,0x96c2e2251357fd68818,0xb8c47fe4599cce8758,0x49c64ddfce9128948,-1,-1,1,1,-1,-1,1],
[-0xab67ae41b38235de69067638c,0x1015d7d2372d0cc8847958,-0x553b82f97829aee30a8,-0x2a538ca8fe38f2d494fb8,-0x10e69d6aa1e3e8e98718,0xa54068980b8fa821418,0xb84b7da8bc60309258,0x48d916f9d1f931948,-1,-1,1,1,-1,-1,1],
[-0xb6f703e25d95bf9074f58dc8c,0x153140c70e43c233bfbab8,-0x905197269944da7e148,-0x2d0c4873151b8b59ce1b8,-0x10a58679a925ce6c2018,0xb1fcfa106dbb5789a18,0xb73a465ca99f4f2558,0x48478c503c7e64148,-1,-1,1,1,-1,-1,1],
[-0xc65952c6caddf9392905f7a8c,0x1a418dfa91de9b75bbf9c8,-0xe6cf58c261cde349568,-0x2f058a57170be201cf3b8,-0x1033ce9b60ad6febe718,0xbc9f232cd7caf9c8218,0xb5b106bb7502f03058,0x480fc050decee7148,-1,-1,1,1,-1,-1,1],
[-0xda755d8cfe342ee58cb8a0a9c,0x1f30457f85344304c5a488,-0x15575d71fe20aafd36c8,-0x302aac673f5259bce1838,-0xfa1fabe84663a3eb198,0xc4f4c85c336a887fb98,0xb3c927b957511186d8,0x48303e024f0f397c8,-1,-1,1,1,-1,-1,1],
[-0xf4227a168592e2f6e007b840c,0x23e6f4d69b3eb561dc3c58,-0x1d875835db374ca28428,-0x306f584f88b2c112cfbb8,-0xf000f614c36eba39318,0xcae7e97e9db6f4a4418,0xb1975b7bc7e00cda58,0x48a7d760acb354d48,-1,-1,1,1,-1,-1,1],
[-0x1140db361f628fad0c25408fcc,0x284f9dec1fd78a83d80d18,-0x26b7b2f8e3f85a5ec6e8,-0x2fd01083f1e26511715b8,-0xe5ce569e221fe3bca18,0xce750a1fa047ae56418,0xaf2d9142e81dc5e758,0x497571f90c14f9348,-1,-1,1,1,-1,-1,1],
[-0x13a9a5494d683f9e0e6342a50c,0x2c5518652b56c570f02ef8,-0x309be946cec5de7a42a8,-0x2e5275af4511100a5f7b8,-0xdc5a3630ff3713d8318,0xcfa3309c6704e65a218,0xac9ccaef5069278858,0x4a97d445f536cb548,-1,-1,1,1,-1,-1,1],
[-0x167c07928036ae61e023192c2c,0x2fe36134c3dcfaf90a4a78,-0x3ae1133eef9b748b1368,-0x2c054b62cacc5bcf87bb8,-0xd455968aa93af682118,0xce7d6e889e42a6beb18,0xa9f6cecf8d7c346258,0x4c0d764f6123eda48,-1,-1,1,1,-1,-1,1],
[-0x19aecd0c8efa5b3a270ed4190c,0x32e7d2714f71a0833d9618,-0x452ec6efed890b392ea8,-0x29003f075084bf1e513b8,-0xce4be0f41175141bb18,0xcb0de4a4a498e047018,0xa74fb0609da4efde58,0x4dd45810a15bbd548,-1,-1,1,1,-1,-1,1],
[-0x1d2e4ab0140bda6bf0ef7bedcc,0x35513d62ba1e53e0f28538,-0x4f27da4b0c80433f3c08,-0x2563740feafbbde907bb8,-0xcaa0a9295a379a57e18,0xc55a34b7bbf08a2b818,0xa4bf2aacbd0b642358,0x4fe9e0269cb95c348,-1,-1,1,1,-1,-1,1],
[-0x20db095d4b17020d0f285bd70c,0x370fe0c1b32fed19089fa8,-0x586af313f81b6560f9e8,-0x2156d86edce2a42e40fb8,-0xc98f496663e8b2aa318,0xbd6153a0e53df1c6618,0xa261c6f3d04309c458,0x524ac548cd46b0548,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s13 : List (List ℤ) := [[-0xa2d9d5c9638ac7151b31e42a8,-0x2f54cbe7941fe8ff5ca36,-0xa4f28b5aa3896e697c6,-0x1b33beef5cbda35872682,-0xeaa31f31fcf5442e16a,0x6a980957396e7ffd92a,0xb3f38842eb7293921a,0x4f225f2e7a3f04d3e,-1,-1,1,1,-1,-1,1],
[-0xa6d0136d0f1572df0d8547ea8,0x1dab5db8ff45edbcdfaca,-0x637221fa1895a05d886,-0x1fc4485281c6e6fc67182,-0xfae31ee4de550bf832a,0x7a262d1289aaaa19caa,0xb6587f667e15467b5a,0x4d0f5ebded302cd3e,-1,-1,1,1,-1,-1,1],
[-0xaba22a94e25b302fc9c2f2ea8,0x6ebe840ee2b2c7365078a,-0x45f258c082042ef3d46,-0x240c3c268b4ece4e35682,-0x104f35e04dc4753843ea,0x8a4228f550e181ff52a,0xb78c278e5e3fafa49a,0x4b62482e536b4cd3e,-1,-1,1,1,-1,-1,1],
[-0xb1e76fdf55e642978cd7e3828,0xc2b5485b6c892804db26a,-0x4b4439de1f1d560d246,-0x27e3d1f8da6c16b65d582,-0x1096b581e66d2984caaa,0x99da667fe657b98c2aa,0xb7cde2e455ab821dda,0x4a16d18182799dd3e,-1,-1,1,1,-1,-1,1],
[-0xba55cfe69ae8a70f10cccd5a8,0x11846fbe06b4c847a6a49a,-0x719de0d8fd164236406,-0x2b26ce3c1ad5a48e3d882,-0x10918c99f39c5e90326a,0xa82d262564d2f03d52a,0xb75015af164c91271a,0x49299a9b85e1a6d3e,-1,-1,1,1,-1,-1,1],
[-0xc5be55bff07408c1abf94c968,0x16e17ae9cd4ba5810dd8b2,-0xb697027b4de55e7e296,-0x2db61caa025f9c1546382,-0x104ebba19abd8aa28e2a,0xb4b85e7757ed1aa40aa,0xb63a5905833c2f605a,0x48980ff1f066d953e,-1,-1,1,1,-1,-1,1],
[-0xd504ed62eed2d7c2e1615dde8,0x1c2befffba724a2529561e,-0x1172b85d918811c758e6,-0x2f791d656d8aa013f0c82,-0xfde52a1a1e9e8c1d0ea,0xbf2b648314a7273212a,0xb4aba45ca11e78559a,0x486043f292b75c53e,-1,-1,1,1,-1,-1,1],
[-0xe9122de14554fc7b1c9f7fc04,0x214cf50fb2f9ad864320de,-0x18fc304bc0cf8d1e2c96,-0x305ea7dd416c9ddc2fd02,-0xf5084946f0cb9b1c92a,0xc75a4fb368b2fdf0e2a,0xb2bc689b7d3fc91a5a,0x4880c1a402f7aebbe,-1,-1,1,1,-1,-1,1],
[-0x102be97b3e2503393be48e1e88,0x262dcf752e76e5a561d51a,-0x21c3c09c446d747b5ac6,-0x305dc6707b3a8e570be82,-0xeb4e1983544451adf6a,0xcd330b894becf8b7d2a,0xb08097605aa8aca81a,0x48f85b02609bca13e,-1,-1,1,1,-1,-1,1],
[-0x122b7ad9b4f29ae1979d186b18,0x2ab85111e1b9f7b647660a,-0x2b7f9e28cc83e95c6666,-0x2f762dd3d5ba93cf21382,-0xe19b63cd697595f472a,0xd0b4097e3f7cf1752aa,0xae099122746680b35a,0x49c5f59abffd6e73e,-1,-1,1,1,-1,-1,1],
[-0x149607778cc28ce5a5dbafb848,0x2ed73989190c02c4bf77b2,-0x35df3dc22782ce6eac86,-0x2db073396ce5dc27b1e82,-0xd8b8e39001708a651ea,0xd1e485630617041e12a,0xab67f4dba44717aa9a,0x4ae857e7a91f4093e,-1,-1,1,1,-1,-1,1],
[-0x176b009d8c1d204c085ef6c8c0,0x32768574255d956da6caf2,-0x408c4c01c6e59c0ed326,-0x2b1e043ac801af3001882,-0xd14d8d2068461a593aa,0xd0ce4e8d60d421d95aa,0xa8ad4be53d459c92da,0x4c5df9f1150c62e3e,-1,-1,1,1,-1,-1,1],
[-0x1aa113f87712b12713a9888348,0x3583a5883f8dff9e15336a,-0x4b2b968a4571b6bf0706,-0x27d8e385b27710c2ad882,-0xcbdad420991e2af886a,0xcd7908277c1a92f912a,0xa5ed8cb368e6fd751a,0x4e24dbb255443293e,-1,-1,1,1,-1,-1,1],
[-0x1e246b807ee1a89305993aef98,0x37ed97a644f4714b138eb2,-0x555dd41bdb9c414cbcf6,-0x24032d4c4bb05e60b6d82,-0xc8bad67e3d8658f6a2a,0xc7e6d2f3b80e8556eaa,0xa3406f1a56c421105a,0x503a63c850a1d173e,-1,-1,1,1,-1,-1,1],
[-0x21d5564e3d5c164f5f68277fc8,0x39a4dbccb053b714473466,-0x5ec038e1aebe645eab26,-0x1fc66678b6444ff7f0c82,-0xc82050c6d9742b9e6ea,0xc01252d77802c4a752a,0xa0c28cc88d802c839a,0x529b48ea812f2593e,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s14 : List (List ℤ) := [[-0xb40cb29deb31bbc3b63baf730,-0x2c68815b321ca90524728,-0xa65d9e326484fc8a4e8,-0x1bd3d97a718d4b883a4f8,-0xe7434a67727d0be4058,0x6cc84a94c2bf7e9cc58,0xb31ac00a82c5fdcf98,0x4f8859eb6e8417008,-1,-1,1,1,-1,-1,1],
[-0xb7c44d71d68821e9922420730,0x261f0b49a1133e5d945d8,-0x6ab01aa7a3f2968a1a8,-0x208a4f8c556325583f7f8,-0xf6b37ef732840ccf518,0x7c941551a08c68963d8,0xb56ea390ad2fed9fd8,0x4d75597ae1753f008,-1,-1,1,1,-1,-1,1],
[-0xbc59a5b5d17979c01d82f4730,0x7c5cd8f59f788fa250698,-0x54aa410b4a3722b9668,-0x24de2362bfe040edb2ef8,-0x1001ace843723b03f7d8,0x8cbb9dc786d80eb2558,0xb696c4ad73e7017018,0x4bc842eb47b05f008,-1,-1,1,1,-1,-1,1],
[-0xc2678ab820a0a36536ff06130,0xd517b06424146377faa78,-0x62b06117304f87189a8,-0x28aad0208d005443e6ff8,-0x1041a46475837d66b498,0x9c3f6b592e3c8b1f0d8,0xb6d07732bd7d08b058,0x4a7ccc3e76beb0008,-1,-1,1,1,-1,-1,1],
[-0xcaa6f320d40d089eb3a48ab30,0x12efe4dfea9fcb3f371fe8,-0x928fa8fc91c20777e68,-0x2bcf9737edce3c97768f8,-0x103840f033c655ca2758,0xaa6c544c4c070853658,0xb64c5ee7142ab91098,0x498f95587a26b9008,-1,-1,1,1,-1,-1,1],
[-0xd5eb712de85eb007feb1a3c30,0x188ad889bbfc1814830940,-0xe17be70300959b4cac8,-0x2e30ff9f544f173effff8,-0xff48594b99ed593b818,0xb6cbb6ff268946149d8,0xb5309cc338f9cb48d8,0x48fe0aaee4abeb808,-1,-1,1,1,-1,-1,1],
[-0xe51ae8952dd1e7df99f16ca30,0x1e0b734c8f8456205d3fdc,-0x14c1340045001a4daea8,-0x2fba0a48379c58cf0faf8,-0xf864dd8ec64270bc6d8,0xc11577e030fd55ddf58,0xb39af2f5e189b08118,0x48c63eaf86fc6e808,-1,-1,1,1,-1,-1,1],
[-0xf91f506768b57075775ff0bc0,0x235a964260b968e011dcfc,-0x1ce66b1144045a53dec8,-0x305d1ed818744a38ee178,-0xefd6d499f5dc2cb9718,0xc923b67a5a73ac3ee58,0xb1a2da58efad250cd8,0x48e6bc60f73cc0e88,-1,-1,1,1,-1,-1,1],
[-0x112d1ebac9a339f378f5c757b0,0x28615a0575a55730f03fe8,-0x2640632a2b61888db8e8,-0x3014b3a42e885394058f8,-0xe68f4d508dc43ce4a58,0xcee82be8bb43a4c3c58,0xaf5b8403721ee52d98,0x495e55bf54e0dc408,-1,-1,1,1,-1,-1,1],
[-0x132e05daa326c8348f2c803d70,0x2d097c1160635e2b8688d8,-0x3080f5367481f27cd568,-0x2ee3b3f026d07c4193df8,-0xdd69c44ee8598ac9918,0xd26325044c7695fcdd8,0xacd5c1a3bd8bc88fd8,0x4a2bf057b44280a08,-1,-1,1,1,-1,-1,1],
[-0x159ad27abaec9515df032dd0b0,0x313dbfce3d227e80d10020,-0x3b53d2164ecd995caae8,-0x2cd5a7705b2b881a5baf8,-0xd524e230eec508af9d8,0xd39c0a9e54a59337d58,0xaa21cf4ced30893618,0x4b4e52a49d6452c08,-1,-1,1,1,-1,-1,1],
[-0x1872e2979317087538a52a62d0,0x34ea3d3e8fcb554bc6e120,-0x465f837549376dd1f868,-0x29fe9e0feb93195609ef8,-0xce5d4534e89c241e598,0xd29b6a1a35c1f97f7d8,0xa750f9631a497a8558,0x4cc3f4ae095175108,-1,-1,1,1,-1,-1,1],
[-0x1bacc5047f2647a7f4068c64b0,0x37fc974824721149ae0078,-0x51465c4c571fec03aa68,-0x267ae2fb212b3edc034f8,-0xc98a3af2e32cc47e958,0xcf6670b94740e575e58,0xa47719519992752698,0x4e8ad66f498944c08,-1,-1,1,1,-1,-1,1],
[-0x1f347856f8ca6956c45127ab70,0x3a64139055bd556b9ec500,-0x5ba746741d3411d5ef88,-0x226e79ee8374d6ad4ddf8,-0xc6fc4ee111eebe53418,0xc9fbcbeb6821af9cbd8,0xa1abe3b68e153c70d8,0x50a05e8544e6e3a08,-1,-1,1,1,-1,-1,1],
[-0x22ea1254d90668ea94dd9b12b0,0x3c118de41c6ad9b3a1eb04,-0x651e5aac72efa9003128,-0x1e0469cb07ea2c174aef8,-0xc6dd925d8996a3850d8,0xc251e0f6f4478c9ff58,0x9f0c02af2084a20f18,0x530143a7757437c08,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s15 : List (List ℤ) := [[-0xc6bbffc72b2790afe7acc68a0,-0x291722f46c2d2af07ef7c,-0xaa9765bdd09ee06601c,-0x1c5c91dd3ff923838b534,-0xe3aed936e80233fcac4,0x6e39a0f63a6ea680244,0xb2430e3a9353f554a4,0x5003a08201b6f3c4c,-1,-1,1,1,-1,-1,1],
[-0xca2c81d8c55a33fee496a80a0,0x2ed6d036b2a067d2ae884,-0x755db53e79b0096941c,-0x2132d25e4a16ca6248d34,-0xf24cd884154bb12abc4,0x7e44dcc2591c1849e44,0xb4843e56fff28199a4,0x4df0a01174a81bc4c,-1,-1,1,1,-1,-1,1],
[-0xce8063331993cd2c172d060a0,0x8a14464881fd9a92a8484,-0x67465c8a8d0f9a8241c,-0x258cbae0e7c1e05b85334,-0xfb0e9168b2753b611c4,0x8e7b55ca5d5f7cad944,0xb59f389c57a39f9ea4,0x4c438981dae33bc4c,-1,-1,1,1,-1,-1,1],
[-0xd4556bbe1bf5711f878cc57a0,0xe75fc71f81c0447324784,-0x7e4a5ba89f222bc68dc,-0x294938278c97ef0e99134,-0xfe9d0a8f9bb752e44c4,0x9def458372ee02a8344,0xb5cf42849dd13b33a4,0x4af812d509f18cc4c,-1,-1,1,1,-1,-1,1],
[-0xdc67133d8394e2b661f0656a0,0x1456115b8d224004616744,-0xb7cfee8457971eeb1dc,-0x2c4b2d1cad5fd31c78134,-0xfdcd7cc74349e4e0cc4,0xabfbbe7e3afb0998c44,0xb5433f5634f8ec78a4,0x4a0adbef0d5995c4c,-1,-1,1,1,-1,-1,1],
[-0xe78ae982e1730a1a3f6e49820,0x1a2af6fa3cbe4e3c7fe904,-0x110a97e3769b4f476d4c,-0x2e7ad77c90482c6135534,-0xf98f1cbad404bf529c4,0xb8353e4979ba4326444,0xb41fd7ebbc14d23da4,0x4979514577dec844c,-1,-1,1,1,-1,-1,1],
[-0xf6a845fbed8b8ee80a7bb6d20,0x1fdd88315d15895069bb94,-0x1851a6af520abe973bfc,-0x2fc6ec427071a51622734,-0xf2db689dd0b005ec7c4,0xc25bffa727c70693b44,0xb281992d99bfb346a4,0x494185461a2f4b44c,-1,-1,1,1,-1,-1,1],
[-0x10aaa07188b0cae1d8871583f8,0x25567bb248b12cd1896634,-0x210e084e74a5e792a5cc,-0x30256ed95d0c778c3d2b4,-0xeaa8de8291809079e44,0xca4fff6692e8f3160c4,0xb07f03e88452ab2724,0x496202f78a6f9dacc,-1,-1,1,1,-1,-1,1],
[-0x12469ca608033f5c0fbd91fd60,0x2a7ed81acc2a2574cbc3c4,-0x2af410a4b4b0f5e7231c,-0x2f9446113c509a2e9f934,-0xe1e00014013c1b36ac4,0xd006a63639adfec0244,0xae2a88ac563aa768a4,0x49d99c55e813b904c,-1,-1,1,1,-1,-1,1],
[-0x144950049b06220252f65da400,0x2f406166c0df39bf7641c4,-0x35b18011e2464b022fbc,-0x2e1991d85a97f97ca7334,-0xd952886afb8131975c4,0xd38209c00d520f98844,0xab946a5e7dc3f9afa4,0x4aa736ee47755d64c,-1,-1,1,1,-1,-1,1],
[-0x16b8d67c768e2857a913989ae0,0x3385f9ad37de5c60491aa4,-0x40ee8c2a63a2fb431bdc,-0x2bc3c4b9ede227ab86f34,-0xd1b4b8b7adaebbfd1c4,0xd4c9b762c56c3c6d144,0xa8cc822b579a4392a4,0x4bc9993b30972f84c,-1,-1,1,1,-1,-1,1],
[-0x1994788de5ae1c519ad36bd710,0x373bef219829f9275702e4,-0x4c4ee8f299f690504f7c,-0x28a98421f608e99ef8034,-0xcb98a0775be718d03c4,0xd3e4fadaf0d9d2f8a44,0xa5e3df81c33b00d6a4,0x4d3f3b449c8451d4c,-1,-1,1,1,-1,-1,1],
[-0x1cd2a582930b18a7a1786cb8e0,0x3a50315113830d8efbc084,-0x5772c001fb5d0a48b4dc,-0x24e95266e1ed08e8bdd34,-0xc76b45eeebaaa97c4c4,0xd0d6932e6f5f40ee444,0xa2ee3ec44098f4c4a4,0x4f061d05dcbc2184c,-1,-1,1,1,-1,-1,1],
[-0x205f312b8ce47e380f450d9900,0x3cb26794d4e0ddc85b2444,-0x61f782f2ceaa1989fe6c,-0x20a9059961e2d27eb1334,-0xc57393a29585bbc8bc4,0xcb99c82cff76fd7e644,0xa003515ae62ebf4ba4,0x511ba51bd819c064c,-1,-1,1,1,-1,-1,1],
[-0x2419f98d9b395a2c0577b2dde0,0x3e53e2b14bbf173dd1dc34,-0x6b78868375ac8ac47cbc,-0x1c150e1acfa5a9d706b34,-0xc5d2ef831f4db808fc4,0xc420d2d88bc690e9b44,0x9d3fd1d17ebedea2a4,0x537c8a3e08a71484c,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s16 : List (List ℤ) := [[-0xdaec8531084ae200f4449c0c0,-0x2569f1ad0833d8fde87b8,-0xb1a2fc54415838ec2f8,-0x1cca9f8894717ca2766a8,-0xe005ec0d59874ddecc8,0x6eea9b94b3f345bb9c8,0xb16f9ab7aaa90f4288,0x509405f3a18d1ec58,-1,-1,1,1,-1,-1,1],
[-0xde0e3ed9841f39063528170c0,0x37c18cd2fa8e238bed248,-0x836cbdb9492068aa078,-0x21ba8faf35745c02c0ca8,-0xedd08d5d9228bfcb648,0x7f3754d86ed815b20c8,0xb39c5d682b86063b08,0x4e810583147e46c58,-1,-1,1,1,-1,-1,1],
[-0xe21cbbb2e326e077818c330c0,0x97cce137dbfb98cecc7c8,-0x7da4fd14f187aec6df8,-0x2614fc5497e54162a12a8,-0xf5f088e9cdd517347c8,0x8f805fe447a2fc93fc8,0xb4a876d3e63afcb388,0x4cd3eef37ab966c58,-1,-1,1,1,-1,-1,1],
[-0xe7b827e47c2582513f7e14ec0,0xf96fe83c810c656a53788,-0x9ddbabc635646714778,-0x29bc68c101bdf381f12a8,-0xf9155d7e145cfdd6d48,0x9ee93c6feee9eaac6c8,0xb4cd1e1cfb09fadc08,0x4b887846a9c7b7c58,-1,-1,1,1,-1,-1,1],
[-0xef9de547a1209aec6e380fcc0,0x15b4d02f92573e2aa34668,-0xe112d1e99569d1c16f8,-0x2c97753581271d1af6ea8,-0xf8160da9c9b3a4732c8,0xacdadfcf43251e305c8,0xb4377609a4b57b4488,0x4a9b4160ad2fc0c58,-1,-1,1,1,-1,-1,1],
[-0xfaa4edd4dc8eaad25a3f7f7c0,0x1bbf76fd7cfd9ac65f7298,-0x143bea56433405c86ff8,-0x2e9229ac58ef6bf9f48a8,-0xf3dfc258a2762f53c48,0xb8f49e25499461564c8,0xb30aaf56602802d508,0x4a09b6b717b4f3458,-1,-1,1,1,-1,-1,1],
[-0x109b583070f851fbfc930671c0,0x219fa53b25feb2ecadf0d0,-0x1c1cb5d571df21b802f8,-0x2f9efade3b6b5f9abd2a8,-0xed66e18e43110b965c8,0xc2fecf79e75c73e73c8,0xb16221a544f7aded88,0x49d1eab7ba0576458,-1,-1,1,1,-1,-1,1],
[-0x11dbaf07dc52108b6c39383af0,0x273e012a068d309368cb10,-0x256a798499a1b0d35d78,-0x2fb78c8cbc052efc03828,-0xe59a7dfceaff15b5ac8,0xcadf23050654bddd248,0xaf5355b5de03f76188,0x49f268692a45c8ad8,-1,-1,1,1,-1,-1,1],
[-0x1378ec8848ad439fa8da682640,0x2c83997fb0aa35548f3868,-0x2fd522b59304cc56aaf8,-0x2edd34125fc42d58162a8,-0xdd5a042f8d9e79cd4c8,0xd08e9301d0fd68a2dc8,0xaceffb90d16bfe0288,0x4a6a01c787e9e4058,-1,-1,1,1,-1,-1,1],
[-0x157ddfb5def5615c03c168a580,0x315a52d1cfd3fe1543a548,-0x3b06a30be4c151a32b78,-0x2d193e38b5131572bdaa8,-0xd56d09ffba173613048,0xd410eb5cb115fc896c8,0xaa47c752a71b8d6d08,0x4b379c5fe74b88658,-1,-1,1,1,-1,-1,1],
[-0x17f0953188be16b2ca97209940,0x35ad47e64ff556d511e3d8,-0x46a402bf436176ee13f8,-0x2a7cfb54db0ca32bf06a8,-0xce7d250fb3cf28007c8,0xd56dd58ebc4ca006bc8,0xa76a2f40fd2d2ecb88,0x4c59feacd06d5a858,-1,-1,1,1,-1,-1,1],
[-0x1ad03e907856807f4382dd50a0,0x396916e00dbeaf97e6fbd8,-0x524e719d333a83858d78,-0x272194aae095e307109a8,-0xc911ad011ce78ca8448,0xd4ab5bf93a7e16519c8,0xa46805d5795f864308,0x4dcfa0b63c5a7cd58,-1,-1,1,1,-1,-1,1],
[-0x1e132bc984706db778f875b540,0x3c7c15407391a35d241188,-0x5da4442eb965a56486f8,-0x2327ae18638d9f56682a8,-0xc58d4e20943fdcb12c8,0xd1c9d713f0fe9aef1c8,0xa154ea69c6dc41bc88,0x4f9682777c924c858,-1,-1,1,1,-1,-1,1],
[-0x21a5078be58d61bf09d5fb1f80,0x3ed664b66627c21635db18,-0x6841ca67085eddce0ef8,-0x1eb6d706d85852ba96ea8,-0xc42d513ea879ec72e48,0xccc136c0de63b7c52c8,0x9e488b2fef8eddbf08,0x51ac0a8d77efeb658,-1,-1,1,1,-1,-1,1],
[-0x25657ac4c9cdde3313508d0f40,0x4069e2b2e41d6e8f1a1c20,-0x71c1ed4014f0fea8e8f8,-0x19fccda5e21007a5a6ea8,-0xc50a7d6e817b38aedc8,0xc57f9a18124733467c8,0x9b5fb3226049850d88,0x540cefafa87d3f858,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s17 : List (List ℤ) := [[-0xf09e0b4e6e81be26f7fa3ca80,-0x216a5c3702d53acd4064f,-0xbb795a31aba03d098f7,-0x1d1b47bfc7477c77da71d,-0xdc6897bbbff32e73a41,0x6edc335f5cbf724d0a1,0xb0a36177b125245239,0x51395a0bcb559a743,-1,-1,1,1,-1,-1,1],
[-0xf36a17067707975c26398b080,0x40cdfe11cf2c5edc42c31,-0x94c4228bad1bee0df57,-0x221edf305ed714032dc9d,-0xe95f9709dee12669f21,0x7f6c73c416ae49a3661,0xb2b9e79f8efbee2ad9,0x4f26599b3e46c2743,-1,-1,1,1,-1,-1,1],
[-0xf73002883ac43c18d655da880,0xa56eb195a58c820cf6091,-0x979949c50c04b9757b7,-0x26748188388ef7515bb1d,-0xf0e1dd449b94da91181,0x8fcbacf9d32a5e0c4a1,0xb3b55114f570254379,0x4d79430ba481e2743,-1,-1,1,1,-1,-1,1],
[-0xfc91bab0f1fab7f1d2e654240,0x10b2a80dc318fc00a86401,-0xc122ba97e79ea3d19b7,-0x2a0264afcecc4368f0d9d,-0xf3a3f67c38c246d1861,0x9f2e392ad9700d9fb61,0xb3ccc6a2219bee2c19,0x4c2dcc5ed39033743,-1,-1,1,1,-1,-1,1],
[-0x1044de96921e09259dfed53e00,0x1709ffc7325de2d9374419,-0x10e01bcf1585a14ced97,-0x2cb2f9d7fd7c4d37ec91d,-0xf27d7e3ed50658e06c1,0xad0a96e6969b1f56aa1,0xb32baa8d2686a5e4b9,0x4b409578d6f83c743,-1,-1,1,1,-1,-1,1],
[-0x10f3c588a1316c6e9c701d7460,0x1d45ff62eac81f257dcb65,-0x17a5028e6c28c36687bf,-0x2e761ef2c2b1c7069cc9d,-0xee58967f216f16077a1,0xb90aa84814219ca4e61,0xb1f3b5745f0b376d59,0x4aaf0acf417d6ef43,-1,-1,1,1,-1,-1,1],
[-0x11e45a721d301c8e046a370da0,0x234f49d8a4f8309681d69b,-0x201a739d8f7c96af0847,-0x2f420cf248bf6e0dea91d,-0xe823c2cdf08f9175e01,0xc2fea98f8ad9d097aa1,0xb03f09b393bb14c1f9,0x4a773ecfe3cdf1f43,-1,-1,1,1,-1,-1,1],
[-0x1325514db68af7abca39dbacb6,0x290e8e4b086ad41bfef9fb,-0x29f2ad813f15175772ff,-0x2f1405cea21fa7e0cb31d,-0xe0c60c9eff9b9b95861,0xcad1d181be038a0d6e1,0xae2237fd23fc17f619,0x4a97bc81540e445c3,-1,-1,1,1,-1,-1,1],
[-0x14c43c7ad616793d305eb432b0,0x2e6cfcdaf1d0d8e148ee59,-0x34d982f39edfcf01d477,-0x2df0c5529f70775889f1d,-0xd91555515b0712df741,0xd0808ddfc9ccbe9a8a1,0xabae2fd2819f912339,0x4b0f55dfb1b25fb43,-1,-1,1,1,-1,-1,1],
[-0x16cbdea29ab187da8a6a06bed8,0x3354b3f5ea0b3b30c83d51,-0x4075667c8be1babdc887,-0x2be4b7b027cb30b39ea9d,-0xd1cebab3c024beaa621,0xd4104e4a10c9abaec61,0xa8f216874e30c5ddd9,0x4bdcf078111404143,-1,-1,1,1,-1,-1,1],
[-0x1942329b174bcefb42c2b79010,0x37b1201830f456307aa425,-0x4c6885a0807b395516d7,-0x2903f8dc7bbf5496c531d,-0xcb90f2bd5d409c6e681,0xd588cfe0f3d8938fca1,0xa5fcff7a693926e479,0x4cff52c4fa35d6343,-1,-1,1,1,-1,-1,1],
[-0x1c2652722d6d5bada394e26bdc,0x3b6f47fabf1efd69e0a4c5,-0x5851e10af4d8fba119e7,-0x256a1fb4cb37f9a009c9d,-0xc6d8833351b187f8c61,0xd4eedbf5ffe933bc661,0xa2df80303eb880bc19,0x4e74f4ce6622f8843,-1,-1,1,1,-1,-1,1],
[-0x1f6e6ff3659b57884f5a2d2f90,0x3e7dff25a1b44f0fc1bc81,-0x63ce4f192838f0a1a517,-0x2139d7eb86932c3b7e91d,-0xc3fdb9f34f5e270abc1,0xd2406c203d20124caa1,0x9fad1af9a50f6bedb9,0x503bd68fa65ac8343,-1,-1,1,1,-1,-1,1],
[-0x23060f541912c62ed72514b018,0x40cdf8df13990ff430b7e5,-0x6e79562a3faa270e1e2f,-0x1c9c4dbed332ac694e29d,-0xc3344a9bbf3100de6a1,0xcd7226064acdbfe2c61,0x9c7d7ad2999a419859,0x52515ea5a1b867143,-1,-1,1,1,-1,-1,1],
[-0x26cca82326bcfa11bdb74dccd0,0x4251b56fb7036221399b3f,-0x77edcc19a6ee9e197ee7,-0x17c06e788bcd7124df91d,-0xc48c7649c9f7aa0cb01,0xc66e2130f3b22bc0aa1,0x996d7b242b3ad90af9,0x54b243c7d245bb343,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s18 : List (List ℤ) := [[-0x107ca6e04c1b7545f70f799300,-0x1d21e4d1e1f2008040190,-0xc8094951715dfcff510,-0x1d4c669b9e3563538c730,-0xd8f65d8131cee49f470,0x6e11717653377bb49f0,0xafe142e8ab40ad5df0,0x51f367f41a6882cd0,-1,-1,1,1,-1,-1,1],
[-0x10a3ab20777c59621089e43300,0x49eadc361edfeb66070f0,-0xa93fff372dedcfa7c70,-0x225db8fc69f7804c864b0,-0xe51a0b91dc7c9de9fd0,0x7ee7002064d01b2efb0,0xb1dfad0cea63a4a110,0x4fe067838d59aacd0,-1,-1,1,1,-1,-1,1],
[-0x10db5942ce3ce921a2f344b300,0xb2e1d39efcf75b595da50,-0xb4eb5dc454a3bf92fd0,-0x26a98aac2ff438e338430,-0xec028dbc5ff51add230,0x8f5fc0c402d0d1dca70,0xb2c8871100e976e430,0x4e3350f3f394cacd0,-1,-1,1,1,-1,-1,1],
[-0x112de129687e7b368ea44ed700,0x11c72336834a94cc082cc0,-0xe7d3090ae3ac137fc70,-0x2a19d7da318eea733beb0,-0xee6828768e85c4b9190,0x9ec07c2e1ce21821a30,0xb2d0eb6748c4651750,0x4ce7da4722a31bcd0,-1,-1,1,1,-1,-1,1],
[-0x11a73756939030412debd79b00,0x1853844c21e7bf352d00b8,-0x13e3ba399cfcc78cb5d0,-0x2c9cee507318c2cfad130,-0xed21f49e0a8558603f0,0xac8ce0a20021e7a8ef0,0xb2227bd5ad40aeaa70,0x4bfaa361260b24cd0,-1,-1,1,1,-1,-1,1],
[-0x1254db84e8cd2055d5a90c3500,0x1ebc3f64ba5127f9b40584,-0x1b3e91386ea001392300,-0x2e2686468869438e93cb0,-0xe916261aaef68605350,0xb87915967d66afd14b0,0xb0dd78dc6729a4b590,0x4b6918b79090574d0,-1,-1,1,1,-1,-1,1],
[-0x134554b78fa4b0150d9303b100,0x24ea00bcf9090df8bb35a2,-0x244264b6c31038ccfbf0,-0x2eb09a7c2619261529e30,-0xe32ca703fea449271b0,0xc25d0276886069aa770,0xaf1acf90f00c0ed0b0,0x4b314cb832e0da4d0,-1,-1,1,1,-1,-1,1],
[-0x14874ed1bf8ee76bf72ec371a0,0x2ac598f079a04884704672,-0x2e9d16da75940ba08b40,-0x2e3c029bdfa70814b0030,-0xdc43ec01fb33e156c90,0xca293ab7fb0fe916eb0,0xacee18987bd4264f50,0x4b51ca69a3212cb50,-1,-1,1,1,-1,-1,1],
[-0x16284fca5e657d22211d7ee000,0x3038720eb795f58488cab8,-0x39f6b202a55897a0a910,-0x2cd0d2e67acd482786730,-0xd527e6a1c5a8543ff70,0xcfdd819b290c88a5ff0,0xaa6782ed48056c92f0,0x4bc963c800c5480d0,-1,-1,1,1,-1,-1,1],
[-0x18330a3424bba358f22e629580,0x352cfcb122091a10fa7f70,-0x45f27e72bab11624c350,-0x2a7e842740507a3e3dab0,-0xce8afa5669d361714d0,0xd380d7e5ee104dba7b0,0xa795a51a0fcaa12810,0x4c96fe606026ec6d0,-1,-1,1,1,-1,-1,1],
[-0x1aad65612ded44edbd1b874a00,0x398f0f0ab56506775d3a74,-0x523025d055b15d87a810,-0x275be6f1b28ddb8c52c30,-0xc900d8de362fd05e530,0xd51b05ece342a291870,0xa4872f96f41c1c6130,0x4db960ad4948be8d0,-1,-1,1,1,-1,-1,1],
[-0x1d96641e0a3e565b484b1ad140,0x3d4c2fe97e314e9d5ff274,-0x5e4cd1d912ca433bc650,-0x2386e52912112da44bdb0,-0xc4fb2ac501a10116390,0xd4af943d66b9c3bdf30,0xa14c7af3273ad32350,0x4f2f02b6b535e0dd0,-1,-1,1,1,-1,-1,1],
[-0x20e41c2a6e9d00e00114a87200,0x4053c7a2682e27b2ba57c0,-0x69e433b5120ed81399d0,-0x1f2414d218796072e8930,-0xc2c7e8bbc093a82a6f0,0xd23a253b20aafeabcf0,0x9df8ec76aabe489770,0x50f5e477f56db08d0,-1,-1,1,1,-1,-1,1],
[-0x2481eeed8fb677c993c78a6180,0x429730dfbce5fc25047564,-0x7491614b2dc97876f660,-0x1a5e1f2f51f372c91aab0,-0xc2914a7dcafb9e40050,0xcdac2203b1c1dec04b0,0x9aa42be76f73b27490,0x530b6c8df0cb4f6d0,-1,-1,1,1,-1,-1,1],
[-0x284f27561c791815828d66ee00,0x4409a34ab4dd06c7ddd216,-0x7def75fbcd07aa3de730,-0x1564ff287d92f1247ae30,-0xc45f2ffc34aaabc6cb0,0xc6ebaceb361666a9d70,0x976b251d264c9495b0,0x556c51b02158a38d0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s19 : List (List ℤ) := [[-0x12064ac79ba0d5b7cec5594a00,-0x189a0b5cbb56c2fa3f8f0,-0xd7375f77d7fcb399b70,-0x1d5c766fd39d94ba800d0,-0xd5cdaf7e58b474e9210,0x6c8f1cab068ca1a2510,0xaf2c13c30f6ab33190,0x52c1f4da6967f9530,-1,-1,1,1,-1,-1,1],
[-0x12273da91c64e0c614c82faa00,0x5306f514df8ef5d4ff410,-0xc0b1ac2d152e7132b30,-0x2275bbacf30fcbe043bd0,-0xe11eae3a6e5d82fb950,0x7dab43a3be4c3e6c890,0xb11076670691afdc50,0x50aef469dc5921530,-1,-1,1,1,-1,-1,1],
[-0x125a1e25b6b25e44deefef2a00,0xc00e95373492969e303d0,-0xd5586b811c5d492dcf0,-0x26b30330ca4114aa8e7d0,-0xe7710d0787eb99bca10,0x8e406985386420bc090,0xb1e4d57d23e0f54710,0x4f01ddda429441530,-1,-1,1,1,-1,-1,1],
[-0x12a921b530a08deaec260a0600,0x12d29f6c1c7d8ee99fbab0,-0x11195642bcb160abf550,-0x2a021afc2e28e8fef8bd0,-0xe97f896afec1f099850,0x9da359ef1eae87bfd10,0xb1dc3d1fde22e0c1d0,0x4db6672d71a292530,-1,-1,1,1,-1,-1,1],
[-0x13203bd87528baf367d77c8200,0x198f49acb9feee82145b00,-0x1715547af020f6759290,-0x2c55318113d7160faa6d0,-0xe81fb2801f7e11e3010,0xab649950efaa49c2e10,0xb11e8e94f8e8942c90,0x4cc93047750a9b530,-1,-1,1,1,-1,-1,1],
[-0x13cce57b289aa9bbe88eac0800,0x201ff0b86c1b87972da998,-0x1f00aff9520692e2f2d8,-0x2da3d67120f4f4fc947d0,-0xe432fac434ceb506550,0xb7424be106b862bcb90,0xafca923e8aedc6b750,0x4c37a59ddf8fcdd30,-1,-1,1,1,-1,-1,1],
[-0x14bd9a1a2f7a584320a71c7c00,0x266d61f3ee240c8cf0d2dc,-0x288b8626888296ce5680,-0x2debbd557c05dcd2f0dd0,-0xde9a0e95c6b238d9010,0xc11bcb27798a9c7dd90,0xadf7ffebbeba959610,0x4bffd99e81e050d30,-1,-1,1,1,-1,-1,1],
[-0x1600f68bf9ffae9f7e6fd59f60,0x2c60a742180f8930fde7ac,-0x335fb26b2f66710f32d8,-0x2d3144f044ae359abd150,-0xd82a541f6f98a6723d0,0xc8e6dc6f763b6e0c390,0xabb978349cc1995c50,0x4c20574ff220a33b0,-1,-1,1,1,-1,-1,1],
[-0x17a46f4d2e279594bfba025d00,0x31e37c4559cefe3e4469c0,-0x3f21cea537991a5469f0,-0x2b7fc6681c489421e38d0,-0xd1a57966a8e5250d210,0xcea67a71cd872fc3b10,0xa91e698c2e3884b390,0x4c97f0ae4fc4be930,-1,-1,1,1,-1,-1,1],
[-0x19b2a3d7d767426e6a92dbd780,0x36e0bb1e937982ed535ef0,-0x4b7252479d045c7b3be0,-0x28e9af3e27104634c79d0,-0xcbb2f536f04ac76e750,0xd263248b549ec1ce490,0xa634dbb447e9912050,0x4d658b46af2662f30,-1,-1,1,1,-1,-1,1],
[-0x1c316719bf312b1202643e1300,0x3b44baa1ad79bd83ae62e8,-0x57eebd895fb1df1ba610,-0x2588690eee28b6f3e87d0,-0xc6db5fa1a7809b49210,0xd424a5d1ca0bc288690,0xa30b1c3e4c3bfe8910,0x4e87ed93984835130,-1,-1,1,1,-1,-1,1],
[-0x1f1fa5d3c21b07e78b28b613c0,0x3efd97f853e583d4912ec8,-0x6432be08acbef302e500,-0x217c121e8ac912f64f2d0,-0xc38586cb0fc8e31c350,0xd3ed4659e91e7264e10,0x9fb146c433b1ea32d0,0x4ffd8f9d043557630,-1,-1,1,1,-1,-1,1],
[-0x22735cd5faae6d5f5886b44b00,0x41fb65ab382874a58b0e30,-0x6fd93a4723ce1654cd10,-0x1ceb09b082d393e87b6d0,-0xc1f524bcc2c76305810,0xd1b65901575d62e4c10,0x9c3aa3852b19c1e690,0x51c4715e446d27130,-1,-1,1,1,-1,-1,1],
[-0x2617cf648d0a8ff7a863aeab80,0x44303a0a3c2a5ae95bb938,-0x7a7d3164259d2b0caec8,-0x1801532bbf1fdb5783dd0,-0xc24b1af60a22a903b50,0xcd6e180f176f0e36f90,0x98bed71116b197f350,0x53d9f9743fcac5f30,-1,-1,1,1,-1,-1,1],
[-0x29ec2182c4e895f3695dd67f00,0x459016ebea1a2bc37b0ad4,-0x83ba5c7a186759967b20,-0x12efd30b03bfc4581d5d0,-0xc4871872776c3923010,0xc6f6c2fd2cf57513b90,0x955addae497a9cc010,0x563ade9670581a130,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s110 : List (List ℤ) := [[-0x13a57fb4e010753ad2c2f48c00,-0x13dc3c65e33c5f22fa6c0,-0xe8ddfc16c18f867d0c0,-0x1d4a95994450f0a44f640,-0xd30b815bac315225940,0x6a5b6e0ac4d1fff3740,0xae86ac3d071dce2b40,0x53a4beae0b29419c0,-1,-1,1,1,-1,-1,1],
[-0x13c018f37ace8183619b7c0c00,0x5c114129f1795d048ab40,-0xdadfd1a9b11f73b9640,-0x226630ecdd603f5bc0440,-0xdd8a8bf2183cdafc0c0,0x7bbec4b6fbc55065640,0xb04f13dea436e8d9c0,0x5191be3d7e1a699c0,-1,-1,1,1,-1,-1,1],
[-0x13ee183710355b4c4ceee20c00,0xccdd8dd37b21256a8a0c0,-0xf892e1fc1e9586d9bc0,-0x26908530dfd7c3c965e40,-0xe349e8f2683c0e3de40,0x8c727e8152434714740,0xb10d0484b63dba0840,0x4fe4a7ade455899c0,-1,-1,1,1,-1,-1,1],
[-0x1439acc00978f07c3db18bbc00,0x13d3530086825c59f63d80,-0x13e081ab6b6c61a7d8c0,-0x29bb35fec40b03f6d2340,-0xe505a4ae7445eb32bc0,0x9bdafe0c3e1d9679a40,0xb0f17bf1d0d4bb66c0,0x4e9931011363da9c0,-1,-1,1,1,-1,-1,1],
[-0x14aebe16b9e33320676d1eec00,0x1abb454a4fca259b202de0,-0x1a6d97cb377418c06740,-0x2bdc4f39ed5e0fe944e40,-0xe390d19514a40713340,0xa995446bc0929b6df40,0xb0229aeb8fd1f14540,0x4dabfa1b16cbe39c0,-1,-1,1,1,-1,-1,1],
[-0x155ab492f023b6af45551e2400,0x216ed946449240317cdb90,-0x22e2e677adb787e7c4e0,-0x2cef2e7bb694c715f5e40,-0xdfc76095bef76270ec0,0xb56929f982b8052f640,0xaebdb1b5e7e178ebc0,0x4d1a6f718151161c0,-1,-1,1,1,-1,-1,1],
[-0x164bf7ee9174cc4be84b957400,0x27d7149bd2b8e5286095a8,-0x2cec5303fb06be9c5c00,-0x2cf530ca38fe2fd211640,-0xda822e6785b2c676040,0xbf3d414d2369910d740,0xacd942d9b486c52a40,0x4ce2a37223a1991c0,-1,-1,1,1,-1,-1,1],
[-0x17910f88e198b22e5440ff7b80,0x2ddd516ae4caf75e3443a8,-0x38300daa8595891c0960,-0x2bf6279a36c3486e196c0,-0xd48d2a6bdb669277140,0xc70c56ab6233f7511c0,0xaa86f6e1d2bacdd440,0x4d03212393e1eb840,-1,-1,1,1,-1,-1,1],
[-0x19375a05e268436532033a2800,0x336bb39ff4d11397761ae0,-0x444f9c9b44fcd80c52c0,-0x2a00981c90a0b9ac61240,-0xce9f7be57b59e252940,0xccdc7e3ed2b426f4340,0xa7d57bba176576db40,0x4d7aba81f18606dc0,-1,-1,1,1,-1,-1,1],
[-0x1b496198c2cdee240850eaaa00,0x386d9537d5393eb80dcdc0,-0x50e903f0ca99d2120300,-0x2729c7d7af52d24255e40,-0xc9558a3bd8ecf618ac0,0xd0b7a36cc3e2edbc440,0xa4d24a5b70f073bbc0,0x4e48551a50e7ab3c0,-1,-1,1,1,-1,-1,1],
[-0x1dcce4d6d1265a9e1482fc2000,0x3ccfe36b930603155dac90,-0x5d97f7f0e6f18910e040,-0x238d998d48fb33144a240,-0xc52ccd037740c376640,0xd2a58b9906c52a4cb40,0xa18b4d708331ebf040,0x4f6ab7673a097d5c0,-1,-1,1,1,-1,-1,1],
[-0x20c0bca595a01f19958f567700,0x408166bcd46bcdd37a2f10,-0x69f706fdd8c04ccc3080,-0x1f4e3d6ceac793db76640,-0xc28148838a9f995f2c0,0xd2a73eab3ff8a5c4540,0x9e10639e0ced251dc0,0x50e05970a5f69fac0,-1,-1,1,1,-1,-1,1],
[-0x241ad100be6e020fc84ec60000,0x4372efdb17055d3ff15e80,-0x75a0a89cf25b94a0c140,-0x1a93b793af2107e5e4240,-0xc18c9b714522be6fb40,0xd0b3c7a86f95b27a340,0x9a74b81a662777ad40,0x52a73b31e62e6f5c0,-1,-1,1,1,-1,-1,1],
[-0x27c64cac79bc544955ad2cba00,0x4597635a30c8111c8b9790,-0x80301ef7a20d7a1126a0,-0x158b3fd988ab2a9ff7040,-0xc26682993010f2850c0,0xccb63fb35addad6dc40,0x96cfec3f668fd285c0,0x54bcc347e18c0e3c0,-1,-1,1,1,-1,-1,1],
[-0x2ba2335abfc4bd35d448ef1000,0x46e39e3276e0edcc6f1bb8,-0x8942183bca10bddce680,-0x10667dec8a5a9b9748240,-0xc506b72ef371bc03040,0xc68d15c6832e7ffe340,0x933f0cc20337129a40,0x571da86a1219625c0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s111 : List (List ℤ) := [[-0x15586df043f6fe68eab6cea800,-0xef1c5f93633d20e08760,-0xfccd47ba462194c0060,-0x1d168abac4ad0c4d82020,-0xd0cae4ebe2df8af1aa0,0x677dcc581ca2a03baa0,0xadf3f693f1cab235a0,0x549b7af9201cedbe0,-1,-1,1,1,-1,-1,1],
[-0x156c71bdfadf961918efda6800,0x64f8f2be81e203b040ca0,-0xf7867b35a51e82c3b60,-0x222f108d54e487d53ec20,-0xda78a33c53cc7ce6fa0,0x792806d7e29c305b0a0,0xaf9e6b4708e644d8a0,0x52887a88930e15be0,-1,-1,1,1,-1,-1,1],
[-0x159584af40dd19c48886256800,0xd937b0562b0f5916c57a0,-0x11e4291da4cada3ebe60,-0x26425b733a99a9c8e7420,-0xdfa77d0135a681546a0,0x89fba51da25365f14a0,0xb043f590e3b4fbbba0,0x50db63f8f94935be0,-1,-1,1,1,-1,-1,1],
[-0x15ddc3ec25615f14ff26680000,0x14c77c6371af701c4be720,-0x16cbf3189a1a3c51c6e0,-0x2945e0f9edcd28937aa20,-0xe113b7b334534511ea0,0x996c34feaf5713406a0,0xb01384dc32b16ceea0,0x4f8fed4c285786be0,-1,-1,1,1,-1,-1,1],
[-0x16510031b59e61c0cfb1d1d800,0x1bd57743ad150d66a57a60,-0x1de4969c9780e48821e0,-0x2b33804fba871cad07a20,-0xdf8d09dcad613821aa0,0xa722daabdf03c59d6a0,0xaf31796e69f67f31a0,0x4ea2b6662bbf8fbe0,-1,-1,1,1,-1,-1,1],
[-0x16fc87d82dc04f283ba3d81400,0x22a6cc7ba5d5cf4bd1ed40,-0x26dc2f369ab014a91ec0,-0x2c0a54ef00d9aa5f49a20,-0xdbe93582cf941eeb5a0,0xb2f0da05eb4e063a8a0,0xadb9ab6d5c20b5e4a0,0x4e112bbc9644c23e0,-1,-1,1,1,-1,-1,1],
[-0x17eea7225f5c8e5398b377dc00,0x2924d038cb0014f25d7c50,-0x315ac9f6df83f7a87620,-0x2bcf5015aadc962362220,-0xd6f8c7a24ab51313aa0,0xbcc3c5a66363a8a48a0,0xabc1681b95aed973a0,0x4dd95fbd3895453e0,-1,-1,1,1,-1,-1,1],
[-0x1935ca3fe653d6edf4a5e04dc0,0x2f3942e7a0d1e9b4e4d990,-0x3d034cb8aea2b41ed940,-0x2a8d9c0940e92b4862da0,-0xd17de177f121dc6b020,0xc49b45efd59c4486e20,0xa9595ff6c82040f220,0x4df9dd6ea8d597a60,-1,-1,1,1,-1,-1,1],
[-0x1adf36718d1c42e7b7f126e600,0x34cec67aacea9aeb5b8960,-0x49748b2849a70d6bde60,-0x2856cc28045ddc925c820,-0xcc24f04dac978a6e6a0,0xca806a77de30f84aea0,0xa68f8063940f0199a0,0x4e7176cd0679b2fe0,-1,-1,1,1,-1,-1,1],
[-0x1cf55f62ce899f6bb58f316f00,0x39d14a097ac1658724ff20,-0x564a76ebe17d8d39fea0,-0x2542dcc779310681a6620,-0xc77f388427b436d59a0,0xce7e781dc6339225ea0,0xa370b392018448dea0,0x4f3f116565db575e0,-1,-1,1,1,-1,-1,1],
[-0x1f7df059df48e59dfbdd4c8200,0x3e2e65c01b8a0c7469f100,-0x631f5854839b2f1d59e0,-0x217005e0c69a3af212c20,-0xc3ff18918dabd9a92a0,0xd09d26205e3d3d2a0a0,0xa00a8145f5c525cfa0,0x506173b24efd297e0,-1,-1,1,1,-1,-1,1],
[-0x2277b194d9e3b64774d657a980,0x41d5a11784b028b3135a80,-0x6f8cfcfbeab48805f520,-0x1d02638b57197dc1c4520,-0xc1f5e8adc1ac175bda0,0xd0dc3c85c04ccfee1a0,0x9c6c8b2ef5d60671a0,0x51d715bbbaea4bce0,-1,-1,1,1,-1,-1,1],
[-0x25d87b54ad5ad7b9d01c4b3200,0x44b89d4f30120419d4a520,-0x7b2dc9b41f9c633e27e0,-0x182377462023da2f58a20,-0xc1935be46f6af161ea0,0xcf308627a44cda602a0,0x98a9df7a84f32dcda0,0x539df77cfb221b7e0,-1,-1,1,1,-1,-1,1],
[-0x298b666e6083be52b302fc3700,0x46cb1e206123cfb5ae6ec0,-0x859d9d2dd6f0ceaded00,-0x1301850ff9bcb89f1bc20,-0xc2e64745565c41c17a0,0xcb8208b6f2b99056ea0,0x94da1c4c6e3c6762a0,0x55b37f92f67fba5e0,-1,-1,1,1,-1,-1,1],
[-0x2d6f5dad22bff8540babdc3a00,0x4802eaa3722406b8536530,-0x8e7a70ba783d901bcba0,-0xdcecf4f6e435c76f9220,-0xc5deb3eb3109ea16ea0,0xc5ab750940deae75ca0,0x911a5ec848d23cafa0,0x581464b5270d0e7e0,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s112 : List (List ℤ) := [[-0x171ca54397af825011ce8b3000,-0x9e3d2edf2187be8bc300,-0x112cb32a9cac7330ab00,-0x1cc0c76e9de2d96df2100,-0xcf24b2940a78a3d1d00,0x63fe8e57b7afa114500,0xad76fce18036c3a500,0x55a5d5db0d0cf9f00,-1,-1,1,1,-1,-1,1],
[-0x1729e4198413be884e13b93000,0x6dad7e5ff9ee36cd4d500,-0x116572979e4c3be42500,-0x21d10223840a52e1fc900,-0xd80197640ec25628700,0x75ee51ab99e506a4900,0xaf01858980a7ad3300,0x5392d56a7ffe21f00,-1,-1,1,1,-1,-1,1],
[-0x174e07101640c1eb90d1913000,0xe5065618ccf4aa646af00,-0x14604cfe7712b24adf00,-0x25c98208bb0a905ec3100,-0xdca1afdaa6ee3573100,0x86e21c8d63a1f954d00,0xaf8cb05a939128c100,0x51e5bedae63941f00,-1,-1,1,1,-1,-1,1],
[-0x17930d7d86ea8b653020adf000,0x15ad62ed768c4508fb7800,-0x19d4494a5d7b2aecb100,-0x28a383e76cbaf2d00f100,-0xddc0791962a3c108300,0x965c3c3557f817af100,0xaf455e678645e8bf00,0x509a482e154792f00,-1,-1,1,1,-1,-1,1],
[-0x1804a6dc43abb397167408b000,0x1cdbeb4f9a6339e5dbd080,-0x2171cc7497dd5133a300,-0x2a5ca9778c50c81db1100,-0xdc2981ca93ddf92d500,0xa4119e6971c0c972500,0xae4e2f75a525b65d00,0x4fad114818af9bf00,-1,-1,1,1,-1,-1,1],
[-0x18affea409d666c920c33c9000,0x23c5ac2c3c846c103b31c0,-0x2ae2fc1d5b28d0fd0d00,-0x2af7b5ec01fab0bdb1900,-0xd8abc1fde0f96cc9b00,0xafdca9f53ef99872d00,0xacc1838ca0bd7b1300,0x4f1b869e8334ce700,-1,-1,1,1,-1,-1,1],
[-0x19a33ea12c132b75da0cd9d000,0x2a545d9592c787662a31e0,-0x35cc725547b379d55700,-0x2a7d13cc8791c87d09900,-0xd40f084894f39e7a100,0xb9b1b866a64a9138d00,0xaab372a8b68754e900,0x4ee3ba9f258551700,-1,-1,1,1,-1,-1,1],
[-0x1aecb2f2cc217bd9fe7d0ede00,0x30723b6106ab8186d09e60,-0x41ce2ffc70c0d5970d80,-0x28fb271d9ea7fa2e96a80,-0xcf0b60e20f57a980680,0xc1952362422ec8f1c80,0xa833b53a6c88fa3280,0x4f04385095c5a3d80,-1,-1,1,1,-1,-1,1],
[-0x1c9984de99c511fbf72d9d2000,0x360a7a3a917a9ea938e480,-0x4e84bb1bdb6a2c25ff00,-0x26866ed7083ae5effed00,-0xca425b74b5540f0a900,0xc792d7e1fd372648100,0xa54f781f2f0eb17100,0x4f7bd1aef369bf300,-1,-1,1,1,-1,-1,1],
[-0x1eb4114c350c1e9f6d35976800,0x3b09b26e95bb6b85f63f00,-0x5b8a569e618dedff1700,-0x233978a92652c1b437f00,-0xc63a145bc575944ad00,0xcbb761b09adf8ab4f00,0xa21316be1fc1221100,0x50496c4752cb63900,-1,-1,1,1,-1,-1,1],
[-0x2141f248ce394765f83bb40000,0x3f5e3a6299177d460f20c0,-0x687840cde56d7f55ab00,-0x1f34aa11afd49bc367500,-0xc359e6066f8319dd500,0xce0a6174d86e79e1100,0x9e8bb5f4655442b500,0x516bce943bed35b00,-1,-1,1,1,-1,-1,1],
[-0x2441e3a8ce3c3b09a72f6e3c00,0x42f86ab541e0c8699553c0,-0x74e7e5f9c2a05d76ee00,-0x1a9de1c01ecf66dfcd000,-0xc1e8a73891f654f5600,0xce8a5f9ed1575ca7400,0x9ac8ba7c4b0da9c200,0x52e1709da7da58000,-1,-1,1,1,-1,-1,1],
[-0x27a9b40757ddcec68df40e8000,0x45cac5fdfb5e5f98554400,-0x8073f4ab6903982c3f00,-0x159ff44a418b37bf6f500,-0xc20c5ae17e8d52cd900,0xcd29ee8a52977d4d900,0x96dd157a7f6084e100,0x54a8525ee81227b00,-1,-1,1,1,-1,-1,1],
[-0x2b6471bb63e1a1240485d02800,0x47c9fe24a4096b4f05edc0,-0x8ab940ce0e4c98d50700,-0x106a073156a21b8a3a700,-0xc3cb36412770aed5900,0xc9ce0e28c885da88b00,0x92e061dcc0dd7c2900,0x56bdda74e36fc6900,-1,-1,1,1,-1,-1,1],
[-0x2f50f6cc20ca0e9d24ff358000,0x48ecd149a8e32b5b62e6a0,-0x9357632e62e630f0db00,-0xb2ecd381c69ef0c48500,-0xc70de214166a6418d00,0xc44dc385728deedd900,0x8eefcd3548b4c5a500,0x591ebf9713fd1ab00,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s113 : List (List ℤ) := [[-0x18ef10ae1f154a0e7d6a50a000,-0x4bb6d7511a3af901a700,-0x12a93706a34053470f00,-0x1c4a6972b4364aa2af500,-0xce2f3d42b7a515c4900,0x5fe6c3d5538d636d900,0xad12f631beed318100,0x56c371291807b6b00,-1,-1,1,1,-1,-1,1],
[-0x18f56720b74ce9d99e6926a000,0x761e9be6862042aad8900,-0x136f8e012f740a06f300,-0x214d5d34fe39ce94ac500,-0xd63b6ebec20fc321500,0x72197ea5c07de95e100,0xae7b9b592ab6621500,0x54b070b88af8deb00,-1,-1,1,1,-1,-1,1],
[-0x19149cdf0c1f7d3f592bdea000,0xf0334263d9bf82b80ed00,-0x16f6c92b6480a2fbf700,-0x2527a58d3e1eadefec500,-0xda4dbb44b17c1116900,0x832c8fef540b4430100,0xaeea6f3bf7bd926900,0x53035a28f133feb00,-1,-1,1,1,-1,-1,1],
[-0x195688175cafa1d9e4979a6000,0x1683573091602ff9152f00,-0x1cf18426d07462845900,-0x27d6350c60e3e560ba500,-0xdb1fe9d3217a08cfd00,0x92b0987d528f8b34900,0xae8a4495102d914d00,0x51b7e37c20424fb00,-1,-1,1,1,-1,-1,1],
[-0x19c6ad1c0a1fcd868106302000,0x1dccb91b6b540f82c3ca00,-0x250c215b271d09f9b500,-0x295a58ed4b2dd1ca66500,-0xd978a7ff9a832917900,0xa065f6232dbfaa82900,0xad7bfaa998ab0a6100,0x50caac9623aa58b00,-1,-1,1,1,-1,-1,1],
[-0x1a720c5f2bc3ba39f2db6b8000,0x24c968f5f0438a2fd1e480,-0x2eed3a8681ed9a529680,-0x29ba6023a85fa9244bd00,-0xd61f9ab486a3b125d00,0xac2fe9fb0acc533e100,0xabd879631fb34d3500,0x503921ec8e2f8b300,-1,-1,1,1,-1,-1,1],
[-0x1b66a716b12bd8ba954928c000,0x2b6397259e866f02251840,-0x3a3660ba97cb6ee15600,-0x29020e39e5e78f2acad00,-0xd1d3746312432a94500,0xb6095b798effeda9100,0xa9b2a37793bbcd6d00,0x500155ed30800e300,-1,-1,1,1,-1,-1,1],
[-0x1cb2a56c5c391d893fc21ba600,0x31860f05b1a61755e79ec0,-0x4685192bd969a9e8f700,-0x2742dcfec304ad93e7680,-0xcd41f5615a881af3880,0xbdfb2aa99e51aa92880,0xa719394a4f50a09c80,0x5021d39ea0c060980,-1,-1,1,1,-1,-1,1],
[-0x1e631322a51e5451ff43c35000,0x371cab99106c4930855a00,-0x537404375ed9ecc0bb00,-0x24941002dd4eb77744100,-0xc901bb2d4ad2c57b500,0xc41403e2b765d1b7500,0xa418a7318a703e8d00,0x50996cfcfe647bf00,-1,-1,1,1,-1,-1,1],
[-0x2082373b27557f3c9261943800,0x3c14c14728841e116b3100,-0x609c1c0492f9553f1e00,-0x21129ce6a2463f992ab00,-0xc58dc34c8acae552300,0xc861a74c98736aa8f00,0xa0bcb9cb8062c8a300,0x516707955dc620500,-1,-1,1,1,-1,-1,1],
[-0x23159db9b2ae6b417c77adb000,0x405d769c1ad5bf36f23780,-0x6d95f8278960ba24f100,-0x1ce0eb790e35494858900,-0xc3428681de7c48e6500,0xcaeb9682d8875dce500,0x9d12330e994b1d1500,0x528969e246e7f2700,-1,-1,1,1,-1,-1,1],
[-0x261bfb544c3b95543edce21c00,0x43e806049bc5c849e01880,-0x79fb03a8eb7f20414700,-0x182670a7a0a77b7e41400,-0xc25c911059fe36d3000,0xcbaf1aab209d2b12400,0x99283abfe6affaa800,0x53ff0bebb2d514c00,-1,-1,1,1,-1,-1,1],
[-0x298b1c0a701ca05bb312b43000,0x46a7e27dea812161e63b00,-0x856692d869856206e900,-0x130f273feec15df17c900,-0xc2f87cc4ca2184cdd00,0xca9c9550b00553d3d00,0x9511a4fb423b79a500,0x55c5edacf30ce4700,-1,-1,1,1,-1,-1,1],
[-0x2d4e0bf5d742a50d02af0bf800,0x4892b932427e2155891880,-0x8f76c64e9bca034c0580,-0xdcae9833bbe07ca13b00,-0xc514317db3a14916300,0xc7960e57d79195ac700,0x90e609785def1ebb00,0x57db75c2ee6a83500,-1,-1,1,1,-1,-1,1],
[-0x31439d18eab5750c9a993f3000,0x49a049fa2a5bc947d93cc0,-0x97cd2883414c2aecd000,-0x88cae8c7fdaa7a761900,-0xc89150ea4a520ee2900,0xc26ef15c16ff139fd00,0x8cc2a638150acc8100,0x5a3c5ae51ef7d7700,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s114 : List (List ℤ) := [[-0x1acbeb8f4bd030e1a07d90c000,0x7e7656e1c38b4f62400,-0x143d76dcdd1231f3fc00,-0x1bb53a55570783dabf400,-0xcdfe11bfbe4b691a400,0x5b4005457e16ae1c400,0xaccb52cf666111c400,0x57f3e3ba304e60c00,-1,-1,1,1,-1,-1,1],
[-0x1acb4230ce4f8afde87568c000,0x7e3c3f4a42d250f7c8400,-0x159082d1020943eda400,-0x20a627f8e0009c43b9400,-0xd5395bc99307f32ec00,0x6db1cd28c99e0f25400,0xae10211c6809649c00,0x55e0e349a33f88c00,-1,-1,1,1,-1,-1,1],
[-0x1ae592eb7d1e9a8ffa4d48c000,0xfaa89d9348f0210b6ac00,-0x19a02890aa9cfa1dcc00,-0x245f2111448405a007400,-0xd8bdfe7cd15f8411400,0x7ee1eec1173be238400,0xae60aab719b524f400,0x5433ccba097aa8c00,-1,-1,1,1,-1,-1,1],
[-0x1b24800e927bda6d05ba0fc000,0x1747b2c1da6b4edd17f000,-0x201b06ec691def333c00,-0x26e0b61fae7fe1faf7400,-0xd9433025be804bb0c00,0x8e6ef29cbe5863ec400,0xade5b40282673dfc00,0x52e8560d3888f9c00,-1,-1,1,1,-1,-1,1],
[-0x1b9359a6d6a4776ae3dbaec000,0x1ea604217e1de83e186a00,-0x28a9ecba058d2af28400,-0x282fc2eb1181687f71400,-0xd78a16618bb9c196400,0x9c244d14f8e2ae9e400,0xacbe5bc39f093dc400,0x51fb1f273bf102c00,-1,-1,1,1,-1,-1,1],
[-0x1c3eede73c066bffa587e04000,0x25b0021b88d0f2edb8f700,-0x32f056b1634d67574600,-0x285600b35531c91d14c00,-0xd4528b2b9ddaed73400,0xa7edd0f64668c16fc00,0xab0211c5dc08d9f400,0x5169947da67635400,-1,-1,1,1,-1,-1,1],
[-0x1d35105864c4541ed192314000,0x2c5068dc8c7e9e462a9980,-0x3e8d3af2b8908c457800,-0x276266b52722849eb3c00,-0xd051d78eee9dd69ac00,0xb1ccba8e71ff831ac00,0xa8c28378d8d6dbcc00,0x5131c87e48c6b8400,-1,-1,1,1,-1,-1,1],
[-0x1e83c26846eea68c76b64f9800,0x3272a657a381904802b900,-0x4b1c0f9b04285b835280,-0x25695bfedc30a0e1df580,-0xcc2b48b3e99c02dfb80,0xb9ce4572e672de2f380,0xa60d7932c485b81f80,0x5152462fb9070aa80,-1,-1,1,1,-1,-1,1],
[-0x2037f1f8ec8cd9edfb72418000,0x38034e60eadccbe965b600,-0x5835f9cbae6146b4a000,-0x2284bd96c9c620df3a000,-0xc86a84032647ed54000,0xc003bf51fc36144e000,0xa2ee9ec2a2c6180000,0x51c9df8e16ab26000,-1,-1,1,1,-1,-1,1],
[-0x225bd230d9b254df83dfb22000,0x3cf0831d7a63e2a0914a00,-0x6573128a418e69102200,-0x1ed3bbf37f41283343a00,-0xc57f7f1560675d62a00,0xc47c0a21ec8c65f5200,0x9f7131fdc87f96ca00,0x52977a26760cca600,-1,-1,1,1,-1,-1,1],
[-0x24f4e55e1ef9ac21ab17cb0000,0x412a4bc13dec421c302b00,-0x726baedd26ed9e87c000,-0x1a7a92c647c831d753800,-0xc3bc0029108a86c0800,0xc73e800015622c71800,0x9ba191f3df43fa4800,0x53b9dc735f2e9c800,-1,-1,1,1,-1,-1,1],
[-0x2801df724f60a49f081e843000,0x44a2d39312b06f1be06a00,-0x7eb9988a548ab21c3500,-0x15a21e185cd2c1ba74300,-0xc3528bd605fbdaae700,0xc8472b13394e8389f00,0x978ea974bedb299f00,0x552f7e7ccb1bbed00,-1,-1,1,1,-1,-1,1],
[-0x2b7891c795b993316279300000,0x474e8b2f8c0dfe5b560400,-0x89f924dcd8c89d14f000,-0x10774fbb31adf8e9d5800,-0xc456a4b763a47307800,0xc78443c36735a077800,0x934b2f936c2627b800,0x56f6603e0b538e800,-1,-1,1,1,-1,-1,1],
[-0x2f440f371803bd29fc5127a000,0x49242602c2c71c82831d00,-0x93ca16d63037d0d4dc00,-0xb2a880c404473f888a00,-0xc6be41c46160ff96a00,0xc4d4e79a3503f3bf200,0x8eeeb8d18c9755da00,0x590be85406b12d600,-1,-1,1,1,-1,-1,1],
[-0x33432afabd672cef38e156c000,0x4a1c6df191f0760d2f5c80,-0x9bd03a3052608504c400,-0x5eed50cbf70db563a800,-0xca64601033431e2e800,0xc008fb1df8fa3380800,0x8a96939e9d7e432800,0x5b6ccd76373e81800,-1,-1,1,1,-1,-1,1]]

private def poly_root0s0s0s1 : Planes := [poly_root0s0s0s10,poly_root0s0s0s11,poly_root0s0s0s12,poly_root0s0s0s13,poly_root0s0s0s14,poly_root0s0s0s15,poly_root0s0s0s16,poly_root0s0s0s17,poly_root0s0s0s18,poly_root0s0s0s19,poly_root0s0s0s110,poly_root0s0s0s111,poly_root0s0s0s112,poly_root0s0s0s113,poly_root0s0s0s114].map (fun p => p.map (fun row => recoverRow (poly_root0s0s0s1Scales.zipWith (· * ·) row)))

private theorem p_root0s0s0s1 : (bisectPair rootPolyDegree poly_root0s0s0 .x).2 = poly_root0s0s0s1 := by
  decide +kernel

private def t_root0s0s0s1s0 : SignTree := .polynomial

private theorem c_root0s0s0s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0s1 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x).2 .y).1 t_root0s0s0s1s0 = true := by
  decide +kernel

private def t_root0s0s0s1s1 : SignTree := .polynomial

private theorem c_root0s0s0s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0s1 .y).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x).2 .y).2 t_root0s0s0s1s1 = true := by
  decide +kernel

private theorem c_root0s0s0s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s0s0s1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x).2 t_root0s0s0s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s0s0s1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x).2 .y t_root0s0s0s1s0 t_root0s0s0s1s1 c_root0s0s0s1s0 c_root0s0s0s1s1

private theorem c_root0s0s0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0 .x).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x).2 t_root0s0s0s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s0s0s1) p_root0s0s0s1 rfl).trans c_root0s0s0s1s

private theorem c_root0s0s0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s0s0 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 t_root0s0s0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s0s0 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 .x t_root0s0s0s0 t_root0s0s0s1 c_root0s0s0s0 c_root0s0s0s1

private theorem c_root0s0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).1 t_root0s0s0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s0s0) p_root0s0s0 rfl).trans c_root0s0s0s

private def t_root0s0s1 : SignTree := .polynomial

private theorem c_root0s0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z).2 t_root0s0s1 = true := by
  decide +kernel

private theorem c_root0s0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s0 (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 t_root0s0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s0 (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 .z t_root0s0s0 t_root0s0s1 c_root0s0s0 c_root0s0s1

private theorem c_root0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).1 t_root0s0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s0) p_root0s0 rfl).trans c_root0s0s

private def t_root0s1 : SignTree := .polynomial

private theorem c_root0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0 .y).2 (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y).2 t_root0s1 = true := by
  decide +kernel

private theorem c_root0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 t_root0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 .y t_root0s0 t_root0s1 c_root0s0 c_root0s1

private theorem c_root0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 t_root0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0) p_root0 rfl).trans c_root0s

private def t_root1 : SignTree := .polynomial

private theorem c_root1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).2 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).2 t_root1 = true := by
  decide +kernel

private theorem c_root : checkIntegerTree rootPolyDegree rootGramDegree (FastOuterSupport.toPlanes poly) (FastOuterSupport.toPlanes gram) subtree = true := by
  exact integer_split rootPolyDegree rootGramDegree (FastOuterSupport.toPlanes poly) (FastOuterSupport.toPlanes gram) .x t_root0 t_root1 c_root0 c_root1

private theorem checkpoint_valid : checkPairTree rootPolyDegree rootGramDegree box
    (FastOuterSupport.toPlanes poly) (FastOuterSupport.toPlanes gram) subtree = true := by
  rw [checkPairTree_eq_integer _ _ _ _ _ _ order_leaves]
  exact c_root

end Checkpoint

open Checkpoint in
theorem checked : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x true) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y true) .z true)
    (.split .x
  (.split .y
    (.split .z
      (.split .x
        (.polynomial)
        (.split .y
          (.polynomial)
          (.polynomial)))
      (.polynomial))
    (.polynomial))
  (.polynomial)) = true :=
  (checkTransposeTree_eq FastOuterSupport.outerSplit outer_models _ _ _ _ _ _).symm.trans <|
    (checkPairTree_eq _ _ _ _ _ _).symm.trans <|
      (show checkPairTree rootPolyDegree rootGramDegree (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x true) .y true) .z true) (listTensor rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y true) .z true))
          (listTensor rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y true) .z true)) subtree =
        checkPairTree rootPolyDegree rootGramDegree box (FastOuterSupport.toPlanes poly)
          (FastOuterSupport.toPlanes gram) subtree by
        rw [box_eq_prefix, poly_eq_prefix, gram_eq_prefix]).trans checkpoint_valid

end FourDimBranch_root_xR_yR_zR

theorem solution : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x true) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y true) .z true)
    (.split .x
  (.split .y
    (.split .z
      (.split .x
        (.polynomial)
        (.split .y
          (.polynomial)
          (.polynomial)))
      (.polynomial))
    (.polynomial))
  (.polynomial)) = true := FourDimBranch_root_xR_yR_zR.checked

#print axioms solution
