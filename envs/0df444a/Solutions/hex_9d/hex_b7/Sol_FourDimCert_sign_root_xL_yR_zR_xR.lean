-- Prove2me | solution 1 for FourDimCert.sign_root_xL_yR_zR_xR
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:43:45.875154+00:00
-- url     : https://prove2.me/submissions/abd35be3-e872-4834-935f-4941cefab958

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
import Theorems.hex_fe.hex_38.Thm_Kissing4Box_root_xL_yR_zR_xR_group01
import Theorems.hex_36.hex_06.Thm_Kissing4Box_root_xL_yR_zR_xR_group02
import Theorems.hex_f8.hex_29.Thm_Kissing4Box_root_xL_yR_zR_xR_group03
import Theorems.hex_b3.hex_90.Thm_Kissing4Box_root_xL_yR_zR_xR_group04
import Theorems.hex_5c.hex_9b.Thm_Kissing4Box_root_xL_yR_zR_xR_group05
import Theorems.hex_70.hex_41.Thm_Kissing4Box_root_xL_yR_zR_xR_group06
import Theorems.hex_90.hex_2c.Thm_Kissing4Box_root_xL_yR_zR_xR_group07
import Theorems.hex_33.hex_5f.Thm_Kissing4Box_root_xL_yR_zR_xR_group08
import Theorems.hex_bf.hex_76.Thm_Kissing4Box_root_xL_yR_zR_xR_group09
import Theorems.hex_ee.hex_a2.Thm_Kissing4Box_root_xL_yR_zR_xR_group10
import Theorems.hex_d7.hex_ea.Thm_Kissing4Box_root_xL_yR_zR_xR_group11
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset

namespace FourDimBranch_root_xL_yR_zR_xR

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

theorem bothSplits_left (n : ℕ) (a : Tensor) : (bothSplits n a).1 = outerSplit n false a := by
  simp only [bothSplits, outerSplit, Bool.false_eq_true, ↓reduceIte, bothDiagonals_left]

theorem bothSplits_right (n : ℕ) (a : Tensor) : (bothSplits n a).2 = outerSplit n true a := by
  have h := bothDiagonals_right (n + 1) a []
  rw [List.append_nil] at h
  simp only [bothSplits, outerSplit, ↓reduceIte, h]

end FastOuterSupport

namespace CheckCore

theorem bisectPair_left (d : Degrees) (a : Planes) (axis : Axis) :
    (bisectPair d a axis).1 = bisectTranspose FastOuterSupport.outerSplit d a axis false := by
  cases axis <;> simp only [bisectPair, bisectTranspose, FastOuterSupport.bothSplits_left]

theorem bisectPair_right (d : Degrees) (a : Planes) (axis : Axis) :
    (bisectPair d a axis).2 = bisectTranspose FastOuterSupport.outerSplit d a axis true := by
  cases axis <;> simp only [bisectPair, bisectTranspose, FastOuterSupport.bothSplits_right]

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

/- Materialized from certTree at root_xL_yR_zR_xR. The checkpoint's state equality
must follow from the checked prefix bisections. This file supplies literals only. -/
private theorem box_eq_prefix : (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z true) .x true) = box := by
  norm_num [Bernstein.Box.half, Bernstein.Interval.half, FourDimCert.rootBox, box]

private theorem poly_eq_calculated :
    listTensor rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true) .x true) = calculatedPoly := by
  simp only [calculatedPoly, ← bisectTranspose_eq FastOuterSupport.outerSplit outer_models]

private theorem gram_eq_calculated :
    listTensor rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true) .x true) = calculatedGram := by
  simp only [calculatedGram, ← bisectTranspose_eq FastOuterSupport.outerSplit outer_models]

private theorem poly_eq_prefix :
    listTensor rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true) .x true) = FastOuterSupport.toPlanes poly :=
  poly_eq_calculated.trans (by decide +kernel)

private theorem gram_eq_prefix :
    listTensor rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true) .x true) = FastOuterSupport.toPlanes gram :=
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
private theorem p_root0 : (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 = poly_root0 :=
  Kissing4Box_root_xL_yR_zR_xR.group01.1

private theorem g_root0 : (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 = gram_root0 :=
  Kissing4Box_root_xL_yR_zR_xR.group01.2.1

private theorem p_root0s0 : (bisectPair rootPolyDegree poly_root0 .y).1 = poly_root0s0 :=
  Kissing4Box_root_xL_yR_zR_xR.group01.2.2.1

private theorem c_root0s0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).1 t_root0s0s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group01.2.2.2

private theorem c_root0s0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0 .z).2 (bisectPair rootGramDegree (bisectPair rootGramDegree gram_root0 .y).1 .z).2 t_root0s0s1 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group02.1

private theorem c_root0s0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s0 (bisectPair rootGramDegree gram_root0 .y).1 t_root0s0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s0 (bisectPair rootGramDegree gram_root0 .y).1 .z t_root0s0s0 t_root0s0s1 c_root0s0s0 c_root0s0s1

private theorem c_root0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0 .y).1 (bisectPair rootGramDegree gram_root0 .y).1 t_root0s0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s0) p_root0s0 rfl).trans c_root0s0s

private theorem p_root0s1 : (bisectPair rootPolyDegree poly_root0 .y).2 = poly_root0s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group02.2.1

private theorem g_root0s1 : (bisectPair rootGramDegree gram_root0 .y).2 = gram_root0s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group02.2.2.1

private theorem c_root0s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1 .z).1 (bisectPair rootGramDegree gram_root0s1 .z).1 t_root0s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group02.2.2.2

private theorem p_root0s1s1 : (bisectPair rootPolyDegree poly_root0s1 .z).2 = poly_root0s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group03.1

private theorem g_root0s1s1 : (bisectPair rootGramDegree gram_root0s1 .z).2 = gram_root0s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group03.2.1

private theorem c_root0s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1 .y).1 t_root0s1s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group03.2.2.1

private theorem p_root0s1s1s1 : (bisectPair rootPolyDegree poly_root0s1s1 .y).2 = poly_root0s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group03.2.2.2

private theorem g_root0s1s1s1 : (bisectPair rootGramDegree gram_root0s1s1 .y).2 = gram_root0s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group04.1

private theorem c_root0s1s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1 .z).1 t_root0s1s1s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group04.2.1

private theorem p_root0s1s1s1s1 : (bisectPair rootPolyDegree poly_root0s1s1s1 .z).2 = poly_root0s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group04.2.2.1

private theorem g_root0s1s1s1s1 : (bisectPair rootGramDegree gram_root0s1s1s1 .z).2 = gram_root0s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group04.2.2.2

private theorem p_root0s1s1s1s1s0 : (bisectPair rootPolyDegree poly_root0s1s1s1s1 .x).1 = poly_root0s1s1s1s1s0 :=
  Kissing4Box_root_xL_yR_zR_xR.group05.1

private theorem g_root0s1s1s1s1s0 : (bisectPair rootGramDegree gram_root0s1s1s1s1 .x).1 = gram_root0s1s1s1s1s0 :=
  Kissing4Box_root_xL_yR_zR_xR.group05.2.1

private theorem c_root0s1s1s1s1s0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0 .y).1 t_root0s1s1s1s1s0s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group05.2.2.1

private theorem p_root0s1s1s1s1s0s1 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0 .y).2 = poly_root0s1s1s1s1s0s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group05.2.2.2

private theorem g_root0s1s1s1s1s0s1 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0 .y).2 = gram_root0s1s1s1s1s0s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group06.1

private theorem c_root0s1s1s1s1s0s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1 .z).1 t_root0s1s1s1s1s0s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group06.2.1

private theorem p_root0s1s1s1s1s0s1s1 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1 .z).2 = poly_root0s1s1s1s1s0s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group06.2.2.1

private theorem g_root0s1s1s1s1s0s1s1 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1 .z).2 = gram_root0s1s1s1s1s0s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group06.2.2.2

private theorem c_root0s1s1s1s1s0s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).1 t_root0s1s1s1s1s0s1s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group07.1

private theorem p_root0s1s1s1s1s0s1s1s1 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1 .y).2 = poly_root0s1s1s1s1s0s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group07.2.1

private theorem g_root0s1s1s1s1s0s1s1s1 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).2 = gram_root0s1s1s1s1s0s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group07.2.2.1

private theorem c_root0s1s1s1s1s0s1s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).1 t_root0s1s1s1s1s0s1s1s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group07.2.2.2

private theorem p_root0s1s1s1s1s0s1s1s1s1 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1 .z).2 = poly_root0s1s1s1s1s0s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group08.1

private theorem g_root0s1s1s1s1s0s1s1s1s1 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).2 = gram_root0s1s1s1s1s0s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group08.2.1

private theorem c_root0s1s1s1s1s0s1s1s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1 .y).1 t_root0s1s1s1s1s0s1s1s1s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group08.2.2.1

private theorem p_root0s1s1s1s1s0s1s1s1s1s1 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).2 = poly_root0s1s1s1s1s0s1s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group08.2.2.2

private theorem g_root0s1s1s1s1s0s1s1s1s1s1 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1 .y).2 = gram_root0s1s1s1s1s0s1s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group09.1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1 .x).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1 .x).1 t_root0s1s1s1s1s0s1s1s1s1s1s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group09.2.1

private theorem p_root0s1s1s1s1s0s1s1s1s1s1s1 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1 .x).2 = poly_root0s1s1s1s1s0s1s1s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group09.2.2.1

private theorem g_root0s1s1s1s1s0s1s1s1s1s1s1 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1 .x).2 = gram_root0s1s1s1s1s0s1s1s1s1s1s1 :=
  Kissing4Box_root_xL_yR_zR_xR.group09.2.2.2

private theorem p_root0s1s1s1s1s0s1s1s1s1s1s1s0 : (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 .x).1 = poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 :=
  Kissing4Box_root_xL_yR_zR_xR.group10.1

private theorem g_root0s1s1s1s1s0s1s1s1s1s1s1s0 : (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1 .x).1 = gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 :=
  Kissing4Box_root_xL_yR_zR_xR.group10.2.1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1s0s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).1 t_root0s1s1s1s1s0s1s1s1s1s1s1s0s0 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group10.2.2.1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1s0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z).2 t_root0s1s1s1s1s0s1s1s1s1s1s1s0s1 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group10.2.2.2

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1s0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 t_root0s1s1s1s1s0s1s1s1s1s1s1s0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1s0 gram_root0s1s1s1s1s0s1s1s1s1s1s1s0 .z t_root0s1s1s1s1s0s1s1s1s1s1s1s0s0 t_root0s1s1s1s1s0s1s1s1s1s1s1s0s1 c_root0s1s1s1s1s0s1s1s1s1s1s1s0s0 c_root0s1s1s1s1s0s1s1s1s1s1s1s0s1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 .x).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1 .x).1 t_root0s1s1s1s1s0s1s1s1s1s1s1s0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1s1s1s1s1s1s0) p_root0s1s1s1s1s0s1s1s1s1s1s1s0 g_root0s1s1s1s1s0s1s1s1s1s1s1s0).trans c_root0s1s1s1s1s0s1s1s1s1s1s1s0s

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1s1 .x).2 t_root0s1s1s1s1s0s1s1s1s1s1s1s1 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group11.1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 gram_root0s1s1s1s1s0s1s1s1s1s1s1 t_root0s1s1s1s1s0s1s1s1s1s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1s1s1 gram_root0s1s1s1s1s0s1s1s1s1s1s1 .x t_root0s1s1s1s1s0s1s1s1s1s1s1s0 t_root0s1s1s1s1s0s1s1s1s1s1s1s1 c_root0s1s1s1s1s0s1s1s1s1s1s1s0 c_root0s1s1s1s1s0s1s1s1s1s1s1s1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1s1 .x).2 t_root0s1s1s1s1s0s1s1s1s1s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1s1s1s1s1s1) p_root0s1s1s1s1s0s1s1s1s1s1s1 g_root0s1s1s1s1s0s1s1s1s1s1s1).trans c_root0s1s1s1s1s0s1s1s1s1s1s1s

private theorem c_root0s1s1s1s1s0s1s1s1s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1s1 gram_root0s1s1s1s1s0s1s1s1s1s1 t_root0s1s1s1s1s0s1s1s1s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1s1 gram_root0s1s1s1s1s0s1s1s1s1s1 .x t_root0s1s1s1s1s0s1s1s1s1s1s0 t_root0s1s1s1s1s0s1s1s1s1s1s1 c_root0s1s1s1s1s0s1s1s1s1s1s0 c_root0s1s1s1s1s0s1s1s1s1s1s1

private theorem c_root0s1s1s1s1s0s1s1s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1s1 .y).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1s1 .y).2 t_root0s1s1s1s1s0s1s1s1s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1s1s1s1s1) p_root0s1s1s1s1s0s1s1s1s1s1 g_root0s1s1s1s1s0s1s1s1s1s1).trans c_root0s1s1s1s1s0s1s1s1s1s1s

private theorem c_root0s1s1s1s1s0s1s1s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1 gram_root0s1s1s1s1s0s1s1s1s1 t_root0s1s1s1s1s0s1s1s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1s1 gram_root0s1s1s1s1s0s1s1s1s1 .y t_root0s1s1s1s1s0s1s1s1s1s0 t_root0s1s1s1s1s0s1s1s1s1s1 c_root0s1s1s1s1s0s1s1s1s1s0 c_root0s1s1s1s1s0s1s1s1s1s1

private theorem c_root0s1s1s1s1s0s1s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1s1 .z).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1s1 .z).2 t_root0s1s1s1s1s0s1s1s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1s1s1s1) p_root0s1s1s1s1s0s1s1s1s1 g_root0s1s1s1s1s0s1s1s1s1).trans c_root0s1s1s1s1s0s1s1s1s1s

private theorem c_root0s1s1s1s1s0s1s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1 gram_root0s1s1s1s1s0s1s1s1 t_root0s1s1s1s1s0s1s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1s1 gram_root0s1s1s1s1s0s1s1s1 .z t_root0s1s1s1s1s0s1s1s1s0 t_root0s1s1s1s1s0s1s1s1s1 c_root0s1s1s1s1s0s1s1s1s0 c_root0s1s1s1s1s0s1s1s1s1

private theorem c_root0s1s1s1s1s0s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1 .y).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).2 t_root0s1s1s1s1s0s1s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1s1s1) p_root0s1s1s1s1s0s1s1s1 g_root0s1s1s1s1s0s1s1s1).trans c_root0s1s1s1s1s0s1s1s1s

private theorem c_root0s1s1s1s1s0s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1 gram_root0s1s1s1s1s0s1s1 t_root0s1s1s1s1s0s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1s1 gram_root0s1s1s1s1s0s1s1 .y t_root0s1s1s1s1s0s1s1s0 t_root0s1s1s1s1s0s1s1s1 c_root0s1s1s1s1s0s1s1s0 c_root0s1s1s1s1s0s1s1s1

private theorem c_root0s1s1s1s1s0s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1 .z).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1 .z).2 t_root0s1s1s1s1s0s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1s1) p_root0s1s1s1s1s0s1s1 g_root0s1s1s1s1s0s1s1).trans c_root0s1s1s1s1s0s1s1s

private theorem c_root0s1s1s1s1s0s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1 gram_root0s1s1s1s1s0s1 t_root0s1s1s1s1s0s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0s1 gram_root0s1s1s1s1s0s1 .z t_root0s1s1s1s1s0s1s0 t_root0s1s1s1s1s0s1s1 c_root0s1s1s1s1s0s1s0 c_root0s1s1s1s1s0s1s1

private theorem c_root0s1s1s1s1s0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0 .y).2 (bisectPair rootGramDegree gram_root0s1s1s1s1s0 .y).2 t_root0s1s1s1s1s0s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0s1) p_root0s1s1s1s1s0s1 g_root0s1s1s1s1s0s1).trans c_root0s1s1s1s1s0s1s

private theorem c_root0s1s1s1s1s0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0 gram_root0s1s1s1s1s0 t_root0s1s1s1s1s0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1s0 gram_root0s1s1s1s1s0 .y t_root0s1s1s1s1s0s0 t_root0s1s1s1s1s0s1 c_root0s1s1s1s1s0s0 c_root0s1s1s1s1s0s1

private theorem c_root0s1s1s1s1s0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1 .x).1 (bisectPair rootGramDegree gram_root0s1s1s1s1 .x).1 t_root0s1s1s1s1s0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1s0) p_root0s1s1s1s1s0 g_root0s1s1s1s1s0).trans c_root0s1s1s1s1s0s

private theorem c_root0s1s1s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root0s1s1s1s1 .x).2 t_root0s1s1s1s1s1 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group11.2.1

private theorem c_root0s1s1s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1s1 gram_root0s1s1s1s1 t_root0s1s1s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1s1 gram_root0s1s1s1s1 .x t_root0s1s1s1s1s0 t_root0s1s1s1s1s1 c_root0s1s1s1s1s0 c_root0s1s1s1s1s1

private theorem c_root0s1s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1 .z).2 (bisectPair rootGramDegree gram_root0s1s1s1 .z).2 t_root0s1s1s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1s1) p_root0s1s1s1s1 g_root0s1s1s1s1).trans c_root0s1s1s1s1s

private theorem c_root0s1s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1s1 gram_root0s1s1s1 t_root0s1s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1s1 gram_root0s1s1s1 .z t_root0s1s1s1s0 t_root0s1s1s1s1 c_root0s1s1s1s0 c_root0s1s1s1s1

private theorem c_root0s1s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1 .y).2 (bisectPair rootGramDegree gram_root0s1s1 .y).2 t_root0s1s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1s1) p_root0s1s1s1 g_root0s1s1s1).trans c_root0s1s1s1s

private theorem c_root0s1s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1s1 gram_root0s1s1 t_root0s1s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1s1 gram_root0s1s1 .y t_root0s1s1s0 t_root0s1s1s1 c_root0s1s1s0 c_root0s1s1s1

private theorem c_root0s1s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1 .z).2 (bisectPair rootGramDegree gram_root0s1 .z).2 t_root0s1s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1s1) p_root0s1s1 g_root0s1s1).trans c_root0s1s1s

private theorem c_root0s1s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0s1 gram_root0s1 t_root0s1 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0s1 gram_root0s1 .z t_root0s1s0 t_root0s1s1 c_root0s1s0 c_root0s1s1

private theorem c_root0s1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0 .y).2 (bisectPair rootGramDegree gram_root0 .y).2 t_root0s1 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0s1) p_root0s1 g_root0s1).trans c_root0s1s

private theorem c_root0s : checkIntegerTree rootPolyDegree rootGramDegree poly_root0 gram_root0 t_root0 = true := by
  exact integer_split rootPolyDegree rootGramDegree poly_root0 gram_root0 .y t_root0s0 t_root0s1 c_root0s0 c_root0s1

private theorem c_root0 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).1 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).1 t_root0 = true := by
  exact (congrArg₂ (fun p g => checkIntegerTree rootPolyDegree rootGramDegree p g t_root0) p_root0 g_root0).trans c_root0s

private theorem c_root1 : checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .x).2 (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .x).2 t_root1 = true :=
  Kissing4Box_root_xL_yR_zR_xR.group11.2.2

private theorem c_root : checkIntegerTree rootPolyDegree rootGramDegree (FastOuterSupport.toPlanes poly) (FastOuterSupport.toPlanes gram) subtree = true := by
  exact integer_split rootPolyDegree rootGramDegree (FastOuterSupport.toPlanes poly) (FastOuterSupport.toPlanes gram) .x t_root0 t_root1 c_root0 c_root1

private theorem checkpoint_valid : checkPairTree rootPolyDegree rootGramDegree box
    (FastOuterSupport.toPlanes poly) (FastOuterSupport.toPlanes gram) subtree = true := by
  rw [checkPairTree_eq_integer _ _ _ _ _ _ order_leaves]
  exact c_root

end Checkpoint

open Checkpoint in
theorem checked : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z true) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true) .x true)
    (.split .x
  (.split .y
    (.split .z
      (.polynomial)
      (.polynomial))
    (.split .z
      (.polynomial)
      (.split .y
        (.polynomial)
        (.split .z
          (.polynomial)
          (.split .x
            (.split .y
              (.polynomial)
              (.split .z
                (.polynomial)
                (.split .y
                  (.polynomial)
                  (.split .z
                    (.polynomial)
                    (.split .y
                      (.polynomial)
                      (.split .x
                        (.outsideGram)
                        (.split .x
                          (.split .z
                            (.polynomial)
                            (.outsideGram))
                          (.polynomial))))))))
            (.polynomial))))))
  (.polynomial)) = true :=
  (checkTransposeTree_eq FastOuterSupport.outerSplit outer_models _ _ _ _ _ _).symm.trans <|
    (checkPairTree_eq _ _ _ _ _ _).symm.trans <|
      (show checkPairTree rootPolyDegree rootGramDegree (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z true) .x true) (listTensor rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true) .x true))
          (listTensor rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true) .x true)) subtree =
        checkPairTree rootPolyDegree rootGramDegree box (FastOuterSupport.toPlanes poly)
          (FastOuterSupport.toPlanes gram) subtree by
        rw [box_eq_prefix, poly_eq_prefix, gram_eq_prefix]).trans checkpoint_valid

end FourDimBranch_root_xL_yR_zR_xR

theorem solution : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z true) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true) .x true)
    (.split .x
  (.split .y
    (.split .z
      (.polynomial)
      (.polynomial))
    (.split .z
      (.polynomial)
      (.split .y
        (.polynomial)
        (.split .z
          (.polynomial)
          (.split .x
            (.split .y
              (.polynomial)
              (.split .z
                (.polynomial)
                (.split .y
                  (.polynomial)
                  (.split .z
                    (.polynomial)
                    (.split .y
                      (.polynomial)
                      (.split .x
                        (.outsideGram)
                        (.split .x
                          (.split .z
                            (.polynomial)
                            (.outsideGram))
                          (.polynomial))))))))
            (.polynomial))))))
  (.polynomial)) = true := FourDimBranch_root_xL_yR_zR_xR.checked

#print axioms solution
