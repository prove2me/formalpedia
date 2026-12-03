-- Prove2me | solution 1 for ExactPatternStream.lemma_4_15
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:01.089927+00:00
-- url     : https://prove2.me/submissions/2c8b41ce-efc0-4225-a76a-5cd40864cf0b

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build

import Theorems.hex_60.hex_3c.Thm_ExactPatternStream_lemma_4_16

open ExactPatternStream
open scoped BigOperators

/- A trigger ends in v. A second trigger starting inside it would put u at
   that same position. This is Observation 4.2 in the paper. -/
private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem padCount_le (c d : ℕ) : padCount c d ≤ c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1 ≤ b))
    (hb : ∀ x ∈ xs, prev ≤ x ∧ x + c + 1 ≤ n) : padShift c n prev xs ≤ n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := padCount_le c (x - prev)
    omega

private theorem padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length ≤ 2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1 ≤ b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs ≤ 2 * S.length
  omega

/- Read off the run starting at the second label. Its maximality guarantees
   that the next label differs, so it is a valid trigger. -/
private theorem run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [ha, List.getD]

private theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1 ≤ c ∧ c + 2 ≤ ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c ≤ (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := run_boundary (u :: ys) u hc''
      change 1 ≤ c ∧ c + 2 ≤ ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

private def WidthBound (S : List ParseTree) (w : ℕ) : Prop := ∀ t ∈ S, t.leaves.length ≤ w

private theorem leaf_count (S : List ParseTree) (w : ℕ) (h : WidthBound S w) :
    (leavesOf S).length ≤ S.length * w := by
  induction S with
  | nil => simp [leavesOf]
  | cons t ts ih =>
    have h₁ := h t (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simpa [leavesOf, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add h₁ h₂

private theorem children_leaves (cs : List (Bool × ParseTree)) :
    ParseTree.leavesChildren cs = leavesOf (cs.map Prod.snd) := by
  induction cs with
  | nil => rfl
  | cons a xs ih =>
    cases a
    simp [ParseTree.leavesChildren, ih, leavesOf]

private theorem getD_width {w : ℕ} (S : List ParseTree) (h : WidthBound S w) (x : ParseTree)
    (hx : x.leaves.length ≤ w) (j : ℕ) : (S.getD j x).leaves.length ≤ w := by
  by_cases hj : j < S.length
  · simpa [List.getD, hj] using h S[j] (List.getElem_mem hj)
  · simpa [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)] using hx

private theorem expand_width (S : List ParseTree) (ρ : ℕ → ℕ) (i w : ℕ) (h : WidthBound S w) :
    WidthBound (expand S ρ (.padding i w)) w := by
  intro t ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  split
  · exact getD_width S h _ (by simp [ParseTree.leaves]) _
  · simp [ParseTree.leaves]

private theorem group_step (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (Z : List (Bool × ParseTree)) (A : List Bool) (h : ∀ z ∈ Z, z.2.leaves.length ≤ w) :
    let G := group Z A c (parentNode F i u v c)
    WidthBound G.1 (w * (c+2)) ∧
      G.1.length * (w * (c+2)) + (leavesOf (G.2.2.map Prod.snd)).length ≤ Z.length*w := by
  let g := c+2
  let q := Z.length / g
  have sub (X : List (Bool × ParseTree)) (hx : ∀ t ∈ X, t ∈ Z) :
      WidthBound (X.map Prod.snd) w := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    exact h z (hx z hz)
  have slice_sub (a b : ℕ) : ∀ t ∈ slice Z a b, t ∈ Z := fun _ ht =>
    List.mem_of_mem_drop (List.mem_of_mem_take ht)
  constructor
  · intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    let C := slice Z (j*g) ((j+1)*g)
    have hc : C.length ≤ g := by
      apply le_trans (List.length_take_le ..)
      have he : (j+1)*g = j*g+g := Nat.succ_mul j g
      omega
    have hw := leaf_count (C.map Prod.snd) w (sub C (slice_sub (j*g) ((j+1)*g)))
    change (ParseTree.leavesChildren C).length ≤ w*g
    rw [children_leaves]
    exact hw.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right w hc)
  · let R := slice Z (q*g) Z.length
    have hq : q*g ≤ Z.length := Nat.div_mul_le_self _ _
    have hr : R.length = Z.length - q*g := by simp [R, slice]
    have hw := leaf_count (R.map Prod.snd) w (sub R (slice_sub (q*g) Z.length))
    rw [List.length_map, hr] at hw
    change ((List.range q).map _).length * (w*g) + (leavesOf (R.map Prod.snd)).length ≤ Z.length*w
    rw [List.length_map, List.length_range]
    calc
      _ ≤ q * (w*g) + (Z.length-q*g)*w := Nat.add_le_add_left hw _
      _ = (q*g + (Z.length-q*g))*w := by ring
      _ = _ := by rw [Nat.add_sub_of_le hq]

/- Grouping accounts for the full blocks and the residual once each. Thus
   the previous residual stack can be retained throughout the recursion. -/
private theorem pad_group_step (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (huv : u ≠ v) (hs : WidthBound S w) :
    let G := padGroup F i w u c v S A
    WidthBound G.2.2.2.2.1 (w*(c+2)) ∧
      G.2.2.2.2.1.length * (w*(c+2)) + (leavesOf (G.2.2.2.2.2.2 ++ stack)).length ≤
        2 * (S.length*w + (leavesOf stack).length) := by
  let A' := (pad (labels S) A u c v (Label.marker i)).2
  let ρ := padRho (labels S) A u c v
  let H := expand S ρ (ParseTree.padding i w)
  let Z := A'.zip H
  have hZ (z : Bool × ParseTree) (hz : z ∈ Z) : z.2.leaves.length ≤ w :=
    expand_width S ρ i w hs z.2 (List.of_mem_zip hz).2
  obtain ⟨hwidth, hcost⟩ := group_step F i w u c v Z A' hZ
  refine ⟨hwidth, ?_⟩
  have hpad := padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hpad
  have hlen : Z.length ≤ 2*S.length := calc
    Z.length ≤ H.length := by simp [Z]
    _ = ρ S.length := by simp [H, expand]
    _ ≤ _ := hpad
  let G := padGroup F i w u c v S A
  change G.2.2.2.2.1.length * (w*(c+2)) + (leavesOf G.2.2.2.2.2.2).length ≤ Z.length*w at hcost
  change G.2.2.2.2.1.length * (w*(c+2)) + (leavesOf (G.2.2.2.2.2.2 ++ stack)).length ≤ _
  have happ (X Y : List ParseTree) : (leavesOf (X++Y)).length = (leavesOf X).length+(leavesOf Y).length := by
    simp [leavesOf]
  rw [happ]
  have hz := Nat.mul_le_mul_right w hlen
  rw [Nat.mul_assoc] at hz
  omega

private def cost (S stack : List ParseTree) (w : ℕ) := S.length*w + (leavesOf stack).length

private theorem unroll_le (S stack : List ParseTree) (w : ℕ) (h : WidthBound S w) :
    (leavesOf (S++stack)).length ≤ cost S stack w := by
  simpa [leavesOf, cost] using Nat.add_le_add_right (leaf_count S w h) (leavesOf stack).length

private theorem unrolled_sizes (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : WidthBound P w) (ht : WidthBound T w) (j : ℕ) :
    let B := buildFrom F fuel i w P AP T AT RP RT sP sT
    j < B.length →
      (lvl B j).Pbar.length ≤ 2^j * cost P sP w ∧ (lvl B j).Tbar.length ≤ 2^j * cost T sT w := by
  dsimp only
  intro hj
  induction fuel generalizing j i w P AP T AT RP RT sP sT with
  | zero =>
    have hz : j = 0 := by simp [buildFrom] at hj; omega
    subst j
    simp only [pow_zero, one_mul]
    exact ⟨unroll_le _ _ _ hp, unroll_le _ _ _ ht⟩
  | succ fuel ih =>
    rw [buildFrom] at hj ⊢
    dsimp only at hj ⊢
    split_ifs at hj ⊢ with h₁ h₂
    · have hz : j = 0 := by simp at hj; omega
      subst j
      simp only [pow_zero, one_mul]
      exact ⟨unroll_le _ _ _ hp, unroll_le _ _ _ ht⟩
    · have hz : j = 0 := by simp at hj; omega
      subst j
      simp only [pow_zero, one_mul]
      exact ⟨unroll_le _ _ _ hp, unroll_le _ _ _ ht⟩
    · cases j with
      | zero =>
        simp only [pow_zero, one_mul]
        exact ⟨unroll_le _ _ _ hp, unroll_le _ _ _ ht⟩
      | succ j =>
        let ls := labels P
        let u := ls.getD 1 default
        let c := runLength ls u
        let v := ls.getD (c+1) default
        have huv : u ≠ v := (trigger_parameters ls h₁ h₂).2.2
        let p := padGroup F i w u c v P AP
        let t := padGroup F i w u c v T AT
        obtain ⟨hwp, hcp⟩ := pad_group_step F i w u c v P AP sP huv hp
        obtain ⟨hwt, hct⟩ := pad_group_step F i w u c v T AT sT huv ht
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        obtain ⟨h₁, h₂⟩ := ih (i+1) (w*(c+2)) p.2.2.2.2.1 p.2.2.2.2.2.1
          t.2.2.2.2.1 t.2.2.2.2.2.1 p.2.2.2.2.2.2 t.2.2.2.2.2.2
          (p.2.2.2.2.2.2++sP) (t.2.2.2.2.2.2++sT) hwp hwt j hj
        have lift (a b z : ℕ) (h : z ≤ 2^j*a) (hc : a ≤ 2*b) : z ≤ 2^(j+1)*b := by
          apply h.trans
          simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left (2^j) hc
        exact ⟨lift _ _ _ h₁ hcp, lift _ _ _ h₂ hct⟩

/-- The previous group-product bound controls the height, since each factor is at least two.
    Padding and grouping at most double the unrolled lengths at each step. -/
theorem solution : ∃ K : ℝ, ∀ (F : GroupHash) (P T : List ℕ), 1 ≤ P.length → P.length ≤ T.length →
    T.length ≤ 2 * P.length →
    let B := build F P T
    (topIndex B : ℝ) ≤ K * Real.logb 2 P.length ∧
      ∀ i ≤ topIndex B,
        (lvl B i).Pbar.length ≤ 2 ^ (i + 1) * P.length ∧
          (lvl B i).Tbar.length ≤ 2 ^ i * T.length := by
  obtain ⟨K,hK⟩ := ExactPatternStream.lemma_4_16
  refine ⟨K, ?_⟩
  intro F P T hm hmn hn
  let B := build F P T
  constructor
  · have h (i : ℕ) : (1 : ℝ) ≤ Real.logb 2 ((lvl B i).c + 2 : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      have hnonneg : 0 ≤ ((lvl B i).c : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      (topIndex B : ℝ) = ∑ _i ∈ Finset.range (topIndex B), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => h i)
      _ ≤ _ := hK F P T hm hmn hn
  · intro i hi
    let P₀ := ParseTree.base Leaf.guard false :: P.map fun a => ParseTree.base (Leaf.sym a) true
    let T₀ := T.map fun a => ParseTree.base (Leaf.sym a) true
    have hp : WidthBound P₀ 1 := by simp [WidthBound, P₀, ParseTree.leaves]
    have ht : WidthBound T₀ 1 := by simp [WidthBound, T₀, ParseTree.leaves]
    have hb : B ≠ [] := by
      simp only [B, build, buildFrom]
      split_ifs <;> exact List.cons_ne_nil _ _
    have hind : i < B.length := by
      change i ≤ B.length-1 at hi
      have hpos : 0 < B.length := List.length_pos_iff.mpr hb
      omega
    obtain ⟨a,b⟩ := unrolled_sizes F (P.length+2) 0 1 P₀ (false :: List.replicate (P.length+1) true)
      T₀ (List.replicate (T.length+1) true) [] [] [] [] hp ht i hind
    have hcp : cost P₀ [] 1 ≤ 2*P.length := by simp [cost, P₀, leavesOf]; omega
    have hct : cost T₀ [] 1 = T.length := by simp [cost, T₀, leavesOf]
    refine ⟨a.trans ?_, ?_⟩
    · simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left (2^i) hcp
    · rwa [hct] at b
