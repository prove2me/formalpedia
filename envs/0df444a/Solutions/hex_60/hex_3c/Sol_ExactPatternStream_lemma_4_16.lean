-- Prove2me | solution 1 for ExactPatternStream.lemma_4_16
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:05:43.539681+00:00
-- url     : https://prove2.me/submissions/18976416-346e-42cd-8afa-45625e5b4310

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build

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
    · simp [List.takeWhile_cons, ha, List.getD]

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

/- The number of parents times the group size is at most the padded length,
   even when the annotation array is shorter than the list of expanded nodes. -/
private theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length ≤ 2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length ≤ _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length ≤ hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _ ≤ (r.2.zip hatS).length := Nat.mul_div_le _ _
    _ ≤ hatS.length := hzip
    _ = ρ S.length := hlen
    _ ≤ 2 * S.length := hρ

/- If g ≥ 3 and g q ≤ 2 p, then g q³ ≤ p³ since 8 ≤ g².
   This makes the cubic potential telescope without an estimate for h. -/
private theorem cubic_step (g p q : ℕ) (hg : 3 ≤ g) (hgp : g ≤ p) (hq : g * q ≤ 2 * p) :
    g * (max 1 q) ^ 3 ≤ (max 1 p) ^ 3 := by
  have hm : g * max 1 q ≤ 2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8 ≤ g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _ ≤ (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _ ≤ g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private def groupProduct (B : List Level) : ℕ :=
  ∏ j ∈ Finset.range (topIndex B), ((lvl B j).c + 2)

private theorem groupProduct_single (l : Level) : groupProduct [l] = 1 := by
  simp [groupProduct, topIndex]

private theorem groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    groupProduct (l :: B) = (l.c + 2) * groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

private theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT) ≤ (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv

/-- Lemma 4.16, with the absolute constant 6 for binary logarithms. -/
theorem solution : ∃ K : ℝ, ∀ (F : GroupHash) (P T : List ℕ), 1 ≤ P.length → P.length ≤ T.length →
    T.length ≤ 2 * P.length →
    let B := build F P T
    ∑ i ∈ Finset.range (topIndex B), Real.logb 2 (((lvl B i).c : ℝ) + 2) ≤
      K * Real.logb 2 P.length := by
  refine ⟨6, ?_⟩
  intro F P T hm _ _
  dsimp only
  by_cases h : P.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
    simp [build, buildFrom, labels, runLength, ParseTree.label, topIndex]
  · have hm₂ : 2 ≤ P.length := by omega
    let B := build F P T
    have hprod : groupProduct B ≤ (P.length + 1) ^ 3 := by
      unfold B build
      simpa [List.length_map] using groupProduct_bound F (P.length + 2) 0 1
        (ParseTree.base Leaf.guard false :: P.map fun a => ParseTree.base (Leaf.sym a) true)
        (false :: List.replicate (P.length + 1) true) (T.map fun a => ParseTree.base (Leaf.sym a) true)
        (List.replicate (T.length + 1) true) [] [] [] []
    have hg : 0 < groupProduct B := Finset.prod_pos fun _ _ => by omega
    have hsq : P.length + 1 ≤ P.length ^ 2 := by nlinarith [Nat.mul_le_mul hm₂ hm₂]
    have hp : groupProduct B ≤ P.length ^ 6 := calc
      _ ≤ (P.length + 1) ^ 3 := hprod
      _ ≤ (P.length ^ 2) ^ 3 := Nat.pow_le_pow_left hsq 3
      _ = _ := by ring
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show 0 < (groupProduct B : ℝ) by exact_mod_cast hg) (show (groupProduct B : ℝ) ≤ (P.length : ℝ) ^ 6 by exact_mod_cast hp)
    rw [Real.logb_pow] at hlog
    rw [← Real.logb_prod _ _ (fun _ _ => by positivity)]
    simpa [groupProduct, B] using hlog
