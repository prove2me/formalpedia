-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.counted_implementation_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:52:44.152732+00:00
-- url     : https://prove2.me/submissions/fc0e65d2-cb6a-42fa-8431-8d6f5d8f1033

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_22.hex_0c.Thm_ExactPatternStream_ImplementationProof_counted_public_pattern_outcomes
import Theorems.hex_82.hex_91.Thm_ExactPatternStream_ImplementationProof_counted_windows_from_waiting

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

theorem complete_step (c : Config w) : complete Q ω (step Q ω c) = complete Q ω c := by
  apply Option.ext
  intro d
  rw [complete_iff, complete_iff]
  constructor
  · rintro ⟨hd,t,ht⟩
    exact ⟨hd, t+1, (run_succ_first Q ω c t).trans ht⟩
  · rintro ⟨hd,t,ht⟩
    cases t with
    | zero =>
      change c = d at ht
      subst d
      exact ⟨hd, 0, step_of_completed Q ω hd⟩
    | succ t => exact ⟨hd, t, (run_succ_first Q ω c t).symm.trans ht⟩

theorem complete_run (c : Config w) (t : ℕ) : complete Q ω (run Q ω c t) = complete Q ω c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, complete_step, ih]

end ExactPatternStream.MachineProof
end

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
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

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

private theorem lemma92HierarchySize_cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private theorem lemma92HierarchySize_groupProduct_single (l : Level) : lemma92HierarchySize_groupProduct [l] = 1 := by
  simp [lemma92HierarchySize_groupProduct, topIndex]

private theorem lemma92HierarchySize_groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    lemma92HierarchySize_groupProduct (l :: B) = (l.c + 2) * lemma92HierarchySize_groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [lemma92HierarchySize_groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem lemma92HierarchySize_groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    lemma92HierarchySize_groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [lemma92HierarchySize_groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply lemma92HierarchySize_cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv

theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := lemma92HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [lemma92HierarchySize_groupProduct,build,Nat.max_eq_right] using hb

end ExactPatternStream.ResidualProof
end

/- Stage.WeightBudget -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

theorem cost_zero (B : List Level) : cost B 0=0 := by simp [cost]

theorem cost_tail (L : Level) (B : List Level) (j : ℕ) :
    cost (L::B) (j+1)=Nat.clog 2 (L.c+2)+cost B j := by
  rw [cost,Finset.sum_range_succ']
  simp [cost,lvl,List.getD,Nat.add_comm]

private theorem lemma92WeightBudget_ceil_power (g : ℕ) (hg : 2≤ g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1< g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1< g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => lemma92WeightBudget_ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

theorem exp_bound {σ m d : ℕ} (hd : d≤ bigL σ m) :
    Real.exp ((d:ℝ)*(2:ℝ)⁻¹^kCnt σ m) ≤ 2 := by
  have h : 4*bigL σ m ≤ 2^kCnt σ m := Nat.le_pow_clog (by decide) _
  have hh : (4:ℝ)*(d:ℝ) ≤ (2:ℝ)^kCnt σ m := by exact_mod_cast ((Nat.mul_le_mul_left 4 hd).trans h)
  have hp : (0:ℝ)<(2:ℝ)^kCnt σ m := by positivity
  have he : (d:ℝ)*(2:ℝ)⁻¹^kCnt σ m ≤ 1/4 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).mpr
    linarith
  exact (Real.exp_le_exp.mpr (he.trans (by linarith [Real.log_two_gt_d9]))).trans_eq
    (Real.exp_log (by norm_num : (0:ℝ)<2))

end ExactPatternStream.WeightProof
end

/- Stage.MainGlue -/
section
namespace ExactPatternStream.MainProof

open ExactPatternStream MeasureTheory
open scoped ENNReal

theorem start_mem_iff_ends {σ a : ℕ} (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) (ha : a < T.length + 1 - P.length) :
    (a : ℤ) ∈ occZ P T ↔ EndsAt P T (P.length - 1 + a) := by
  have he : P.length - 1 + a + 1 = a + P.length := by omega
  have hs : a + P.length - P.length = a := by omega
  have hr : a < T.length - P.length + 1 := by omega
  have hp : P.length ≤ a + P.length := by omega
  have hr' : a ≤ T.length - P.length := by omega
  simp [occZ, occ, EndsAt, he, hs, hr', hp]

theorem answers_eq_map {σ : ℕ} (P T : List (Fin σ)) (M : Finset ℤ) :
    answersOf P T M = (List.range (T.length + 1 - P.length)).map
      (fun a : ℕ => if (a : ℤ) ∈ M then 1 else 0) := by
  generalize he : T.length + 1 - P.length = n
  unfold answersOf
  rw [he]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (if (a : ℤ) ∈ M then 1 else 0)) ih

theorem answers_at_occ {σ : ℕ} (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) : answersOf P T (occZ P T) = truthList P T := by
  rw [answers_eq_map]
  unfold truthList
  apply List.map_congr_left
  intro a ha
  simp only [List.mem_range] at ha
  simp only [start_mem_iff_ends P T hm hmn ha]

theorem raw_occ {σ : ℕ} (P T : List (Fin σ)) : occ (rawStr P) (rawStr T) = occ P T := by
  ext a
  unfold occ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rawStr, List.length_map, slice, ← List.map_drop, ← List.map_take,
    List.map_inj_right (fun x y h => Fin.ext h)]

end ExactPatternStream.MainProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem one_word_cost : ∃ H : ℕ, ∀ n : ℕ, 3≤ n →
    (ell n : ℝ) ≤ H * Real.logb 2 n * Real.logb 2 (Real.logb 2 n) := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]
    apply Real.logb_lt_logb h2 <;> norm_num
  let r := Real.logb 2 (Real.logb 2 3)
  have hr : 0 < r := Real.logb_pos h2 h3
  obtain ⟨H,hH⟩ := exists_nat_ge (2/r)
  refine ⟨H,?_⟩
  intro n hn
  have hlarge : Real.logb 2 3 ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hlarge' : r ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hHigh : 2 ≤ (H:ℝ)*r := (div_le_iff₀ hr).mp hH
  have hclog : ell n ≤ Nat.log 2 n + 1 :=
    max_le (by omega) (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n))
  have hcast : (ell n : ℝ) ≤ (Nat.log 2 n : ℝ)+1 := by exact_mod_cast hclog
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
  have hl0 : 0 ≤ Real.logb 2 n := by linarith
  calc
    (ell n:ℝ) ≤ 2*Real.logb 2 n := by linarith
    _ ≤ ((H:ℝ)*r)*Real.logb 2 n := mul_le_mul_of_nonneg_right hHigh hl0
    _ = ((H:ℝ)*Real.logb 2 n)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge' (mul_nonneg (by positivity) hl0)

end ExactPatternStream.MainProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_widths {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    1 ≤ hashB σ m ∧ levelBits σ m 0 ≤ bigL σ m ∧
      (∀ i, 0 < i → levelBits σ m i ≤ 2 * hashB σ m) := by
  let A := Nat.clog 2 (m + σ)
  let L := bigL σ m
  let q := Nat.clog 2 L
  have ha : 0 < A := Nat.clog_pos (by decide) (by omega)
  have hL : 8 ≤ L := by dsimp [L,bigL]; omega
  have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
  have hp : L ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hcnt : kCnt σ m ≤ q + 2 := by
    apply Nat.clog_le_of_le_pow
    change 4*L ≤ 2^(q+2)
    rw [pow_add]; omega
  have he : expBits σ m ≤ q+1 := by
    apply Nat.clog_le_of_le_pow
    change L+1 ≤ 2^(q+1)
    rw [pow_succ]; omega
  have hzero : Nat.clog 2 (σ+2) ≤ A+1 := by
    apply Nat.clog_le_of_le_pow
    have hpowA : m+σ ≤ 2^A := Nat.le_pow_clog (by decide : 1 < 2) (m+σ)
    change σ+2 ≤ 2^(A+1)
    rw [pow_succ]; omega
  change 1 ≤ 16*q ∧ levelBits σ m 0 ≤ L ∧ _
  refine ⟨by omega,?_,?_⟩
  · simp only [levelBits,if_true]; change _ ≤ 8*A; omega
  · intro i hi
    simp only [levelBits,if_neg (by omega : i≠0),bCnt]
    change 2+16*q+(kCnt σ m+1+expBits σ m) ≤ 2*(16*q)
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

theorem residualPrime_bounds (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    2^(4*bigL σ m) < (residualPrime n m σ : ℕ) ∧
      Real.logb 2 (residualPrime n m σ : ℕ) ≤ ((64*(k+1)+33 : ℕ):ℝ)*Real.logb 2 n := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hn2 : (2:ℝ)≤ n := by exact_mod_cast (show 2≤ n by omega)
  have hr := firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)
  refine ⟨hr.2.1,?_⟩
  have hnpos : 1≤ n := by omega
  have hdom : n≤ n^(k+1) := Nat.le_self_pow (by omega) n
  have hdom' : n^k≤ n^(k+1) := Nat.pow_le_pow_right hnpos (by omega)
  let elln := Nat.log 2 n + 1
  have hnExp : n≤2^elln := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hlog : Nat.clog 2 (m+σ) ≤ 1+elln*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^elln)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnExp _)
      _ = 2^(1+elln*(k+1)) := by rw [pow_add 2 1 (elln*(k+1)),pow_one,pow_mul]
  have he : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ,Nat.mul_comm] using hr.2.2
  have hp : (0:ℝ)<(residualPrime n m σ:ℕ) := by exact_mod_cast (residualPrime n m σ).property.pos
  have hlogp := Real.logb_le_logb_of_le h2 hp (show ((residualPrime n m σ:ℕ):ℝ)≤(2:ℝ)^(4*bigL σ m+1) by exact_mod_cast he)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogp
  have h1 : 1≤ Real.logb 2 n := by
    simpa [Real.logb_self_eq_one h2] using (Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) hn2)
  have hE : (elln:ℝ) ≤ 2*Real.logb 2 n := by
    dsimp [elln]
    push_cast
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
    linarith
  have ht : (Nat.clog 2 (m+σ):ℝ) ≤ 1+(elln:ℝ)*((k:ℝ)+1) := by exact_mod_cast hlog
  dsimp [bigL] at hlogp
  push_cast at hlogp ⊢
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0≤(k:ℝ)+1 by positivity)]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterEstimates -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterEstimates_rounds (k t : ℕ) (zs : List (ℕ×ℕ)) (hlen : zs.length=2^t)
    (hv : ∀ z∈zs, IsCounter k z) :
    ∃ z, (mergePairs k)^[t] zs = [z] ∧ IsCounter k z ∧ val z≤(zs.map val).sum ∧
      ((zs.map val).sum:ℝ) ≤ Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ) := by
  induction t generalizing zs with
  | zero =>
    have hh : zs.length=1 := by simpa using hlen
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨z, rfl, hv _ (by simp),by simp,by simp⟩
  | succ t ih =>
    have hs := merge_spec k zs hv
    have hl : (mergePairs k zs).length=2^t := by rw [merge_len,hlen,pow_succ]; omega
    obtain ⟨z,hz,hv',hlo,hup⟩ := ih _ hl hs.1
    refine ⟨z,?_,hv',hlo.trans hs.2.1,?_⟩
    · simpa only [Function.iterate_succ_apply] using hz
    calc
      _ ≤ _ := hs.2.2
      _ ≤ Real.exp ((2:ℝ)⁻¹^k)*(Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) :=
        mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; push_cast; ring_nf

theorem sum_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    IsCounter k (sumK k zs) ∧ val (sumK k zs)≤(zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k) * (val (sumK k zs):ℝ) := by
  let t := Nat.clog 2 zs.length
  let padded := zs ++ List.replicate (2^t-zs.length) (0,0)
  have hl : padded.length=2^t := by
    have := Nat.le_pow_clog (by decide : 1<2) zs.length
    simp [padded]; dsimp [t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  obtain ⟨z,he,h1,h2,h3⟩ := lemma92CounterEstimates_rounds k t padded hl hv'
  have hout : sumK k zs=z := by unfold sumK; change ((mergePairs k)^[t] padded).headD _ = _; simp [he]
  have hs : (padded.map val).sum=(zs.map val).sum := by simp [padded,val]
  rw [hout]
  exact ⟨h1,hs ▸ h2,hs ▸ h3⟩

theorem sum_propagation (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z)
    (xs : List ℝ) (θ : ℝ)
    (hh : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) zs xs) :
    (val (sumK k zs):ℝ)≤ xs.sum ∧
    xs.sum ≤ Real.exp (θ+(Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k)*(val (sumK k zs):ℝ) := by
  obtain ⟨_,hlo,hup⟩ := sum_spec k zs hv
  have aux {ys : List (ℕ×ℕ)} {ws : List ℝ}
      (h : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) ys ws) :
      ((ys.map val).sum:ℝ)≤ ws.sum ∧ ws.sum≤ Real.exp θ*((ys.map val).sum:ℝ) := by
    induction h with
    | nil => simp
    | cons hab _ ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact ⟨add_le_add hab.1 ih.1,add_le_add hab.2 ih.2⟩
  obtain ⟨hl,hh'⟩ := aux hh
  refine ⟨le_trans (by exact_mod_cast hlo) hl,?_⟩
  rw [Real.exp_add, mul_assoc]
  exact hh'.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)

end ExactPatternStream.CounterProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem trigger_state_count (c : ℕ) : Fintype.card (TriggerState c)=2*(c+2) := by
  simp [TriggerState,Nat.mul_comm]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetRate -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_parameter_bounds (k : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3≤ n → 1 ≤ m → m≤ n → 1≤ σ → σ≤ n^k →
      (bigL σ m:ℝ) ≤ C*Real.logb 2 n ∧
      (hashB σ m:ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) ∧
      (CounterProof.slotBits (kCnt σ m) n : ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) := by
  let A : ℕ := 64*(k+1)+33
  let r : ℝ := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge ((16*Real.logb 2 A+20)/r)
  let C := A+D+17
  refine ⟨C,?_⟩
  intro n m σ hn hm hmn hσ hσn
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  let L := bigL σ m
  have hlarge : Real.logb 2 3 ≤ x :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hx : 0< x := by linarith
  have hy0 : 0< y := by linarith
  have hA : 0<(A:ℝ) := by dsimp [A]; positivity
  have hLpos : 0< L := by
    have : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    dsimp [L,bigL]; omega
  have hLr : (0:ℝ)< L := by exact_mod_cast hLpos
  obtain ⟨hprime,hlog⟩ := residualPrime_bounds k n m σ hmn hn hσn
  have hl : Real.logb 2 ((2:ℝ)^(4*L)) ≤ Real.logb 2 (residualPrime n m σ:ℕ) :=
    Real.logb_le_logb_of_le h2 (by positivity) (by exact_mod_cast hprime.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hl
  change _ ≤ (A:ℝ)*x at hlog
  push_cast at hl
  have hLB : (L:ℝ)≤(A:ℝ)*x := by linarith
  have hcl : Nat.clog 2 L ≤ Nat.log 2 L+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) L).le
  have hcl' : (Nat.clog 2 L:ℝ)≤(Nat.log 2 L:ℝ)+1 := by exact_mod_cast hcl
  have hlogL : (Nat.log 2 L:ℝ)≤ Real.logb 2 L := by simpa using Real.natLog_le_logb L 2
  have hlogL' := Real.logb_le_logb_of_le h2 hLr hLB
  rw [Real.logb_mul hA.ne' hx.ne'] at hlogL'
  change _ ≤ Real.logb 2 A+y at hlogL'
  have hconst : 16*Real.logb 2 A+20 ≤ (D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hb : (hashB σ m:ℝ) ≤ ((D:ℝ)+16)*y-4 := by
    change ((16*Nat.clog 2 L:ℕ):ℝ) ≤ _
    push_cast; nlinarith
  have hwidth := (packed_widths hσ hm).2.2 1 (by decide)
  have hkc : kCnt σ m ≤ hashB σ m := by
    simp only [levelBits,if_neg (by decide : (1:ℕ)≠0),bCnt] at hwidth
    omega
  have hkc' : (kCnt σ m:ℝ)≤ hashB σ m := by exact_mod_cast hkc
  have hnlog : 1≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2≤ n by omega))
  have hs : Nat.clog 2 (Nat.log 2 n+1)≤ Nat.log 2 (Nat.log 2 n)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 n))
  have hsc : (Nat.clog 2 (Nat.log 2 n+1):ℝ)≤(Nat.log 2 (Nat.log 2 n):ℝ)+1 := by exact_mod_cast hs
  have hinner : (Nat.log 2 n:ℝ)≤ x := by simpa [x] using Real.natLog_le_logb n 2
  have houter : (Nat.log 2 (Nat.log 2 n):ℝ)≤ y :=
    (show _≤ Real.logb 2 (Nat.log 2 n:ℝ) by simpa using Real.natLog_le_logb (Nat.log 2 n) 2).trans
      (Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0 < Nat.log 2 n by omega)) hinner)
  have hC1 : (A:ℝ)≤ C := by dsimp [C]; push_cast; linarith [show 0≤(D:ℝ) by positivity]
  have hC2 : (D:ℝ)+17 ≤ C := by dsimp [C]; push_cast; linarith
  refine ⟨hLB.trans (mul_le_mul_of_nonneg_right hC1 hx.le),?_,?_⟩
  · change _ ≤ (C:ℝ)*y
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]
  · change ((kCnt σ m+2+Nat.clog 2 (Nat.log 2 n+1):ℕ):ℝ) ≤ (C:ℝ)*y
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetState -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem aux_budget_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (n : ℕ) (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j, levelAuxBits σ P.length n (seededBuild P T ω) i) ≤
      (4*hashB σ P.length + 8 + 2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let b := hashB σ P.length
  let S := CounterProof.slotBits (kCnt σ P.length) n
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨_,hz,hp⟩ := packed_widths hσ hm
  have hlocal (i : ℕ) : levelAuxBits σ P.length n B i ≤
      (4*b+6+2*S)*d i+(if i=0 then 2*L else 0) := by
    let c := (lvl B i).c
    have hd : 1≤ d i := Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
    have htr : Nat.clog 2 (Fintype.card (TriggerState c)) ≤ d i+1 := by
      rw [trigger_state_count]
      apply Nat.clog_le_of_le_pow
      have h : c+2 ≤ 2^d i := Nat.le_pow_clog (by decide) _
      rw [pow_succ]; omega
    have hw : levelBits σ P.length i ≤ 2*b*d i + (if i=0 then L else 0) := by
      by_cases hi : i=0
      · subst i; simpa using hz.trans (Nat.le_add_left L (2*b*d 0))
      · simp only [if_neg hi,add_zero]
        exact (hp i (by omega)).trans (Nat.le_mul_of_pos_right _ hd)
    change 2*levelBits σ P.length i + Nat.clog 2 (Fintype.card (TriggerState c)) + d i +
      3 + (d i+1)*S ≤ _
    split_ifs at * <;> nlinarith [Nat.le_mul_of_pos_left S hd]
  have hcost : (∑ i ∈ Finset.range j, d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have hone : (∑ i ∈ Finset.range j, if i=0 then 2*L else 0) ≤ 2*L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range j, ((4*b+6+2*S)*d i+(if i=0 then 2*L else 0)) :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      change _ ≤ (4*b+8+2*S)*L
      nlinarith [Nat.mul_le_mul_left (4*b+6+2*S) hcost]

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem countHeader_len (c : ℕ) : (countHeader c).length=2*Nat.clog 2 (c+2)+1 := by
  simp [countHeader,natBits]; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.CountRecordBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

private theorem lemma92CountRecordBudget_count_hash_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,countHashBits σ P.length i (lvl (seededBuild P T ω) i).c) ≤
      680*hashB σ P.length*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have head : (∑ i ∈ Finset.range j, if i=0 then L else 0) ≤ L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  change (∑ i ∈ Finset.range j,(170*hashB σ P.length*(3*d i+(if i=0 then L else 0)))) ≤ _
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  change _ ≤ 680*hashB σ P.length*L
  nlinarith [Nat.mul_le_mul_left (170*hashB σ P.length) (show 3*(∑ i ∈ Finset.range j,d i)+
    (∑ i ∈ Finset.range j,if i=0 then L else 0)≤4*L by omega)]

theorem count_records_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (n : ℕ)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) ≤
      (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  let q := fun i => countHashBits σ P.length i (lvl B i).c
  let aux := levelAuxBits σ P.length n B
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have depth : j≤ L := by
    calc
      j = ∑ _i ∈ Finset.range j,1 := by simp
      _ ≤ ∑ i ∈ Finset.range j,d i := Finset.sum_le_sum fun i _ =>
        Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
      _ ≤ L := cost
  have hs := lemma92CountRecordBudget_count_hash_sum P T ω hm hj
  change (∑ i ∈ Finset.range j,q i) ≤ 680*hashB σ P.length*L at hs
  have ha := aux_budget_sum P T ω n hm hj
  change (∑ i ∈ Finset.range j,aux i) ≤ (4*hashB σ P.length+8+2*CounterProof.slotBits (kCnt σ P.length) n)*L at ha
  have per (i:ℕ) (_ : i∈Finset.range j) :
      (countHeader (lvl B i).c).length + countPayloadBits σ P.length n i (lvl B i).c =
        2*q i+aux i+3*d i+3 := by
    simp [countHeader_len,countPayloadBits,aux,levelAuxBits,trigger_state_count,d,q,Nat.mul_comm]
    <;> omega
  rw [Finset.sum_congr rfl per]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  change _ ≤ (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*L
  nlinarith

theorem count_records_rate (k : ℕ) : ∃ E : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ))
    (ω : Seeds σ P.length), 3≤ n → 1≤ P.length → P.length≤ n → σ≤ n^k →
    ∀ j ≤ topIndex (seededBuild P T ω),
      ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
        countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
        E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨C,hC⟩ := packed_parameter_bounds k
  let r := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge (14/r)
  refine ⟨(1366*C+D)*C,?_⟩
  intro σ n P T ω hn hm hmn hσn j hj
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have hx3 : Real.logb 2 3 ≤ x := Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hx3
  have h0 : 0≤ y := by linarith
  have hconst : 14≤(D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨hL,hb,hS⟩ := hC n P.length σ hn hm hmn hσ hσn
  change _ ≤ (C:ℝ)*x at hL
  change _ ≤ (C:ℝ)*y at hb hS
  have hs := count_records_sum P T ω n hm hj
  have hcast : ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
      (1364*(hashB σ P.length:ℝ)+14+2*(CounterProof.slotBits (kCnt σ P.length) n:ℝ))*(bigL σ P.length:ℝ) := by exact_mod_cast hs
  apply hcast.trans
  calc
    _ ≤ (((1366:ℝ)*C+D)*y)*(C*x) := mul_le_mul (by nlinarith) hL (by positivity) (by positivity)
    _ = _ := by change _ = (((1366*C+D)*C:ℕ):ℝ)*x*y; push_cast; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.written ⊆ (step Q ω c).written := by
  cases h : Q[c.pc]? with
  | none => simp [step,h]
  | some I =>
    cases I <;> simp only [step,h,Config.assign]
    all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _ | split <;> simp [Config.assign]

theorem run_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    {s t : ℕ} (h : s≤ t) : (run Q ω c s).written ⊆ (run Q ω c t).written := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero h; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hh
    · exact Finset.Subset.refl _
    · rw [run_succ]; exact (ih (by omega)).trans (step_written_mono Q ω _)

end ExactPatternStream.PackedRAM
end

/- Stage.PartialCompletion -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory
open scoped ENNReal

private theorem lemma92PartialCompletion_step_coin_stable {w : ℕ} (Q : Program) (ω η : ℕ → BitVec w) (c : Config w)
    (h : η c.coinPos=ω c.coinPos) : step Q η c=step Q ω c := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I => cases I <;> simp [step,hi,h]

private theorem lemma92PartialCompletion_cursor_step {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    (step Q ω c).coinPos ≤ c.coinPos+1 := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I =>
    cases I <;> simp only [step,hi,Config.assign] <;> first | omega | split <;> simp [Config.assign]

private theorem lemma92PartialCompletion_cursor_run {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run Q ω c t).coinPos ≤ c.coinPos+t := by
  induction t with
  | zero => exact Nat.le_refl c.coinPos
  | succ t ih => rw [run_succ]; exact (lemma92PartialCompletion_cursor_step Q ω _).trans (by omega)

theorem run_coin_prefix {w : ℕ} (Q : Program) (ω η : ℕ → BitVec w) (c : Config w)
    (t : ℕ) (same : ∀ i< c.coinPos+t, η i=ω i) : run Q η c t=run Q ω c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,run_succ,ih (fun i hi => same i (by omega))]
    exact lemma92PartialCompletion_step_coin_stable Q ω η _ (same _ (by have := lemma92PartialCompletion_cursor_run Q ω c t; omega))

private theorem lemma92PartialCompletion_complete_stable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c d : Config w)
    (h : complete Q ω c=some d) :
    ∃ N, ∀ η : ℕ → BitVec w, (∀ i< N,η i=ω i) → complete Q η c=some d := by
  obtain ⟨done,t,atT⟩ := (complete_iff Q ω c d).mp h
  exact ⟨_,fun η same => (complete_iff Q η c d).mpr ⟨done,t,(run_coin_prefix Q ω η c t same).trans atT⟩⟩

theorem stream_stable {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (ω : ℕ → BitVec w)
    {j : ℕ} {c : Config w} (h : streamState Q P T ω j=some c) :
    ∃ N, ∀ η : ℕ → BitVec w, (∀ i< N,η i=ω i) → streamState Q P T η j=some c := by
  induction j generalizing c with
  | zero => exact lemma92PartialCompletion_complete_stable Q ω _ c h
  | succ j ih =>
    rw [streamState] at h
    cases e : streamState Q P T ω j with
    | none => simp [e] at h
    | some b =>
      simp only [e,Option.bind_some] at h
      obtain ⟨M,hM⟩ := ih e
      obtain ⟨N,hN⟩ := lemma92PartialCompletion_complete_stable Q ω _ _ h
      refine ⟨max M N,fun η eqn => ?_⟩
      rw [streamState,hM η (fun i hi => eqn _ (lt_of_lt_of_le hi (le_max_left ..)))]
      exact hN η (fun i hi => eqn _ (lt_of_lt_of_le hi (le_max_right ..)))

private theorem lemma92PartialCompletion_step_output_prefix {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.output <+: (step Q ω c).output := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I =>
    cases I <;> simp only [step,hi,Config.assign] <;>
      first | exact List.prefix_refl _ | exact ⟨_,rfl⟩ | split <;> simp [Config.assign]

private theorem lemma92PartialCompletion_complete_output_prefix {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c d : Config w)
    (h : complete Q ω c=some d) : c.output <+: d.output := by
  obtain ⟨hd,t,rfl⟩ := (complete_iff Q ω c d).mp h
  clear h hd
  induction t with
  | zero => exact List.prefix_refl _
  | succ t ih => rw [run_succ]; exact ih.trans (lemma92PartialCompletion_step_output_prefix Q ω _)

theorem stream_output_prefix {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (ω : ℕ → BitVec w)
    {j l : ℕ} (hjl : j≤ l) {c d : Config w}
    (hc : streamState Q P T ω j=some c) (hd : streamState Q P T ω l=some d) :
    c.output <+: d.output := by
  induction l generalizing d with
  | zero => have := Nat.eq_zero_of_le_zero hjl; subst j; rw [hc] at hd; cases hd; rfl
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hjl with rfl | hj
    · rw [hc] at hd; cases hd; rfl
    · rw [streamState] at hd
      cases hpre : streamState Q P T ω l with
      | none => simp [hpre] at hd
      | some pre =>
        simp only [hpre,Option.bind_some] at hd
        exact (ih (by omega) hpre).trans (lemma92PartialCompletion_complete_output_prefix Q ω (feed pre [(streamWords P T).getD l 0]) d hd)

theorem extend_full_measure {w : ℕ} (ω : ℕ → BitVec w) (N : ℕ) (E : Set (ℕ → BitVec w))
    (one : ProbAtLeast (coinMeasure w) E 1) :
    ∃ η∈E, ∀ i< N,η i=ω i := by
  classical
  let μ := coinMeasure w
  letI : IsProbabilityMeasure μ := by unfold μ coinMeasure; infer_instance
  let C := Set.pi (Finset.range N : Set ℕ) (fun i => {ω i})
  have pos : 0 < μ C := by
    unfold μ C coinMeasure
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp
  obtain ⟨A,meas,sub,full⟩ := one
  have compl : μ Aᶜ=0 := (prob_compl_eq_zero_iff meas).mpr (le_antisymm (prob_le_one) full)
  by_contra! hnone
  have dis : C ⊆ Aᶜ := by
    intro η hη hA
    obtain ⟨i,hi,diff⟩ := hnone η (sub hA)
    exact diff (hη i (Finset.mem_range.mpr hi))
  have := measure_mono (μ:=μ) dis
  rw [compl] at this
  exact pos.not_ge this

theorem partial_from_final {w σ : ℕ} {S : Type*} (Q : Program) (P T : List (Fin σ))
    (N : ℕ) (Φ : (ℕ → BitVec w) → S) (answer : S → List ℕ)
    (terminates : ProbAtLeast (coinMeasure w) {ω | ∀ j≤ N,(streamState Q P T ω j).isSome} 1)
    (final : ∀ ω d,streamState Q P T ω N=some d → d.output=answer (Φ ω))
    (ω : ℕ → BitVec w) (j : ℕ) (c : Config w) (hj : j≤ N)
    (hc : streamState Q P T ω j=some c) : ∃ s, c.output <+: answer s := by
  obtain ⟨M,stable⟩ := stream_stable Q P T ω hc
  obtain ⟨η,done,same⟩ := extend_full_measure ω M _ terminates
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (done N le_rfl)
  exact ⟨Φ η,final η d hd ▸ stream_output_prefix Q P T η hj (stable η same) hd⟩

end ExactPatternStream.MachineProof
end

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem word_groups (p q w k : ℕ) (positive : 0< q) (width : 2*q≤ w) (primeSize : p≤2^q) :
    let g:=w/(2*q)
    0< g ∧ 2*g<2^w ∧ (p*p)^g≤2^w ∧ (k/g+1)*w≤4*q*k+w := by
  let g:=w/(2*q)
  have q2 : 0<2*q := by omega
  have gp : 1≤ g := (Nat.le_div_iff_mul_le q2).mpr (by simpa using width)
  have limit : g*(2*q)≤ w := Nat.div_mul_le_self _ _
  have bound : w≤(4*q)*g := calc
    _ = w%(2*q)+(2*q)*g := (Nat.mod_add_div _ _).symm
    _ ≤ 2*q+(2*q)*g := Nat.add_le_add_right (Nat.mod_lt _ q2).le _
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (2*q) gp]
  have two : 2*g≤ w := by nlinarith [Nat.mul_le_mul_left (2*g) (show 1≤ q from positive)]
  refine ⟨gp,two.trans_lt Nat.lt_two_pow_self,?_,?_⟩
  · calc
      (p*p)^g ≤ ((2^q)*(2^q))^g := Nat.pow_le_pow_left (Nat.mul_le_mul primeSize primeSize) _
      _ = (2:ℕ)^((q+q)*g) := by rw [←pow_add,←pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · change (k/g+1)*w≤ _
    rw [Nat.add_mul,one_mul]
    apply Nat.add_le_add_right
    calc
      k/g*w ≤ k/g*((4*q)*g) := Nat.mul_le_mul_left _ bound
      _ = (4*q)*(k/g*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SplitPackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_card (base bits w : ℕ) :
    (packedArea base bits w).card = (bits+w-1)/w := by
  rw [packedArea,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),Finset.card_range]

theorem split_packed_charge {w registers seedBase seeds recordsBase records : ℕ}
    {c : Config w}
    (written : c.written ⊆ (Finset.range registers ∪ packedArea seedBase seeds w) ∪
      packedArea recordsBase records w) :
    spaceBits w c ≤ seeds+records+(registers+2)*w := by
  have card := Finset.card_le_card written
  have totals : c.written.card ≤ registers+(seeds+w-1)/w+(records+w-1)/w := by
    refine card.trans ((Finset.card_union_le _ _).trans ?_)
    rw [packed_area_card]
    apply Nat.add_le_add_right
    simpa [packed_area_card] using Finset.card_union_le (Finset.range registers) (packedArea seedBase seeds w)
  have weighted := Nat.mul_le_mul_left w totals
  rw [Nat.mul_add,Nat.mul_add] at weighted
  have seedProduct : w*((seeds+w-1)/w) ≤ seeds+w-1 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (seeds+w-1) w
  have recordProduct : w*((records+w-1)/w) ≤ records+w-1 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (records+w-1) w
  have seedBits : w*((seeds+w-1)/w) ≤ seeds+w :=
    seedProduct.trans (Nat.sub_le ..)
  have recordBits : w*((records+w-1)/w) ≤ records+w :=
    recordProduct.trans (Nat.sub_le ..)
  change w*c.written.card ≤ _
  rw [Nat.add_mul,Nat.mul_comm registers w,Nat.two_mul]
  omega

end ExactPatternStream.PackedRAM
end

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem guarded_arena_charge {w registers seedBase seeds recBase recBits : ℕ} {c : Config w}
    (written : c.written ⊆ (Finset.range registers ∪ packedArea seedBase seeds w) ∪
      guardedRecordArea recBase recBits w) :
    spaceBits w c ≤ seeds+recBits+(registers+4)*w := by
  have charge := split_packed_charge written
  calc
    _ ≤ seeds+(recBits+2*w)+(registers+2)*w := charge
    _ = _ := by ring

end ExactPatternStream.PackedRAM
end

/- Stage.CompletenessEnds -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private theorem lemma92CompletenessEnds_stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : lemma92CompletenessEnds_Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold lemma92CompletenessEnds_Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤ runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply lemma92CompletenessEnds_stops_aux
  simp

private theorem lemma92CompletenessEnds_map_slice {A C : Type} (f : A → C) (x : List A) (a b : ℕ) :
    slice (x.map f) a b=(slice x a b).map f := by simp [slice]

theorem accept_tracked {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β)
    (P T : List ℕ) (a x : ℕ) (h : let B:=build F P T; Tracks P.length a (lvl B (topIndex B)) x) :
    (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  let L := lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨⟨hx,ha,he⟩,_,hres,hγ⟩ := h
  apply Finset.mem_image.mpr
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,?_,?_⟩,?_⟩
  · change slice (labels L.T) x (x+L.c)=slice (labels L.P) 1 (L.c+1)
    rw [hc]; simpa only [labels,lemma92CompletenessEnds_map_slice] using congrArg (List.map ParseTree.label) he
  · apply congrArg fR
    change slice L.Tbar ((x+L.c)*L.w) ((x+L.c)*L.w+L.Res.length)=L.Res
    rw [hc]; exact hres
  · change (L.γ ((x+L.c)*L.w+L.Res.length):ℤ)-P.length=a
    rw [hc]
    change (L.γ (L.e x):ℤ)-P.length=a
    rw [hγ]; omega

end ExactPatternStream.CompletenessProof
end

/- Stage.ExpansionAlign -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j< S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

theorem expand_other {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (j : ℕ)
    (hn : ∀ i< S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j< ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

end ExactPatternStream.CompletenessProof
end

/- Stage.LeafPrefix -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q< S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q< r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i< H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q< H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q< k := h.lt_iff_lt.mp (by omega)
      have hu : k< q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

theorem erase_pad_leaves (i w n : ℕ) :
    erase (leavesOf (List.replicate n (ParseTree.padding i w))) .hash=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ,leavesOf,ParseTree.leaves,erase,List.filter_append] using ih

theorem erased_prefix (S : List ParseTree) (r : ℕ→ℕ) (h : StrictMono r) (hz : r 0=0)
    (i w q : ℕ) (hq : q ≤ S.length) :
    erase (leavesOf ((expand S r (.padding i w)).take (r q))) .hash =
      erase (leavesOf (S.take q)) .hash := by
  induction q with
  | zero => simp [hz]
  | succ q ih =>
    specialize ih (by omega)
    let H := expand S r (.padding i w)
    have hs := position_split S r h (.padding i w) q hq
    rw [prefix_split H (r q) (r (q+1)) (h.monotone (by omega)),hs,
      List.take_succ_eq_append_getElem (by omega : q< S.length)]
    simp only [leaves_append,List.singleton_append]
    change erase (leavesOf (H.take (r q)) ++ (S[q].leaves ++
      leavesOf (List.replicate (r (q+1)-r q-1) (.padding i w)))) .hash = _
    simp only [erase,List.filter_append] at ih ⊢
    rw [ih]
    have hp := erase_pad_leaves i w (r (q+1)-r q-1)
    simp only [erase] at hp
    simp [hp,leavesOf,ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.EndpointTransport -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem flat_take_drop {A B : Type*} (f : A → List B) (xs : List A) (q k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) :
    (xs.flatMap f).take (k*q) = (xs.take k).flatMap f ∧
    (xs.flatMap f).drop (k*q) = (xs.drop k).flatMap f := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨ht, hd⟩ := ih k (fun a ha => h a (by simp [ha]))
      have hx := h x (by simp)
      simp [Nat.succ_mul, List.take_append, List.drop_append, hx, ht, hd]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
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

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j< q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0< g := by dsimp [g]; omega
    have hstart : j*g< Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j< q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g< C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0< g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.CompletenessProof
end

/- Stage.RootShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j< P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j< T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.CompletenessProof
end

/- Stage.ReachableShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

private theorem lemma92ReachableShape_all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact lemma92ReachableShape_all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.CompletenessProof
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.TriggerWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem wt_add (L R : List Leaf) : wt (L++R)=wt L+wt R := by simp [wt]

theorem forest_append (S T : List ParseTree) : forestWeight (S++T)=forestWeight S+forestWeight T := by
  rw [forestWeight,leaves_append,wt_add]; rfl

private theorem lemma92TriggerWeight_wt_erase (S : List Leaf) : wt (erase S .hash)=wt S := by
  induction S with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [wt,erase,List.filter_cons] using ih

private theorem lemma92TriggerWeight_first_chunk (F : GroupHash) (i c : ℕ) (u v : Label) (Z : List (Bool×ParseTree))
    (h : c+2≤ Z.length) :
    leavesOf ((chunks (parentNode F i u v c) Z (c+2)).take 1)=leavesOf ((Z.take (c+2)).map Prod.snd) := by
  let f:=parentNode F i u v c
  have hq : 1≤ Z.length/(c+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using h)
  have e : (List.range (Z.length/(c+2))).take 1=[0] := by
    apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp at hj
    have hj0 : j=0 := by omega
    subst j; simp
  change leavesOf ((List.map _ (List.range (Z.length/(c+2)))).take 1)=_
  rw [← List.map_take,e]
  simpa [leavesOf,slice] using parent_leaves F i u v c (Z.take (c+2))

theorem grouping_weight (F : GroupHash) (i w c : ℕ) (u v : Label) (P : List ParseTree)
    (A : List Bool) (stack : List ParseTree) (hne : u≠v) (hg : c+2≤ P.length)
    (hfirst : padRho (labels P) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v P A
    forestWeight (G.2.2.2.2.1.drop 1 ++ (G.2.2.2.2.2.2++stack)) +
      forestWeight (slice P 1 (c+2)) =forestWeight (P.drop 1++stack) := by
  let g:=c+2
  let r:=padRho (labels P) A u c v
  let H:=paddedNodes P A i w u c v
  let Z:=payload P A i w u c v
  let Q:=chunks (parentNode F i u v c) Z g
  let R:=tailNodes Z g
  have hr : StrictMono r := rho_strict ..
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels P) A u c v <;> simp [padShift]
  have hz := (payload_spec P A i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hfirst
  have hh : H.length=r P.length := by simp [H,paddedNodes,expand,r]
  have hlen : g≤ Z.length := by
    have := hr.monotone hg
    rw [hfirst,←hh,←hz,List.length_map] at this; exact this
  have weightPrefix (j : ℕ) (hj : j≤ P.length) :
      forestWeight (H.take (r j))=forestWeight (P.take j) := by
    have he:=erased_prefix P r hr h0 i w j hj
    simpa only [forestWeight,lemma92TriggerWeight_wt_erase,H,paddedNodes,r] using congrArg wt he
  have whole : forestWeight H=forestWeight P := by simpa [←hh] using weightPrefix P.length le_rfl
  have first:=lemma92TriggerWeight_first_chunk F i c u v Z hlen
  change leavesOf (Q.take 1)=leavesOf ((Z.take g).map Prod.snd) at first
  rw [List.map_take,hz] at first
  have headWeight : forestWeight (Q.take 1)=forestWeight (P.take g) := by
    change wt (leavesOf (Q.take 1))=_
    rw [first]
    have e:=weightPrefix g hg
    rw [hfirst] at e; exact e
  have allW : forestWeight Q+forestWeight R=forestWeight P := by
    have e:=covered_leaves F i u v c Z
    change leavesOf Q++leavesOf R=leavesOf (Z.map Prod.snd) at e
    rw [hz] at e
    exact (show forestWeight Q+forestWeight R=forestWeight H by simpa [forestWeight,wt_add] using congrArg wt e).trans whole
  have split (S : List ParseTree) : forestWeight (S.take 1)+forestWeight (S.drop 1)=forestWeight S := by
    rw [←forest_append,List.take_append_drop]
  have hpref : forestWeight (P.take g)=forestWeight (P.take 1)+forestWeight (slice P 1 g) := by
    rw [prefix_split P 1 g (by dsimp [g]; omega),forest_append]
  change forestWeight (Q.drop 1++(R++stack))+forestWeight (slice P 1 g)=forestWeight (P.drop 1++stack)
  rw [forest_append,forest_append,forest_append]
  have := split Q
  have := split P
  omega

end ExactPatternStream.SoundProof
end

/- Stage.OccurrenceInduction -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream
open ResidualProof

private theorem lemma92OccurrenceInduction_first_level (F : GroupHash) (P T : List ℕ) : lemma92OccurrenceInduction_First P T (lvl (build F P T) 0) := by
  unfold build
  rw [buildFrom]
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initial_track (F : GroupHash) (P T : List ℕ) {a : ℕ} (h : a∈occ P T) :
    Tracks P.length a (lvl (build F P T) 0) a := by
  let L := lvl (build F P T) 0
  obtain ⟨hp,ht,hA,hRP,hRT,hw⟩ := lemma92OccurrenceInduction_first_level F P T
  change L.P=_ at hp
  change L.T=_ at ht
  change L.AT=_ at hA
  change L.stackP=[] at hRP
  change L.stackT=[] at hRT
  change L.w=1 at hw
  have he := (Finset.mem_filter.mp h).2
  change slice T a (a+P.length)=P at he
  have hlen := congrArg List.length he
  simp [slice] at hlen
  have ha := (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hEnd : a+P.length ≤ T.length := by omega
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  have hr : L.Res=[] := by simp [Level.Res,hRP,leavesOf]
  have htbar : L.Tbar=T.map Leaf.sym := by
    have aux (Z : List ℕ) : Z.flatMap (fun a => [Leaf.sym a])=Z.map Leaf.sym := by
      induction Z with | nil => rfl | cons x xs ih => simp [ih]
    simp [aux,Level.Tbar,ht,hRT,leavesOf,List.flatMap_map,Function.comp_def,ParseTree.leaves]
  have he' : L.e a=a+P.length := by simp [Level.e,hm,hw,hr]
  have htlen : L.Tbar.length=T.length := by simp [htbar]
  change Tracks P.length a L a
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [ht]; omega
  · simp [hA,List.getD_eq_getElem?_getD,show a< T.length+1 by omega]
  · have hh : (P.map (fun a => ParseTree.base (.sym a) true)).take P.length=P.map (fun a => ParseTree.base (.sym a) true) := List.take_of_length_le (by simp)
    simpa [hm,ht,hp,slice,hh] using congrArg (List.map (fun a => ParseTree.base (.sym a) true)) he
  · omega
  · simp [he',hm,hw,hr,slice]
  · have htake : min (a+P.length) T.length=a+P.length := Nat.min_eq_left hEnd
    have hf : erase ((T.map Leaf.sym).take (a+P.length)) .hash=(T.map Leaf.sym).take (a+P.length) := by
      apply List.filter_eq_self.mpr
      intro y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      simp
    simpa [Level.γ,he',htbar,slice,hf,htake]

theorem complete_of_transport (F : GroupHash) (P T : List ℕ)
    (step : let B:=build F P T; ∀ a∈occ P T, ∀ i< topIndex B, ∀ x,
      Tracks P.length a (lvl B i) x → Tracks P.length a (lvl B (i+1)) ((lvl B i).jump x))
    {β : Type*} [DecidableEq β] (fR : List Leaf → β) :
    ∀ a∈occ P T, (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  intro a ha
  have path (j : ℕ) (hj : j ≤ topIndex B) : ∃ x, Tracks P.length a (lvl B j) x := by
    induction j with
    | zero => exact ⟨a,initial_track F P T ha⟩
    | succ j ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      exact ⟨_,step a ha j (show j< topIndex B by omega) x hx⟩
  obtain ⟨x,hx⟩ := path _ le_rfl
  exact accept_tracked F fR P T a x hx

end ExactPatternStream.CompletenessProof
end

/- Stage.SoundEndpoints -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem terminal_candidate {β : Type*} [DecidableEq β] (F : GroupHash) (f : List Leaf → β)
    (P T : List ℕ) (a : ℤ)
    (hres : let B:=build F P T; let L:=lvl B (topIndex B)
      ∀ k≤ L.T.length, L.AT.getD k false=true →
      slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
      f (L.scan k)=f L.Res → L.scan k=L.Res)
    (ha : a∈matchSet F f P T) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    ∃ k∈L.Mi, (L.γ (L.e k):ℤ)-P.length=a := by
  let B:=build F P T
  let L:=lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp ha
  obtain ⟨hr,act,eqs,hash⟩ := Finset.mem_filter.mp hk
  have hk' : k≤ L.T.length := by have := Finset.mem_range.mp hr; exact Nat.lt_succ_iff.mp this
  have hs : L.scan k=L.Res := hres k hk' act eqs hash
  change slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) at eqs
  rw [hc] at eqs
  have hlen := congrArg List.length eqs
  simp [slice,labels,Level.mi] at hlen
  have hfit : k+L.mi≤ L.T.length := by unfold Level.mi; omega
  have hw := (reachable_shape F P T _ le_rfl).2.width
  have htlen := flat_length ParseTree.leaves L.T L.w hw
  have hstart : (k+L.mi)*L.w≤ L.Tbar.length := by
    have h := Nat.mul_le_mul_right L.w hfit
    simpa [Level.Tbar,leavesOf,List.flatMap_append,htlen] using
      h.trans (Nat.le_add_right _ (leavesOf L.stackT).length)
  change slice L.Tbar ((k+L.c)*L.w) ((k+L.c)*L.w+L.Res.length)=L.Res at hs
  rw [hc] at hs
  have hh := congrArg List.length hs
  simp [slice] at hh
  refine ⟨k,⟨⟨hk',act⟩,eqs,?_,hs⟩,?_⟩
  · change (k+L.mi)*L.w+L.Res.length≤ L.Tbar.length; omega
  · change (L.γ ((k+L.c)*L.w+L.Res.length):ℤ)-P.length=a at he
    rw [hc] at he; exact he

theorem initial_candidate (F : GroupHash) (P T : List ℕ) (x : ℕ)
    (hx : x∈(lvl (build F P T) 0).Mi) :
    x∈occ P T ∧ (lvl (build F P T) 0).γ ((lvl (build F P T) 0).e x) = x+P.length := by
  let L:=lvl (build F P T) 0
  have h : L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
      L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1 := by
    unfold L build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨hp,ht,hp',ht',hw⟩ := h
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  obtain ⟨⟨hbound,_⟩,hs,_,_⟩ := hx
  change slice (labels L.T) x (x+L.mi)=slice (labels L.P) 1 (L.mi+1) at hs
  have hraw : (slice T x (x+P.length)).map Label.raw=P.map Label.raw := by
    have hh : (P.map Label.raw).take P.length=P.map Label.raw := List.take_of_length_le (by simp)
    simpa [slice,labels,hm,hp,ht,ParseTree.label,List.map_map,Function.comp_def,hh] using hs
  have he : slice T x (x+P.length)=P := by
    let unraw : Label → ℕ := fun l => match l with | .raw a => a | _ => 0
    simpa [unraw,List.map_map,Function.comp_def] using congrArg (List.map unraw) hraw
  have hlen := congrArg List.length he
  simp [slice] at hlen
  change x≤ L.T.length at hbound
  rw [ht,List.length_map] at hbound
  have hfit : x+P.length≤ T.length := by omega
  have hok : x∈occ P T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he⟩
  exact ⟨hok,(initial_track F P T hok).2.2.2⟩

theorem descend (F : GroupHash) (P T : List ℕ) (a : ℤ)
    (step : let B:=build F P T; ∀ j< topIndex B, ∀ y∈(lvl B (j+1)).Mi,
      ∃ x∈(lvl B j).Mi,(lvl B j).γ ((lvl B j).e x)=(lvl B (j+1)).γ ((lvl B (j+1)).e y))
    (top : let B:=build F P T; let L:=lvl B (topIndex B)
      ∃ k∈L.Mi, (L.γ (L.e k):ℤ)-P.length=a) :
    ∃ x∈occ P T, (x:ℤ)=a := by
  let B:=build F P T
  have down (j : ℕ) (hj : j≤ topIndex B) (y : ℕ) (hy : y∈(lvl B j).Mi)
      (he : ((lvl B j).γ ((lvl B j).e y):ℤ)-P.length=a) :
      ∃ x∈occ P T, (x:ℤ)=a := by
    induction j generalizing y with
    | zero =>
      obtain ⟨hok,hγ⟩ := initial_candidate F P T y hy
      change ((lvl (build F P T) 0).γ _ :ℤ)-P.length=a at he
      rw [hγ] at he
      exact ⟨y,hok,by push_cast at he; omega⟩
    | succ j ih =>
      obtain ⟨x,hx,hγ⟩ := step j (show j< topIndex B by omega) y hy
      exact ih (by omega) x hx (by rw [hγ]; exact he)
  obtain ⟨k,hk,he⟩ := top
  exact down _ le_rfl k hk he

end ExactPatternStream.SoundProof
end

/- Stage.ResidualTransport -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem prepend_residual (S : List ParseTree) (tail : List Leaf) (w a b d : ℕ)
    (hab : a ≤ b) (hb : b ≤ S.length) (hw : ∀ t∈S,t.leaves.length=w) :
    let Y:=leavesOf S++tail
    slice Y (a*w) (b*w+d)=leavesOf (slice S a b) ++ (Y.drop (b*w)).take d := by
  let Y:=leavesOf S++tail
  have habw := Nat.mul_le_mul_right w hab
  have hbw : b*w ≤ (leavesOf S).length := (Nat.mul_le_mul_right w hb).trans_eq
    (flat_length _ _ w hw).symm
  have ha := (flat_take_drop ParseTree.leaves S w a hw).2
  have cut : slice Y (a*w) (b*w)=leavesOf (slice S a b) := by
    unfold slice
    have hp : (b-a)*w  ≤  ((S.drop a).flatMap ParseTree.leaves).length := by
      rw [flat_length _ _ w (fun t ht => hw t (List.mem_of_mem_drop ht)),List.length_drop]
      exact Nat.mul_le_mul_right w (Nat.sub_le_sub_right hb _)
    rw [← Nat.sub_mul]
    change (((leavesOf S++tail).drop (a*w)).take ((b-a)*w))=_
    rw [List.drop_append,Nat.sub_eq_zero_of_le (habw.trans hbw),List.drop_zero]
    change (((S.flatMap ParseTree.leaves).drop (a*w)++tail).take ((b-a)*w))=_
    rw [ha,List.take_append_of_le_length hp]
    exact (flat_take_drop _ _ w (b-a) (fun t ht => hw t (List.mem_of_mem_drop ht))).1
  change slice Y (a*w) (b*w+d)=_
  rw [← cut]
  unfold slice
  rw [show b*w+d-a*w=(b*w-a*w)+d by omega,List.take_add,List.drop_drop,
    show a*w+(b*w-a*w)=b*w by omega]

end ExactPatternStream.CompletenessProof
end

/- Stage.CounterSpace -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterSpace_clog_cost {r : ℕ} (hr : 2≤ r) :
    (Nat.clog 2 r+1:ℕ) ≤ 3 * Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h1 : 1≤ Real.logb 2 r := by
    simpa [Real.logb_self_eq_one h2] using
      Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤ r by exact_mod_cast hr)
  have hn : Nat.clog 2 r≤ Nat.log 2 r+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) r).le
  have hc : (Nat.clog 2 r:ℝ)≤(Nat.log 2 r:ℝ)+1 := by exact_mod_cast hn
  have hl : (Nat.log 2 r:ℝ)≤ Real.logb 2 r := by simpa using Real.natLog_le_logb r 2
  push_cast
  linarith

theorem bit_bound {k r N : ℕ} (hk : 1≤ k) (hr : 2≤ r) (hN : 4≤ N) :
    (((Nat.clog 2 r+1)*slotBits k N:ℕ):ℝ) ≤
      12*((k:ℝ)+Real.logb 2 (Real.logb 2 N))*Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hlogN : 2≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hc : Nat.clog 2 (Nat.log 2 N+1)≤ Nat.log 2 (Nat.log 2 N)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 N))
  have hcast : (Nat.clog 2 (Nat.log 2 N+1):ℝ)≤(Nat.log 2 (Nat.log 2 N):ℝ)+1 := by exact_mod_cast hc
  have hinner : (Nat.log 2 N:ℝ)≤ Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have houter : (Nat.log 2 (Nat.log 2 N):ℝ)≤ Real.logb 2 (Real.logb 2 N) := by
    calc
      _ ≤ Real.logb 2 (Nat.log 2 N:ℝ) := by simpa using Real.natLog_le_logb (Nat.log 2 N) 2
      _ ≤ _ := Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0< Nat.log 2 N by omega)) hinner
  have houter0 : 0≤ Real.logb 2 (Real.logb 2 N) :=
    (show 0≤(Nat.log 2 (Nat.log 2 N):ℝ) by positivity).trans houter
  have hk' : (1:ℝ)≤ k := by exact_mod_cast hk
  have hs : (slotBits k N:ℝ)≤4*((k:ℝ)+Real.logb 2 (Real.logb 2 N)) := by
    unfold slotBits
    push_cast
    linarith
  have ht := lemma92CounterSpace_clog_cost hr
  rw [Nat.cast_mul]
  calc
    _ ≤ (3*Real.logb 2 r)*(4*((k:ℝ)+Real.logb 2 (Real.logb 2 N))) :=
      mul_le_mul ht hs (by positivity) (by linarith [show (0:ℝ)≤(Nat.clog 2 r+1:ℕ) by positivity])
    _ = _ := by ring

theorem counters : ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    (∀ zs : List (ℕ × ℕ), 2 ≤ zs.length → (∀ z ∈ zs, IsCounter k z) →
      IsCounter k (sumK k zs) ∧
      val (sumK k zs) ≤ (zs.map val).sum ∧
      ((zs.map val).sum : ℝ) ≤
        Real.exp ((Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) * (val (sumK k zs) : ℝ) ∧
      ∀ (xs : List ℝ) (θ : ℝ),
        List.Forall₂ (fun z x => (val z : ℝ) ≤ x ∧ x ≤ Real.exp θ * (val z : ℝ)) zs xs →
        (val (sumK k zs) : ℝ) ≤ xs.sum ∧
          xs.sum ≤ Real.exp (θ + (Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) *
            (val (sumK k zs) : ℝ)) ∧
    ∀ r N : ℕ, 2 ≤ r → 4 ≤ N →
      ∃ ev : Evaluator Unit (ℕ × ℕ) (ℕ × ℕ),
        (ev.bits : ℝ) ≤ K * ((k : ℝ) + Real.logb 2 (Real.logb 2 N)) * Real.logb 2 r ∧
        ∀ zs : List (ℕ × ℕ), zs.length = r → (∀ z ∈ zs, IsCounter k z) →
          (zs.map val).sum ≤ N → ev.run () zs = sumK k zs := by
  refine ⟨12,?_⟩
  intro k hk
  constructor
  · intro zs _ hv
    obtain ⟨h1,h2,h3⟩ := sum_spec k zs hv
    exact ⟨h1,h2,h3,sum_propagation k zs hv⟩
  · intro r N hr hN
    obtain ⟨ev,hbits,hrun⟩ := counter_reader k r N
    exact ⟨ev,hbits ▸ bit_bound hk hr hN,hrun⟩

end ExactPatternStream.CounterProof
end

/- Stage.WeightInvariant -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream

private theorem lemma92WeightInvariant_padding_ok (σ m d i w : ℕ) : Accurate σ m d (.padding i w) := by
  simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

private theorem lemma92WeightInvariant_base_ok (σ m : ℕ) (l : Leaf) (a : Bool) : Accurate σ m 0 (.base l a) := by
  cases l <;> simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val,
     Nat.one_lt_two_pow_iff]

private theorem lemma92WeightInvariant_expanded_ok {σ m d : ℕ} (S : List ParseTree) (ρ : ℕ → ℕ) (i w : ℕ)
    (h : ∀ z∈S, Accurate σ m d z) : ∀ z∈expand S ρ (.padding i w), Accurate σ m d z := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact lemma92WeightInvariant_padding_ok ..

private theorem lemma92WeightInvariant_wt_append (x y : List Leaf) : wt (x++y)=wt x+wt y := by simp [wt]

private theorem lemma92WeightInvariant_wt_children (zs : List (Bool×ParseTree)) :
    wt (ParseTree.leavesChildren zs)=(zs.map (fun z => wt z.2.leaves)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z
    simp [ParseTree.leavesChildren,lemma92WeightInvariant_wt_append,ih]

private theorem lemma92WeightInvariant_parent_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i c : ℕ)
    (u v : Label) (G : List (Bool×ParseTree)) (hlen : G.length=c+2)
    (h : ∀ z∈G, Accurate σ m d z.2) :
    Accurate σ m (d+Nat.clog 2 (c+2)) (parentNode (seededF ω) i u v c G) := by
  let k := kCnt σ m
  let zs := G.map fun z => cntOf σ m z.2.label
  let xs := G.map fun z => (wt z.2.leaves:ℝ)
  have hz : zs.length=c+2 := by simpa [zs] using hlen
  have hcnt : ∀ z∈zs, IsCounter k z := by
    intro z hmem
    rcases List.mem_map.mp hmem with ⟨a,ha,rfl⟩
    exact (h a ha).1
  have hre : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp ((d:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) zs xs := by
    dsimp [zs,xs]
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun a ha => (h a ha).2
  obtain ⟨_,h7⟩ := ExactPatternStream.CounterProof.counters
  obtain ⟨hnorm,_,_,hp⟩ := (h7 k hk).1 zs (by omega) hcnt
  have hs := hp xs ((d:ℝ)*(2:ℝ)⁻¹^k) hre
  have hwt : (wt (parentNode (seededF ω) i u v c G).leaves:ℝ)=xs.sum := by
    change (wt (ParseTree.leavesChildren G):ℝ)=_
    rw [lemma92WeightInvariant_wt_children]
    simp [xs,Function.comp_def]
  have hc : cntOf σ m (parentNode (seededF ω) i u v c G).label = sumK k zs := by
    simp [parentNode,seededF,ParseTree.label,cntOf,zs,k,List.map_map,Function.comp_def]
  unfold Accurate
  dsimp only
  rw [hc,hwt]
  refine ⟨hnorm,hs.1,?_⟩
  simpa only [hz,Nat.cast_add,add_mul] using hs.2

theorem parents_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i w : ℕ) (u : Label)
    (c : ℕ) (v : Label) (S : List ParseTree) (A : List Bool) (h : ∀ z∈S, Accurate σ m d z) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1, Accurate σ m (d+Nat.clog 2 (c+2)) z := by
  let ls := labels S
  let H := expand S (padRho ls A u c v) (.padding i w)
  let Z := (pad ls A u c v (.marker i)).2.zip H
  let g := c+2
  intro z hz
  change z∈(List.range (Z.length/g)).map (fun j =>
    parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hj
  have hspan : (j+1)*g≤ Z.length :=
    (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  apply lemma92WeightInvariant_parent_ok ω hk
  · simp only [slice,List.length_take,List.length_drop]
    dsimp [g] at *
    rw [Nat.add_mul,one_mul] at *
    omega
  · intro y hy
    have hz := List.mem_of_mem_drop (List.mem_of_mem_take hy)
    have hh : y.2∈H := by
      exact (List.of_mem_zip hz).2
    exact lemma92WeightInvariant_expanded_ok S _ i w h _ hh

theorem levels_accurate {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (fuel i w d : ℕ)
    (P : List ParseTree) (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : ∀ z∈P, Accurate σ m d z) (ht : ∀ z∈T, Accurate σ m d z) :
    let B := buildFrom (seededF ω) fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (∀ z∈(lvl B j).P, Accurate σ m (d+cost B j) z) ∧
      ∀ z∈(lvl B j).T, Accurate σ m (d+cost B j) z := by
  dsimp only
  induction fuel generalizing i w d P AP T AT RP RT sP sT with
  | zero =>
    intro j hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    simpa [buildFrom,lvl,lastLevel,cost_zero] using And.intro hp ht
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h1 h2
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      cases j with
      | zero => simpa [cost_zero,lvl,List.getD] using And.intro hp ht
      | succ j =>
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj
        have hh := ih _ _ _ _ _ _ _ _ _ _ _ (parents_ok ω hk d i w _ _ _ P AP hp)
          (parents_ok ω hk d i w _ _ _ T AT ht) j hj
        simpa only [cost_tail,← Nat.add_assoc,lvl,List.getD,List.getElem?_cons_succ] using hh

theorem initial_ok (σ m : ℕ) (P T : List ℕ) :
    (∀ z∈(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)), Accurate σ m 0 z) ∧
    ∀ z∈T.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
  have h (S : List ℕ) : ∀ z∈S.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact lemma92WeightInvariant_base_ok ..
  refine ⟨?_,h T⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact lemma92WeightInvariant_base_ok ..
  · exact h P z hz

end ExactPatternStream.WeightProof
end

/- Stage.Weights -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

theorem comparable {σ : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length) (_hmn : P.length≤ T.length)
    (_hn : T.length≤2*P.length) (ω : Seeds σ P.length) :
    let B := seededBuild P T ω
    ∀ i≤ topIndex B, ∀ u∈(lvl B i).P, ∀ v∈(lvl B i).T, u.label=v.label →
      (wt u.leaves:ℝ)/2≤(wt v.leaves:ℝ) ∧ (wt v.leaves:ℝ)≤2*(wt u.leaves:ℝ) := by
  let m := P.length
  let B := seededBuild P T ω
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hclog : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  obtain ⟨hp,ht⟩ := initial_ok σ m (rawStr P) (rawStr T)
  have hh := levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true) _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have hnB : B≠[] := by dsimp [B,seededBuild,build]; apply buildFrom_ne_nil
  dsimp only
  intro i hi u hu v hv he
  have hlt : i< B.length := by
    have hl := List.length_pos_iff.mpr hnB
    change i≤ B.length-1 at hi
    omega
  have hraw : ∀ j< B.length,
      (∀ z∈(lvl B j).P, Accurate σ m (cost B j) z) ∧ ∀ z∈(lvl B j).T, Accurate σ m (cost B j) z := by
    simpa only [B,seededBuild,build,m,Nat.zero_add] using hh
  obtain ⟨up,ut⟩ := hraw i hlt
  obtain ⟨_,ulo,uhi⟩ := up u hu
  obtain ⟨_,vlo,vhi⟩ := ut v hv
  have hfac := exp_bound (cost_bound P T ω hm hi)
  rw [he] at ulo uhi
  have hmul := mul_le_mul_of_nonneg_right hfac
    (show (0:ℝ)≤(val (cntOf σ m v.label):ℝ) by positivity)
  constructor <;> linarith

end ExactPatternStream.WeightProof
end

/- Stage.CandidateWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92CandidateWeight_add_weight (X Y : List Leaf) : wt (X++Y)=wt X+wt Y := by simp [wt]

theorem weight_lists (P T : List ParseTree) (hs : labels P=labels T)
    (hw : ∀ p∈P, ∀ t∈T, p.label=t.label → wt p.leaves ≤ 2*wt t.leaves) :
    wt (leavesOf P) ≤ 2*wt (leavesOf T) := by
  induction P generalizing T with
  | nil => simp [leavesOf,wt]
  | cons p ps ih =>
    cases T with
    | nil => simp [labels] at hs
    | cons t ts =>
      obtain ⟨he,hs'⟩ := List.cons.inj hs
      have ha:=hw p (by simp) t (by simp) he
      have hb:=ih ts hs' (fun p hp t ht => hw p (by simp [hp]) t (by simp [ht]))
      change wt (p.leaves++leavesOf ps)≤2*wt (t.leaves++leavesOf ts)
      rw [lemma92CandidateWeight_add_weight,lemma92CandidateWeight_add_weight]; omega

theorem candidate_weight {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j x : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) (hx : x∈(lvl (seededBuild P T ω) j).Mi) :
    let L:=lvl (seededBuild P T ω) j
    remaining L ≤ 2*wt (slice L.Tbar (x*L.w) (L.e x)) := by
  let B:=seededBuild P T ω
  let L:=lvl B j
  obtain ⟨⟨hxl,_⟩,he,_,hr⟩:=hx
  change slice (labels L.T) x (x+L.mi)=slice (labels L.P) 1 (L.mi+1) at he
  change x≤ L.T.length at hxl
  have hlen:=congrArg List.length he
  simp [slice,labels,Level.mi] at hlen
  have hend : x+L.mi≤ L.T.length := by unfold Level.mi; omega
  let U:=slice L.T x (x+L.mi)
  have htake : (L.P.drop 1).take L.mi=L.P.drop 1 := List.take_of_length_le (by simp [Level.mi])
  have hmap : labels (L.P.drop 1)=labels U := by
    have hP : slice L.P 1 (L.mi+1)=L.P.drop 1 := by simpa only [slice,Nat.add_sub_cancel] using htake
    have maps (S : List ParseTree) (i j : ℕ) : slice (labels S) i j=labels (slice S i j) := by simp [slice,labels]
    simpa only [maps,hP,U] using he.symm
  have hw := WeightProof.comparable P T hm hmn hn ω j hj
  have hh := weight_lists (L.P.drop 1) U hmap (by
    intro p hp t ht heq
    have ht' : t∈L.T := List.mem_of_mem_drop (List.mem_of_mem_take ht)
    have hreal := (hw p (List.mem_of_mem_drop hp) t ht' heq).1
    exact_mod_cast (show (wt p.leaves:ℝ)≤2*(wt t.leaves:ℝ) by linarith))
  have hshape := (reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj).2
  have hpart := prepend_residual L.T (leavesOf L.stackT) L.w x (x+L.mi) L.Res.length (by omega) hend hshape.width
  have htotal : L.Tbar=leavesOf L.T++leavesOf L.stackT := leaves_append ..
  change slice L.Tbar ((x+L.mi)*L.w) ((x+L.mi)*L.w+L.Res.length)=L.Res at hr
  rw [htotal] at hr
  simp only [slice,Nat.add_sub_cancel_left] at hr
  change slice (leavesOf L.T++leavesOf L.stackT) (x*L.w) (L.e x)=leavesOf U++_ at hpart
  rw [hr,←htotal] at hpart
  change remaining L≤2*wt (slice L.Tbar (x*L.w) (L.e x))
  rw [hpart,remaining,lemma92CandidateWeight_add_weight,lemma92CandidateWeight_add_weight]
  omega

theorem depth_budget {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) : j≤ bigL σ P.length := by
  apply le_trans _ (WeightProof.cost_bound P T ω hm hj)
  unfold WeightProof.cost
  calc
    j = ∑ _i ∈ Finset.range j, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.clog_pos (by decide) (by omega))

end ExactPatternStream.SoundProof
end

/- Stage.MassBalance -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92MassBalance_consumed_cons (L : Level) (B : List Level) (j : ℕ) :
    consumed (L::B) (j+1)=wt L.V'+consumed B j := by
  rw [consumed,Finset.sum_range_succ']; simp [consumed,lvl,List.getD,Nat.add_comm]

private theorem lemma92MassBalance_base {P sP : List ParseTree} (L : Level) (B : List Level) (hp : L.P=P) (hr : L.stackP=sP) :
      remaining (lvl (L::B) 0)+consumed (L::B) 0=forestWeight (P.drop 1++sP) := by
    simp [lvl,List.getD,consumed,remaining,Level.Res,forestWeight,leaves_append,hp,hr]

private theorem lemma92MassBalance_local_balance (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B := buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< B.length, remaining (lvl B j)+consumed B j=forestWeight (P.drop 1++sP) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro j hj
    have : j=0 := by simpa [buildFrom] using hj
    subst j; apply lemma92MassBalance_base <;> rfl
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; apply lemma92MassBalance_base <;> rfl
    · intro j hj; have : j=0 := by simpa using hj
      subst j; apply lemma92MassBalance_base <;> rfl
    · obtain ⟨huv,hg,hr,hz,ho⟩ := pattern_boundary F i w P A h0 h1 hl hs
      intro j hj
      cases j with
      | zero => apply lemma92MassBalance_base <;> rfl
      | succ j =>
        have hj' := Nat.lt_of_succ_lt_succ hj
        have hb := ih _ _ _ _ _ _ _ _ _ _ hz ho j hj'
        have hstep:=grouping_weight F i w _ _ _ P A sP huv hg hr
        rw [lemma92MassBalance_consumed_cons]
        change remaining _ + (forestWeight (slice P 1 _) + consumed _ j)=_
        rw [Nat.add_comm (forestWeight _) (consumed _ j), ←Nat.add_assoc]
        exact (congrArg (· + _) hb).trans hstep

theorem mass_balance (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    remaining (lvl (build F P T) j)+consumed (build F P T) j=P.length := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hm (S : List ℕ) : forestWeight (S.map fun a => ParseTree.base (.sym a) true)=S.length := by
    induction S with
    | nil => rfl
    | cons y ys ih =>
      change wt ([Leaf.sym y]++leavesOf _) = _
      rw [wt_add]; change 1+forestWeight (_ : List ParseTree)=_
      rw [ih]; simp [Nat.add_comm]
  have h:=lemma92MassBalance_local_balance F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj'
  simpa [hm,build] using h

end ExactPatternStream.SoundProof
end

/- Stage.SeedReservationRate -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_reservation_rate (k cw : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3 ≤ n → 1 ≤ m → m ≤ n → 1 ≤ σ → σ ≤ n^k →
      let w := cw*ell n
      let q := hashQ (hashB σ m)
      let g := w/(2*q)
      ((((68*bigL σ m)/g+1)*w : ℕ) : ℝ) ≤ C*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨D,parameters⟩ := packed_parameter_bounds k
  obtain ⟨H,wordCost⟩ := MainProof.one_word_cost
  refine ⟨272*D*D+cw*H,?_⟩
  intro n m σ hn hm lengths symbol alphabet w q g
  let bits := 68*bigL σ m
  have groupCost : (bits/g+1)*w ≤ 4*q*bits+w := by
    by_cases hq : 0 < q
    · by_cases enough : 2*q ≤ w
      · exact (word_groups 1 q w bits hq enough (Nat.one_le_two_pow)).2.2.2
      · have zero : g=0 := Nat.div_eq_of_lt (by omega)
        simp [zero]
    · have zero : g=0 := by simp [g,show q=0 by omega]
      simp [zero]
  obtain ⟨big,hash,_⟩ := parameters n m σ hn hm lengths symbol alphabet
  have field : q ≤ hashB σ m := Nat.div_le_self _ _
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have qbound : (q:ℝ) ≤ (D:ℝ)*y := (show (q:ℝ) ≤ (hashB σ m:ℝ) by exact_mod_cast field).trans hash
  have prod := mul_le_mul big qbound (Nat.cast_nonneg q) ((Nat.cast_nonneg _).trans big)
  have work : (w:ℝ) ≤ (cw:ℝ)*((H:ℝ)*x*y) := by
    simpa only [w,Nat.cast_mul] using mul_le_mul_of_nonneg_left (wordCost n hn) (Nat.cast_nonneg cw)
  have charge : (((bits/g+1)*w : ℕ):ℝ) ≤ (4:ℝ)*q*(68*(bigL σ m:ℝ))+w := by
    exact_mod_cast groupCost
  apply charge.trans
  push_cast
  change (4:ℝ)*q*(68*(bigL σ m:ℝ))+w ≤ (272*(D:ℝ)*D+cw*H)*x*y
  change (bigL σ m:ℝ)*q ≤ ((D:ℝ)*x)*((D:ℝ)*y) at prod
  linarith only [show 272*((bigL σ m:ℝ)*q) ≤ 272*(((D:ℝ)*x)*((D:ℝ)*y)) from
    mul_le_mul_of_nonneg_left prod (by norm_num),work]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ConullMachine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory

theorem representative_run {w : ℕ} (Q : Program) (c : Config w) (t : ℕ)
    (G : Set (ℕ → BitVec w)) (full : ProbAtLeast (coinMeasure w) G 1)
    (ω : ℕ→BitVec w) :
    ∃ η∈G,run Q η c t=run Q ω c t := by
  obtain ⟨η,h,same⟩:=extend_full_measure ω (c.coinPos+t) G full
  exact ⟨η,h,run_coin_prefix Q ω η c t same⟩

theorem representative_feed {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (j : ℕ)
    (G : Set (ℕ → BitVec w)) (full : ProbAtLeast (coinMeasure w) G 1)
    (ω : ℕ→BitVec w) (c : Config w) (hc : streamState Q P T ω j=some c) (t : ℕ) :
    let e:=feed c [(streamWords P T).getD j 0]
    ∃ η∈G,streamState Q P T η j=some c ∧ run Q η e t=run Q ω e t := by
  let e:=feed c [(streamWords P T).getD j 0]
  obtain ⟨M,stable⟩:=stream_stable Q P T ω hc
  obtain ⟨η,h,same⟩:=extend_full_measure ω (max M (e.coinPos+t)) G full
  exact ⟨η,h,stable η (fun i hi=> same i (hi.trans_le (le_max_left ..))),
    run_coin_prefix Q ω η e t (fun i hi=> same i (hi.trans_le (le_max_right ..)))⟩

theorem resource_and_timing_every_tape {w σ : ℕ} (Q : Program) (P T : List (Fin σ))
    (B : ℝ) (N : ℕ) (count : ℕ→ℕ) (G : Set (ℕ→BitVec w))
    (full : ProbAtLeast (coinMeasure w) G 1)
    (header : ∀ η∈G,∀ t,(spaceBits w (run Q η (startConfig w P T) t):ℝ)≤ B)
    (body : ∀ η∈G,∀ j< N,∀ c,streamState Q P T η j=some c →
      ∀ t,(spaceBits w (run Q η (feed c [(streamWords P T).getD j 0]) t):ℝ)≤ B)
    (timing : ∀ η∈G,∀ j≤ N,∀ c,streamState Q P T η j=some c → c.output.length=count j) :
    (∀ ω t,(spaceBits w (run Q ω (startConfig w P T) t):ℝ)≤ B) ∧
    (∀ ω,∀ j< N,∀ c,streamState Q P T ω j=some c →
      ∀ t,(spaceBits w (run Q ω (feed c [(streamWords P T).getD j 0]) t):ℝ)≤ B) ∧
    ∀ (ω : ℕ→BitVec w),∀ j≤ N,∀ c,streamState Q P T ω j=some c → c.output.length=count j := by
  refine ⟨?_,?_,?_⟩
  · intro ω t
    obtain ⟨η,h,same⟩:=representative_run Q (startConfig w P T) t G full ω
    rw [←same]; exact header η h t
  · intro ω j hj c hc t
    obtain ⟨η,h,done,same⟩:=representative_feed Q P T j G full ω c hc t
    rw [←same]; exact body η h j hj c done t
  · intro ω j hj c hc
    obtain ⟨η,h,done,_⟩:=representative_feed Q P T j G full ω c hc 0
    exact timing η h j hj c done

end ExactPatternStream.MachineProof
end

/- Stage.FinalCharge -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory

theorem written_before_complete {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c d : Config w)
    (completed : complete Q ω c=some d) (t : ℕ) : (run Q ω c t).written⊆d.written := by
  have done : complete Q ω (run Q ω c t)=some d := (complete_run Q ω c t).trans completed
  obtain ⟨_,k,hk⟩:=(complete_iff Q ω _ _).mp done
  exact hk ▸ PackedRAM.run_written_mono Q ω _ (Nat.zero_le k)

theorem completed_prefix_written {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (ω : ℕ→BitVec w)
    {N : ℕ} {d : Config w} (done : streamState Q P T ω N=some d) (j : ℕ) (hj : j ≤ N) :
    ∃ c,streamState Q P T ω j=some c ∧ c.written⊆d.written := by
  induction N generalizing d j with
  | zero =>
    obtain rfl : j=0 := by omega
    exact ⟨d,done,Finset.Subset.rfl⟩
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact ⟨d,done,Finset.Subset.rfl⟩
    · rw [streamState] at done
      cases mid : streamState Q P T ω N with
      | none => simp [mid] at done
      | some m =>
        simp only [mid,Option.bind_some] at done
        obtain ⟨c,hc,sub⟩:=ih mid j (by omega)
        exact ⟨c,hc,sub.trans (written_before_complete Q ω _ d done 0)⟩

theorem final_dominates_feeds {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (ω : ℕ→BitVec w)
    (N : ℕ) (d : Config w) (done : streamState Q P T ω N=some d) :
    (∀ t,(run Q ω (startConfig w P T) t).written⊆d.written) ∧
    ∀ j < N,∀ c,streamState Q P T ω j=some c → ∀ t,
      (run Q ω (feed c [(streamWords P T).getD j 0]) t).written⊆d.written := by
  constructor
  · intro t
    obtain ⟨c,hc,sub⟩:=completed_prefix_written Q P T ω done 0 (by omega)
    exact (written_before_complete Q ω _ c hc t).trans sub
  · intro j hj c hc t
    obtain ⟨m,hm,sub⟩:=completed_prefix_written Q P T ω done (j+1) (by omega)
    rw [streamState,hc,Option.bind_some] at hm
    exact (written_before_complete Q ω _ m hm t).trans sub

theorem all_clocks_of_final_charge {w σ : ℕ} (Q : Program) (P T : List (Fin σ))
    (N : ℕ) (B : ℝ) (count : ℕ→ℕ) (G : Set (ℕ→BitVec w)) (full : ProbAtLeast (coinMeasure w) G 1)
    (last : ∀ ω∈G,∃ d,streamState Q P T ω N=some d ∧ (spaceBits w d:ℝ)≤ B)
    (time : ∀ ω∈G,∀ j ≤ N,∀ c,streamState Q P T ω j=some c → c.output.length=count j) :
    (∀ (ω : ℕ→BitVec w) t,(spaceBits w (run Q ω (startConfig w P T) t):ℝ)≤ B) ∧
    (∀ (ω : ℕ→BitVec w),∀ j < N,∀ c,streamState Q P T ω j=some c → ∀ t,
        (spaceBits w (run Q ω (feed c [(streamWords P T).getD j 0]) t):ℝ)≤ B) ∧
    (∀ (ω : ℕ→BitVec w),∀ j ≤ N,∀ c,streamState Q P T ω j=some c → c.output.length=count j) ∧
    ProbAtLeast (coinMeasure w) {ω | ∀ j ≤ N,(streamState Q P T ω j).isSome} 1 := by
  have price (a d : Config w) (sub : a.written⊆d.written) (cap : (spaceBits w d:ℝ)≤ B) :
      (spaceBits w a:ℝ)≤ B := by
    apply le_trans _ cap
    exact_mod_cast Nat.mul_le_mul_left w (Finset.card_le_card sub)
  obtain ⟨header,body,times⟩:=resource_and_timing_every_tape Q P T B N count G full (by
    intro ω hω t
    obtain ⟨d,done,cap⟩:=last ω hω
    exact price _ d ((final_dominates_feeds Q P T ω N d done).1 t) cap) (by
    intro ω hω j hj c hc t
    obtain ⟨d,done,cap⟩:=last ω hω
    exact price _ d ((final_dominates_feeds Q P T ω N d done).2 j hj c hc t) cap) time
  obtain ⟨A,meas,sub,mass⟩:=full
  refine ⟨header,body,times,A,meas,?_,mass⟩
  intro ω hω j hj
  obtain ⟨d,done,_⟩:=last ω (sub hω)
  obtain ⟨c,hc,_⟩:=completed_prefix_written Q P T ω done j hj
  simp [hc]

end ExactPatternStream.MachineProof
end

/- Stage.FirstReturnSpace -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory

theorem full_coin_event_of_ae {w : ℕ} (G : Set (ℕ → BitVec w))
    (all : ∀ᵐ ω ∂coinMeasure w, ω ∈ G) : ProbAtLeast (coinMeasure w) G 1 := by
  letI : IsProbabilityMeasure (coinMeasure w) := by unfold coinMeasure; infer_instance
  have null : coinMeasure w Gᶜ = 0 := ae_iff.mp all
  obtain ⟨S,covers,meas,zero⟩ := exists_measurable_superset_of_null null
  refine ⟨Sᶜ,meas.compl,fun ω away => ?_,?_⟩
  · by_contra bad
    exact away (covers bad)
  · rw [measure_compl meas (measure_ne_top _ _),measure_univ,zero,tsub_zero]

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternChange -/
section
universe u

namespace ExactPatternStream.ImplementationProof

theorem canonical_first_change {α : Type u} [DecidableEq α]
    (P : List α) (hm : 1 ≤ P.length)
    (nonconstant : P ≠ List.replicate P.length (P[0]'hm)) :
    let head := P[0]'hm
    let j := P.findIdx (fun a => decide (a ≠ head))
    ∃ (live : j < P.length), 0 < j ∧ P[j] ≠ head ∧
      (∀ i, (hi : i < j) → P[i]'(Nat.lt_trans hi live) = head) ∧
      ∀ r, (hr : r < P.length) → P[r] ≠ head →
        (∀ i, (hi : i < r) → P[i]'(Nat.lt_trans hi hr) = head) → r = j := by
  intro head j
  let pred := fun a => decide (a ≠ head)
  have live : j < P.length := by
    apply Classical.byContradiction
    intro h
    have cap : j ≤ P.length := List.findIdx_le_length
    have eq : P.findIdx pred = P.length := by change j = _; omega
    apply nonconstant
    apply List.eq_replicate_of_mem
    intro x hx
    have hx' := List.findIdx_eq_length.mp eq x hx
    simpa [pred, head] using hx'
  have spec := (List.findIdx_eq (p := pred) (xs := P) live).mp (show P.findIdx pred = j from rfl)
  have different : P[j] ≠ head := by simpa [pred] using spec.1
  have same (i : Nat) (hi : i < j) : P[i]'(Nat.lt_trans hi live) = head := by
    simpa [pred] using spec.2 i hi
  have positive : 0 < j := by
    apply Classical.byContradiction
    intro h
    have zero : j=0 := by omega
    exact different (by simp [zero,head])
  refine ⟨live,positive,different,same,?_⟩
  intro r hr diff earlier
  exact ((List.findIdx_eq (p := pred) (xs := P) hr).mpr
    ⟨by simpa [pred] using diff,fun i hi => by simpa [pred] using earlier i hi⟩).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem trained_parent_space (k cw : ℕ) : ∃ K : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    ∀ height,height≤ topIndex (seededBuild P T seed) → ∀ c : Config (cw*ell T.length),
      c.written⊆trainedParentArena (cw*ell T.length) σ P.length T.length (seededBuild P T seed) height →
      (spaceBits (cw*ell T.length) c:ℝ)≤ K*Real.logb 2 T.length*Real.logb 2 (Real.logb 2 T.length) := by
  obtain ⟨S,reserve⟩:=seed_reservation_rate k cw
  obtain ⟨E,records⟩:=count_records_rate k
  obtain ⟨H,word⟩:=MainProof.one_word_cost
  refine ⟨S+E+516*cw*H,?_⟩
  intro σ P T seed hm mn hn alphabet height live c inside
  let n:=T.length
  let m:=P.length
  let w:=cw*ell n
  let pairs:=68*bigL σ m
  let g:=w/(2*hashQ (hashB σ m))
  let bits:=trainedHeapBits σ m n (seededBuild P T seed) height
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hs:=reserve n m σ hn hm mn σpos alphabet
  have hr:=records P T seed hn hm mn alphabet height live
  change (bits:ℝ)≤ _ at hr
  have hw:=mul_le_mul_of_nonneg_left (word n hn) (Nat.cast_nonneg (516*cw))
  have charge:=guarded_arena_charge (c:=c) inside
  change spaceBits w c≤(pairs/g+1)*w+bits+516*w at charge
  calc
    _ ≤ (((pairs/g+1)*w+bits+516*w:ℕ):ℝ) := by exact_mod_cast charge
    _ ≤ _ := by
      change (((pairs/g+1)*w:ℕ):ℝ)≤ _ at hs
      dsimp only [w,n] at hs hr hw ⊢
      push_cast at hs hr hw ⊢
      linarith only [hs,hr,hw]

end ExactPatternStream.ImplementationProof
end

/- Stage.SoundEvents -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

theorem all_candidates {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (localGood : LocalEvent (seededBuild P T ω) ((P.length:ℝ)/(4*bigL σ P.length))) :
    let B:=seededBuild P T ω
    ∀ j< topIndex B, ∀ y∈(lvl B (j+1)).Mi, Implication20 (lvl B j) (lvl B (j+1)) y := by
  let B:=seededBuild P T ω
  let b:=bigL σ P.length
  let τ:=(P.length:ℝ)/(4*b)
  dsimp only
  intro j hj y hy
  let r:=j+1
  let L:=lvl B r
  have hd : r≤ topIndex B := hj
  have hb := depth_budget P T ω hm r hd
  have hb' : (r:ℝ)≤ b := by exact_mod_cast hb
  have hb1 : (1:ℝ)≤ b := by have : 1≤ b := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hb; exact_mod_cast this
  have ht : 0≤ τ := by positivity
  have hden : (4*(b:ℝ))*τ=P.length := by dsimp [τ]; field_simp
  obtain ⟨light,heavy⟩:=localGood r (by dsimp [r]; omega) hd
  by_cases existsHeavy : ∃ i< r, (lvl B i).IsHeavy τ
  · exact heavy existsHeavy y hy.1
  apply light y ⟨hy.1,hy.1.1,hy.2.2.1,?_⟩
  have cost : (consumed B r:ℝ)≤ r*(2*τ) := by
    unfold consumed; push_cast
    calc
      _ ≤ ∑ _i ∈ Finset.range r, 2*τ := Finset.sum_le_sum (fun i hi => by
        have hi' := Finset.mem_range.mp hi
        exact le_of_lt (lt_of_not_ge (fun h => existsHeavy ⟨i,hi',h⟩)))
      _ = _ := by simp
  have hm' := mass_balance (seededF ω) (rawStr P) (rawStr T) r hd
  have balance : (remaining L:ℝ)+(consumed B r:ℝ)=P.length := by
    exact_mod_cast (show remaining L+consumed B r=P.length by simpa [L,B,seededBuild,rawStr] using hm')
  have hw := candidate_weight P T ω hm hmn hn r y hd hy
  have textw : (remaining L:ℝ) ≤ 2*(wt (slice L.Tbar (y*L.w) (L.e y)):ℝ) := by exact_mod_cast hw
  change τ ≤ (wt (slice L.Tbar (y*L.w) (L.e y)):ℝ)
  nlinarith [mul_le_mul_of_nonneg_right hb' ht,mul_le_mul_of_nonneg_right hb1 ht]

theorem sound_on_events {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length × ZMod p)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (down : ReverseStep (seededBuild P T s.1))
    (good : LocalEvent (seededBuild P T s.1) ((P.length:ℝ)/(4*bigL σ P.length)))
    (res : ResidualEvent P T s) : seededMatch P T s ⊆ occZ P T := by
  let B:=seededBuild P T s.1
  have hf:=all_candidates P T s.1 hm hmn hn good
  intro a ha
  have top:=terminal_candidate (seededF s.1) (fR s.2) (rawStr P) (rawStr T) a res ha
  obtain ⟨x,hx,eqn⟩:=descend (seededF s.1) (rawStr P) (rawStr T) a (by
    dsimp only
    intro j hj y hy
    obtain ⟨⟨x,hu,hj'⟩,hall⟩:=down j hj y hy (hf j hj y hy)
    exact ⟨x,hall x hu hj'⟩) top
  exact Finset.mem_image.mpr ⟨x,MainProof.raw_occ P T ▸ hx,eqn⟩

end ExactPatternStream.SoundProof
end

/- Stage.UnaryCompleteness -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem complete_at_height_zero {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β)
    (P T : List ℕ) (hz : topIndex (build F P T)=0) : ∀ a∈occ P T, (a:ℤ)∈matchSet F fR P T := by
  apply complete_of_transport
  dsimp only
  intro a ha i hi
  omega

theorem unary_height (F : GroupHash) (m c : ℕ) (T : List ℕ) :
    topIndex (build F (List.replicate m c) T)=0 := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold build
    rw [buildFrom]
    simp [labels,runLength,ParseTree.label,List.getD,topIndex,List.replicate_succ,List.takeWhile_replicate]

end ExactPatternStream.CompletenessProof
end

/- Stage.TerminalPublicExact -/
section
namespace ExactPatternStream.MachineProof
open SoundProof CompletenessProof

theorem terminal_root_seeded_exact {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (ht : topIndex (seededBuild P T seed)=0) : seededMatch P T (seed,a)=occZ P T := by
  let B := seededBuild P T seed
  let F := seededF seed
  let L := lvl B 0
  have stack : L.stackP=[] := by
    change (lvl (build F (rawStr P) (rawStr T)) 0).stackP=[]
    unfold build
    rw [buildFrom]
    dsimp only
    split_ifs <;> rfl
  have residual : L.Res=[] := by simp [Level.Res,stack,leavesOf]
  have check : ResidualEvent P T (seed,a) := by
    change ∀ k≤(lvl B (topIndex B)).T.length, _
    change topIndex B=0 at ht
    rw [ht]
    intro k _ _ _ _
    change L.scan k=L.Res
    simp [Level.scan,residual,slice]
  apply Finset.Subset.antisymm
  · apply sound_on_events P T (seed,a) hm hmn hn _ _ check
    · intro i hi
      change i< topIndex B at hi
      change topIndex B=0 at ht
      omega
    · intro i hp hi
      change i≤ topIndex B at hi
      change topIndex B=0 at ht
      omega
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact complete_at_height_zero F (fR a) (rawStr P) (rawStr T) ht v
      ((MainProof.raw_occ P T).symm ▸ hv)

theorem homogeneous_seeded_exact {σ p : ℕ} (P T : List (Fin σ)) (x : Fin σ)
    (constant : P=List.replicate P.length x) (seed : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    seededMatch P T (seed,a)=occZ P T := by
  apply terminal_root_seeded_exact P T seed a hm hmn hn
  have raw : rawStr P=List.replicate P.length x.val := by
    have eq := congrArg rawStr constant
    simpa [rawStr] using eq
  change topIndex (build (seededF seed) (rawStr P) (rawStr T))=0
  rw [raw]
  exact unary_height _ _ _ _

end ExactPatternStream.MachineProof
end

/- Stage.ConullSeed -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory

private theorem lemma92ConullSeed_measurable_cylinder {w : ℕ} (N : ℕ) (v : Fin N→BitVec w) :
    MeasurableSet (lemma92ConullSeed_prefixCylinder N v) := by
  have eqn : lemma92ConullSeed_prefixCylinder N v=⋂ i : Fin N, (fun η : ℕ→BitVec w=> η i) ⁻¹' {v i} := by
    ext η; simp [lemma92ConullSeed_prefixCylinder]
  rw [eqn]
  exact MeasurableSet.iInter (fun i=>(measurable_pi_apply i.val) MeasurableSet.of_discrete)

theorem measurable_of_finite_prefix {w : ℕ} (S : Set (ℕ→BitVec w))
    (witness : ∀ ω∈S,∃ N,∀ η : ℕ→BitVec w,(∀ i< N,η i=ω i) → η∈S) :
    MeasurableSet S := by
  classical
  let region (N : ℕ) (v : Fin N→BitVec w) :=
    if lemma92ConullSeed_prefixCylinder N v⊆S then lemma92ConullSeed_prefixCylinder N v else ∅
  have sub (N : ℕ) (v : Fin N→BitVec w) : region N v⊆S := by
    dsimp [region]; split <;> simp_all
  have cover : S=⋃ N,⋃ v : Fin N→BitVec w,region N v := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro inS
      obtain ⟨N,rep⟩:=witness ω inS
      let v : Fin N→BitVec w:=fun i=> ω i
      have lies : lemma92ConullSeed_prefixCylinder N v⊆S := fun η h=> rep η (fun i hi=> h ⟨i,hi⟩)
      exact ⟨N,v,by simp only [region,if_pos lies]; exact fun _=> rfl⟩
    · rintro ⟨N,v,yes⟩; exact sub N v yes
  rw [cover]
  apply MeasurableSet.iUnion; intro N
  apply MeasurableSet.iUnion; intro v
  dsimp only [region]; split <;> first | exact lemma92ConullSeed_measurable_cylinder _ _ | exact MeasurableSet.empty

theorem output_event {w σ : ℕ} (Q : Program) (P T : List (Fin σ)) (N : ℕ)
    (A : Set (List ℕ)) :
    MeasurableSet {ω : ℕ→BitVec w | ∃ c,streamState Q P T ω N=some c ∧ c.output∈A} := by
  apply measurable_of_finite_prefix
  rintro ω ⟨c,h,yes⟩
  obtain ⟨k,hs⟩:=stream_stable Q P T ω h
  exact ⟨k,fun η same=>⟨c,hs η same,yes⟩⟩

theorem repair_final_coupling {w σ : ℕ} {S : Type*} [Inhabited S]
    (Q : Program) (P T : List (Fin σ)) (N : ℕ) (answer : S→List ℕ)
    (Φ : (ℕ→BitVec w)→S) (G : Set (ℕ→BitVec w)) (meas : MeasurableSet G)
    (mass : coinMeasure w G=1) (law : ∀ E : Set S,MeasurableSet (Φ ⁻¹' E))
    (correct : ∀ η∈G,∀ c,streamState Q P T η N=some c → c.output=answer (Φ η)) :
    ∃ Ψ : (ℕ→BitVec w)→S,
      (∀ E : Set S,MeasurableSet (Ψ ⁻¹' E) ∧ coinMeasure w (Ψ ⁻¹' E)=coinMeasure w (Φ ⁻¹' E)) ∧
      (∀ ω∈G,Ψ ω=Φ ω) ∧
      ∀ ω c,streamState Q P T ω N=some c → c.output=answer (Ψ ω) := by
  classical
  let μ:=coinMeasure w
  letI : IsProbabilityMeasure μ := by unfold μ coinMeasure; infer_instance
  have prob : ProbAtLeast μ G 1 := ⟨G,meas,Set.Subset.rfl,mass.ge⟩
  let pick (out : List ℕ) : S :=
    if h : ∃ s : S,out=answer s then Classical.choose h else default
  have pick_ok (out : List ℕ) (h : ∃ s : S,out=answer s) : out=answer (pick out) := by
    simp only [pick,dif_pos h]; exact Classical.choose_spec h
  let fallback (ω : ℕ→BitVec w) : S := ((streamState Q P T ω N).map (fun c=> pick c.output)).getD default
  have fb_meas (E : Set S) : MeasurableSet (fallback ⁻¹' E) := by
    let completeSet : Set (ℕ→BitVec w) := {ω | ∃ c,streamState Q P T ω N=some c ∧ c.output∈(Set.univ : Set (List ℕ))}
    let accept : Set (ℕ→BitVec w) := {ω | ∃ c,streamState Q P T ω N=some c ∧ pick c.output∈E}
    have ma : MeasurableSet accept := output_event Q P T N (pick ⁻¹' E)
    have md : MeasurableSet completeSet := output_event Q P T N Set.univ
    have iden : fallback ⁻¹' E=accept∪(if default∈E then completeSetᶜ else ∅) := by
      ext ω
      cases h : streamState Q P T ω N with
      | none => by_cases he : default∈E <;> simp [fallback,accept,completeSet,h,he]
      | some c => by_cases he : default∈E <;> simp [fallback,accept,completeSet,h,he]
    rw [iden]; split <;> exact ma.union (by first | exact md.compl | exact MeasurableSet.empty)
  let Ψ (ω : ℕ→BitVec w) := if ω∈G then Φ ω else fallback ω
  refine ⟨Ψ,?_,fun ω h=> if_pos h,?_⟩
  · intro E
    have sets : Ψ ⁻¹' E=(G∩Φ ⁻¹' E)∪(Gᶜ∩fallback ⁻¹' E) := by
      ext ω; by_cases h : ω∈G <;> simp [Ψ,h]
    refine ⟨sets ▸ (meas.inter (law E)).union (meas.compl.inter (fb_meas E)),measure_congr ?_⟩
    have ag : G∈MeasureTheory.ae μ := (mem_ae_iff_prob_eq_one meas).mpr mass
    filter_upwards [ag] with ω hg
    change ((if ω∈G then Φ ω else fallback ω)∈E) = (Φ ω∈E)
    rw [if_pos hg]
  · intro ω c h
    by_cases hg : ω∈G
    · simpa [Ψ,hg] using correct ω hg c h
    · obtain ⟨η,yes,replay,_⟩:=representative_feed Q P T N G prob ω c h 0
      simpa [Ψ,hg,fallback,h] using pick_ok c.output ⟨Φ η,correct η yes c replay⟩

end ExactPatternStream.MachineProof
end

/- Stage.FinalImplementation -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream MeasureTheory

theorem implementation_of_final (h : FinalImplementation) : Implementation := by
  intro k
  obtain ⟨Q,cw,K,pR,inputs⟩ := h k
  refine ⟨Q,cw,K,pR,?_⟩
  intro σ P T hm hmn hn hn3 hσ
  obtain ⟨size,prime,initial,steps,timing,term,Φ,law,final⟩ := inputs σ P T hm hmn hn hn3 hσ
  refine ⟨size,prime,initial,steps,timing,term,Φ,law,final,?_⟩
  exact MachineProof.partial_from_final Q P T _ Φ (fun s => answersOf P T (seededMatch P T s)) term final

end ExactPatternStream.MainProof
end

/- Stage.EndpointImplementation -/
section
namespace ExactPatternStream.MainProof
open DynBrooks MeasureTheory MachineProof

theorem final_of_endpoints (machine : EndpointImplementation) : FinalImplementation := by
  intro k
  obtain ⟨Q,cw,K,pR,inputs⟩:=machine k
  refine ⟨Q,cw,K,pR,?_⟩
  intro σ P T hm hmn hn hn3 ha
  obtain ⟨large,small,G,Φ,mG,mass,law,timing,final⟩:=inputs σ P T hm hmn hn hn3 ha
  let N:=P.length+T.length
  let w:=cw*ell T.length
  have full : ProbAtLeast (coinMeasure w) G 1:=⟨G,mG,Set.Subset.rfl,mass.ge⟩
  obtain ⟨header,steps,time,term⟩:=all_clocks_of_final_charge Q P T N _ _ G full (by
    intro ω h
    obtain ⟨d,done,charge,_⟩:=final ω h
    exact ⟨d,done,charge⟩) timing
  obtain ⟨Ψ,dist,_,good⟩:=repair_final_coupling Q P T N (fun s=> answersOf P T (seededMatch P T s))
    Φ G mG mass (fun E=>(law E).1) (by
      intro ω hg c h
      obtain ⟨d,hd,_,val⟩:=final ω hg
      obtain rfl : c=d := Option.some.inj (h.symm.trans hd)
      exact val)
  refine ⟨large,small,header,(fun ω j c hj => steps ω j hj c),(fun ω j c hj => time ω j hj c),term,Ψ,?_,good⟩
  intro E
  exact ⟨(dist E).1,(dist E).2.trans (law E).2⟩

theorem implementation_of_endpoints (machine : EndpointImplementation) : Implementation :=
  implementation_of_final (final_of_endpoints machine)

end ExactPatternStream.MainProof
end

/- Stage.CountedImplementation -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport MeasureTheory MainProof
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

private theorem lemma92CountedImplementation_homogeneous_answers {σ w p : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (constant : P=List.replicate P.length (P[0]'hm))
    (s : Seeds σ P.length × ZMod p) (d : Config w) (len : d.output.length=T.length+1-P.length)
    (bits : ∀ r< T.length+1-P.length,d.output[r]?=some (if slice T r (r+P.length)=P then 1 else 0)) :
    d.output=answersOf P T (seededMatch P T s) := by
  rw [homogeneous_seeded_exact P T _ constant s.1 s.2 hm mn twice,answers_at_occ P T hm mn]
  apply List.ext_getElem
  · simpa [truthList] using len
  · intro j h₁ _
    have bit:=bits j (len ▸ h₁)
    rw [List.getElem?_eq_getElem h₁,Option.some.injEq] at bit
    rw [bit]
    simp only [truthList,List.getElem_map,List.getElem_range]
    congr 1
    apply propext
    have endAt : P.length-1+j+1=j+P.length:=by omega
    change _ ↔ P.length≤ P.length-1+j+1 ∧ _
    rw [endAt,show j+P.length-P.length=j by omega]
    simp

private theorem lemma92CountedImplementation_deadlines_of_text {σ w : ℕ} (P T : List (Fin σ)) (hm : 1≤ P.length) (Q : Program) (ω : Tape w)
    (text : ∀ i≤ T.length,∃ d,streamState Q P T ω (P.length+i)=some d ∧ d.output.length=i+1-P.length) :
    ∀ j≤ P.length+T.length,∀ c,streamState Q P T ω j=some c → c.output.length=j+1-2*P.length := by
  intro j hj c state
  by_cases early : j≤ P.length
  · obtain ⟨z,atZ,len⟩:=text 0 (Nat.zero_le _)
    rw [Nat.add_zero] at atZ
    have pre:=(stream_output_prefix Q P T ω early state atZ).length_le
    omega
  · obtain ⟨z,atZ,len⟩:=text (j-P.length) (by omega)
    rw [show P.length+(j-P.length)=j by omega,state,Option.some.injEq] at atZ
    subst z
    omega

theorem counted_endpoints_of_rows (realized : CountedRowsRealized) : EndpointImplementation := by
  intro k
  obtain ⟨sweep,row,V,rows⟩:=realized k
  obtain ⟨U,everyText⟩:=counted_windows_from_waiting k
  obtain ⟨cw,Kread,Klock,Klast,wide,boot⟩:=counted_public_pattern_outcomes k (max V U)
  obtain ⟨Kt,text⟩:=everyText cw ((le_max_right ..).trans wide)
  obtain ⟨Ks,space⟩:=trained_parent_space k cw
  let A:=64*(k+1)+33
  let K:=max A Ks
  let Q:=countedPatternProgram sweep row
  refine ⟨Q,cw,K,residualPrime,?_⟩
  intro σ P T hm mn twice hn alphabet
  let m:=P.length
  let n:=T.length
  let w:=cw*ell n
  let pr:=residualPrime n m σ
  letI : NeZero pr.val:=⟨pr.property.ne_zero⟩
  letI : IsProbabilityMeasure (coinMeasure w):=by unfold coinMeasure;infer_instance
  obtain ⟨hf,rf,law,all⟩:=boot P T hm mn twice hn alphabet sweep row
  let Φ:=fun ω=>((filledSeedDraw σ m pr.val w hf rf).run ω).1
  have localRows:=rows cw ((le_max_left ..).trans wide) P T hm mn twice hn alphabet hf rf
  have good : ∀ᵐ ω ∂coinMeasure w,lemma92CountedImplementation_CountedEndpoints P T (Φ ω) Q ω:=by
    filter_upwards [all,localRows] with ω event lanes
    obtain ⟨hom,first,raw,locks⟩:=event
    let s:=Φ ω
    let head:=P[0]'hm
    by_cases constant : P=List.replicate m head
    · obtain ⟨_,windows⟩:=hom constant
      constructor
      · intro i hi
        obtain ⟨d,state,len,_⟩:=windows i hi
        exact ⟨d,state,len⟩
      · obtain ⟨d,state,len,bits,_,bank,_⟩:=windows n le_rfl
        exact ⟨d,state,bank.trans (Finset.subset_union_left.trans Finset.subset_union_left),
          lemma92CountedImplementation_homogeneous_answers P T hm mn twice constant s d len bits⟩
    · have waiting : CountedLearnedRows P T s sweep row ω:=by
        obtain ⟨live,_⟩:=canonical_first_change P hm constant
        let j:=P.findIdx (fun x=> decide (x≠head))
        change j< m at live
        by_cases last : j+1=m
        · obtain ⟨z,bits,state,pc,_,silent,height,init,stable,_,bank,_⟩:=raw constant last
          obtain ⟨meaning,interp⟩:=lanes.firstLast constant last bits height (by simpa [trainedCounts] using init.sizes 0 (by omega)) stable
          exact ⟨z,_,meaning,state,pc,silent,bank,init,interp⟩
        · exact lanes.later constant (show j+1< m by omega) Kread Klock first locks
      obtain ⟨z,data,meaning,state,pc,silent,bank,init,interp⟩:=waiting
      have windows:=text P T s.1 s.2 sweep row hm mn twice hn alphabet ω z data meaning state pc silent bank init interp
      constructor
      · intro i hi
        obtain ⟨d,atD,len,_⟩:=windows i hi
        exact ⟨d,atD,len⟩
      · obtain ⟨d,atD,_,_,answer,_,area,_⟩:=windows n le_rfl
        exact ⟨d,atD,area,answer rfl⟩
  let E : Set (Tape w):={ω | lemma92CountedImplementation_CountedEndpoints P T (Φ ω) Q ω}
  obtain ⟨G,meas,sub,mass⟩:=full_coin_event_of_ae E good
  obtain ⟨big,small⟩:=residualPrime_bounds k n m σ mn hn alphabet
  have two : (1:ℝ)<2:=by norm_num
  have logn : (1:ℝ)< Real.logb 2 n:=by
    rw [←Real.logb_self_eq_one two]
    apply Real.logb_lt_logb two
    · norm_num
    · exact_mod_cast (show 2< n from hn)
  have loglog : 0≤ Real.logb 2 (Real.logb 2 n):=(Real.logb_pos two logn).le
  have logpos : 0≤ Real.logb 2 n:=by linarith
  have Ak : (A:ℝ)≤ K:=by exact_mod_cast (le_max_left A Ks)
  have Sk : (Ks:ℝ)≤ K:=by exact_mod_cast (le_max_right A Ks)
  refine ⟨big,small.trans (mul_le_mul_of_nonneg_right Ak logpos),G,Φ,meas,le_antisymm prob_le_one mass,law,?_,?_⟩
  · intro ω inside
    exact lemma92CountedImplementation_deadlines_of_text P T hm Q ω (sub inside).1
  · intro ω inside
    obtain ⟨d,atD,bank,answer⟩:=(sub inside).2
    have cap:=space P T (Φ ω).1 hm mn hn alphabet _ le_rfl d bank
    exact ⟨d,atD,cap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Sk logpos) loglog),answer⟩

theorem counted_implementation_of_rows (h : CountedRowsRealized) : Implementation :=
  implementation_of_endpoints (counted_endpoints_of_rows h)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport MeasureTheory MainProof

theorem solution (h : CountedRowsRealized) : Implementation :=
  @ExactPatternStream.ImplementationProof.counted_implementation_of_rows h
