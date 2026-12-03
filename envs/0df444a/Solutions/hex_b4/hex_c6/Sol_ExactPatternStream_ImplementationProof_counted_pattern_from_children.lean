-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.counted_pattern_from_children
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:49:08.93379+00:00
-- url     : https://prove2.me/submissions/ace5419e-0eef-4c5f-a63f-acb900c621fc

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
import Theorems.hex_3c.hex_30.Thm_ExactPatternStream_ImplementationProof_full_training_rows
import Theorems.hex_88.hex_2f.Thm_ExactPatternStream_ImplementationProof_pattern_all_changes
import Theorems.hex_fb.hex_55.Thm_ExactPatternStream_ImplementationProof_pattern_quiet_core
import Theorems.hex_fb.hex_d3.Thm_ExactPatternStream_ImplementationProof_public_pattern_event_position
import Theorems.hex_f9.hex_52.Thm_ExactPatternStream_ImplementationProof_public_pattern_scan_from_read_between
import Theorems.hex_db.hex_79.Thm_ExactPatternStream_ImplementationProof_public_training_promote

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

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

end ExactPatternStream.WeightProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end ExactPatternStream.MainProof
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

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_append (pre Q post : Program) (s : ℕ) (hs : s≤ Q.length) :
    AtBoundary (pre ++ (Q.take s).map (offsetInstr pre.length) ++ post) Q pre.length s := by
  intro i hi
  rw [inline_append pre _ post i (by simpa [List.length_take,Nat.min_eq_left hs] using hi)]
  simp [hi]

end ExactPatternStream.MachineProof
end

/- Stage.FieldArithmetic -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_square_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let p : ℕ := residualPrime n m σ
    p*p ≤ 2^((2*(64*(k+1)+33))*ell n) := by
  let C := 64*(k+1)+33
  let p : ℕ := residualPrime n m σ
  have h2 : (1:ℝ)<2 := by norm_num
  have hp : (0:ℝ)< p := by exact_mod_cast (residualPrime n m σ).property.pos
  have hnpos : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  have hlog := (residualPrime_bounds k n m σ hmn hn hσ).2
  have hell := MainProof.lt_pow_ell n
  have hlogn := Real.logb_le_logb_of_le h2 hnpos
    (show (n:ℝ)≤(2:ℝ)^(ell n) by exact_mod_cast hell.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogn
  have hcap : p≤2^(C*ell n) := by
    have hh : Real.logb 2 p ≤ Real.logb 2 ((2:ℝ)^(C*ell n)) := by
      rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one,Nat.cast_mul]
      exact hlog.trans (mul_le_mul_of_nonneg_left hlogn (by positivity))
    exact_mod_cast (Real.logb_le_logb h2 hp (by positivity)).mp hh
  calc
    p*p ≤ 2^(C*ell n)*2^(C*ell n) := Nat.mul_le_mul hcap hcap
    _ = _ := by rw [←pow_add]; congr 1; dsimp [C]; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

theorem PausedPromotionSource.frame {w g base : ℕ} {a b : Config w} {s : Packed}
    (h : PausedPromotionSource a g base s)
    (same : ∀ r,r=202 ∨ r=203 ∨ r=205 ∨ 512≤ r → b.mem r=a.mem r) :
    PausedPromotionSource b g base s := by
  constructor
  · rw [same 202 (by simp),h.addr]
  · rw [same 203 (by simp),h.free]
  · rw [same 205 (by simp),h.active]
  · intro r lo hi
    rw [same r (by simp [lo]),h.memory r lo hi]

end ExactPatternStream.ImplementationProof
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

/- Stage.OnlineReportTrace -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

mutual
  theorem expand_nodeItems : ∀ t : ParseTree, (nodeItems t).flatMap LeafItem.expand=t.leaves
    | .base _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .padding _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .node _ _ cs => expand_childItems cs
  theorem expand_childItems : ∀ ts : List (Bool × ParseTree),
      (childItems ts).flatMap LeafItem.expand=ParseTree.leavesChildren ts
    | [] => rfl
    | (_,t)::ts => by
      simp [childItems,ParseTree.leavesChildren,expand_nodeItems t,expand_childItems ts]
end

theorem expand_forest (S : List ParseTree) :
    (S.flatMap nodeItems).flatMap LeafItem.expand=leavesOf S := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    simp [leavesOf] at ih ⊢
    simp [expand_nodeItems,ih]

end ExactPatternStream.OnlineReport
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

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.ProjectionJobScanCode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_scan_append (pre post : Program) (hit miss : ℕ) :
    JobScanAt (pre++jobScanCode pre.length hit miss++post) pre.length hit miss := by
  let a:=stackPadTest miss
  let b:=jobTagArgs.map Assignment.instr
  let c:=getFieldCode
  let d:=slotDispatchCode (pre.length+32)
  let e : Program := [.bor 20 30 30,.jmp hit,.sub 30 30 23,.jmp pre.length]
  have al : a.length=4 := rfl
  have bl : b.length=5 := rfl
  have cl : c.length=16 := rfl
  have dl : d.length=5 := rfl
  have tail (j : ℕ) (small : j<4) : (pre++jobScanCode pre.length hit miss++post)[pre.length+30+j]?=e[j]? := by
    have atEnd:=inline_append (pre++a++b++c++d) e post j (show j< e.length from small)
    rw [List.length_append,List.length_append,List.length_append,List.length_append,al,bl,cl,dl] at atEnd
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using atEnd
  constructor
  · intro j h
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using
      inline_append pre a (b++c++d++e++post) j (al ▸ h)
  · intro j h
    have a2:=inline_append (pre++a) b (c++d++e++post) j (bl ▸ h)
    rw [List.length_append,al] at a2
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc,List.getElem?_map] using a2
  · intro j h
    have a3:=inline_append (pre++a++b) c (d++e++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at a3
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a3
  · intro j h
    have a4:=inline_append (pre++a++b++c) d (e++post) j (dl ▸ h)
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at a4
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a4
  · exact tail 0 (by decide)
  · exact tail 1 (by decide)
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearchABI -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionJobSearchABI_job_search_exit_append (pre post : Program) (dst : ℕ) :
    JobSearchExitAt (pre++jobSearchExit dst++post) pre.length dst := by
  let a:=jobSearchRestore.map Assignment.instr
  have al : a.length=2 := rfl
  constructor
  · intro j h
    simpa only [jobSearchExit,a,List.append_assoc,List.getElem?_map] using
      inline_append pre a ([.jmp dst]++post) j (al ▸ h)
  · have j:=inline_append (pre++a) [.jmp dst] post 0 (by change 0<1; decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp dst]:Program)[0]?=some (.jmp dst) from rfl] at j
    simpa only [jobSearchExit,a,List.append_assoc] using j

theorem job_search_append (pre post : Program) (hit miss : ℕ) :
    JobSearchAt (pre++jobSearchCode pre.length hit miss++post) pre.length hit miss := by
  let a:=jobSearchEnter.map Assignment.instr
  let b:=jobScanCode (pre.length+6) (pre.length+40) (pre.length+43)
  let c:=jobSearchExit hit
  let d:=jobSearchExit miss
  have al : a.length=6 := rfl
  have bl : b.length=34 := rfl
  have cl : c.length=3 := rfl
  constructor
  · intro j h
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++post) j (al ▸ h)
  · have atScan:=job_scan_append (pre++a) (c++d++post) (pre.length+40) (pre.length+43)
    rw [List.length_append,al] at atScan
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using atScan
  · have found:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b) (d++post) hit
    rw [List.length_append,List.length_append,al,bl] at found
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using found
  · have empty:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b++c) post miss
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at empty
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using empty

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_pop_write_append (pre post : Program) :
    JobPopWriteAt (pre++jobPopWriteCode++post) pre.length := by
  let args:=jobPopStoreOps.map Assignment.instr
  have pl : popJobCode.length=13 := rfl
  have al : args.length=6 := rfl
  constructor
  · intro j h
    simpa only [jobPopWriteCode,args,List.append_assoc] using
      inline_append pre popJobCode (args++putFieldCode++post) j (pl ▸ h)
  · intro j h
    have pos:=inline_append (pre++popJobCode) args (putFieldCode++post) j (al ▸ h)
    rw [List.length_append,pl] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc,List.getElem?_map] using pos
  · intro j h
    have pos:=inline_append (pre++popJobCode++args) putFieldCode post j h
    rw [List.length_append,List.length_append,pl,al] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankPop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_bank_pop_append (pre post : Program) :
    JobBankPopAt (pre++jobBankPopCode++post) pre.length := by
  let ops:=jobBankAddressOps.map Assignment.instr
  have al : ops.length=4 := rfl
  have gl : getFieldCode.length=16 := rfl
  constructor
  · intro j h
    simpa only [jobBankPopCode,ops,List.append_assoc,List.getElem?_map] using
      inline_append pre ops (getFieldCode++jobPopWriteCode++post) j (al ▸ h)
  · intro j h
    have atRead := inline_append (pre++ops) getFieldCode (jobPopWriteCode++post) j (gl ▸ h)
    rw [List.length_append,al] at atRead
    simpa only [jobBankPopCode,ops,List.append_assoc] using atRead
  · have finish := job_pop_write_append (pre++ops++getFieldCode) post
    rw [List.length_append,List.length_append,al,gl] at finish
    simpa only [jobBankPopCode,ops,List.append_assoc] using finish

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDispatchRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_dispatch_append (pre post : Program) (empty : ℕ) :
    JobDispatchAt (pre++jobDispatchCode pre.length empty++post) pre.length empty := by
  let s:=jobSearchCode pre.length (pre.length+46) empty
  have sl : s.length=46 := rfl
  constructor
  · simpa only [jobDispatchCode,List.append_assoc] using job_search_append pre (jobBankPopCode++post) (pre.length+46) empty
  · have loc:=job_bank_pop_append (pre++s) post
    rw [List.length_append,sl] at loc
    simpa only [s,jobDispatchCode,List.append_assoc] using loc

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobTerminal -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem job_terminal_append (pre post : Program) (frame scan : ℕ) :
    JobTerminalAt (pre++jobTerminalCode frame scan++post) pre.length frame scan := by
  let a : Program := [.sub 35 34 17,.bltz 35 frame]
  let b := jobTerminalOps.map Assignment.instr
  have al : a.length=2 := rfl
  have bl : b.length=5 := rfl
  have start (j : ℕ) (h : j<2) :
      (pre++jobTerminalCode frame scan++post)[pre.length+j]?=a[j]? := by
    simpa only [jobTerminalCode,a,b,List.append_assoc] using inline_append pre a (b++([.jmp scan]++post)) j (al ▸ h)
  constructor
  · simpa only [a,Nat.add_zero,List.getElem?_cons_zero] using start 0 (by decide)
  · exact start 1 (by decide)
  · intro j h
    have atOp:=inline_append (pre++a) b ([.jmp scan]++post) j (bl ▸ h)
    rw [List.length_append,al] at atOp
    simpa only [jobTerminalCode,a,b,List.append_assoc,List.getElem?_map] using atOp
  · have atJ:=inline_append (pre++a++b) [.jmp scan] post 0 (by change 0<1; decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero,show ([.jmp scan]:Program)[0]?=some (.jmp scan) from rfl] at atJ
    simpa only [jobTerminalCode,a,b,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_kernel_head_append (pre post : Program) (frame empty : ℕ) :
    JobKernelHeadAt (pre++jobKernelHead pre.length frame empty++post) pre.length frame empty := by
  let a:=jobDispatchCode pre.length empty
  have al : a.length=111 := rfl
  constructor
  · simpa only [jobKernelHead,List.append_assoc] using job_dispatch_append pre (jobTerminalCode frame pre.length++post) empty
  · have t:=job_terminal_append (pre++a) post frame pre.length
    rw [List.length_append,al] at t
    simpa only [a,jobKernelHead,List.append_assoc] using t

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_tail_append (pre post : Program) (scan : ℕ) :
    JobFrameTailAt (pre++frameTailCode pre.length scan++post) pre.length scan := by
  let a:=frameTagOps.map Assignment.instr
  let b : Program := [.bltz 35 (pre.length+4),.jmp (pre.length+43)]
  let e:=jobChildrenArgs.map Assignment.instr
  let f:=putFieldCode
  let g:=frameResumeOps.map Assignment.instr
  let h : Program := [.jmp scan]
  have atBlock (x y z : Program) (eqn : x++y++z=frameTailCode pre.length scan)
      (j : ℕ) (hj : j < y.length) :
      (pre++frameTailCode pre.length scan++post)[pre.length+x.length+j]?=y[j]? := by
    have hh:=inline_append (pre++x) y (z++post) j hj
    simpa only [←eqn,List.length_append,List.append_assoc] using hh
  have atA:=atBlock [] a (b++e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atB:=atBlock a b (e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atE:=atBlock (a++b) e (f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atF:=atBlock (a++b++e) f (g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atG:=atBlock (a++b++e++f) g h (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atH:=atBlock (a++b++e++f++g) h [] (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have a0 : ([]:Program).length=0 := rfl
  have ab : (a++b).length=4 := rfl
  have abef : (a++b++e++f).length=43 := rfl
  exact ⟨fun j hj=> by simpa only [a0,Nat.add_zero,a,List.getElem?_map] using atA j hj,
    atB 0 (by change 0 < 2; decide),atB 1 (by change 1 < 2; decide),
    fun j hj=> by simpa only [ab,e,List.getElem?_map] using atE j hj,fun j hj=> atF j hj,
    fun j hj=> by simpa only [abef,g,List.getElem?_map] using atG j hj,atH 0 (by change 0 < 1; decide)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_call_append (pre post : Program) :
    FrameCallAt (pre++frameCallCode pre.length++post) pre.length := by
  let args := projectionFrameArgs.map Assignment.instr
  have len : args.length=15 := rfl
  constructor
  · intro j h
    have a := inline_append pre args (packedRoundUpdateCode.map (offsetInstr (pre.length+15))++post) j
      (by simpa [args] using h)
    simpa only [frameCallCode,args,List.append_assoc,List.getElem?_map] using a
  · have k := atBoundary_append (pre++args) packedRoundUpdateCode post packedRoundUpdateCode.length le_rfl
    simpa only [List.length_append,len,args,frameCallCode,List.take_length,List.append_assoc] using k

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_start_append (pre post : Program) (scan : ℕ) :
    JobStartAt (pre++jobStartCode scan++post) pre.length scan := by
  let a:=jobStartOps.map Assignment.instr
  let b:=putFieldCode
  let tail : Program := [.bor 12 19 19,.jmp scan]
  have al : a.length=9 := rfl
  have bl : b.length=26 := rfl
  have atEnd (j : ℕ) (h : j<2) : (pre++jobStartCode scan++post)[pre.length+35+j]?=tail[j]? := by
    have atJ:=inline_append (pre++a++b) tail post j (show j< tail.length from h)
    rw [List.length_append,List.length_append,al,bl] at atJ
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using atJ
  constructor
  · intro j h
    simpa only [a,b,tail,jobStartCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(tail++post)) j (al ▸ h)
  · intro j h
    have pos:=inline_append (pre++a) b (tail++post) j (bl ▸ h)
    rw [List.length_append,al] at pos
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using pos
  · exact atEnd 0 (by decide)
  · exact atEnd 1 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionPushRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_push_append (pre post : Program) (done : ℕ) :
    ProjectionPushAt (pre++projectionPushCode pre.length done++post) pre.length done := by
  let a:=jobStartCode (pre.length+37)
  let b:=jobKernelHead (pre.length+37) (pre.length+156) done
  let c:=frameCallCode (pre.length+156)
  let e:=frameTailCode (pre.length+272) (pre.length+37)
  have al : a.length=37 := rfl
  have bl : b.length=119 := rfl
  have cl : c.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+156 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+272 := by rw [List.length_append,ab,cl]
  constructor
  · simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using job_start_append pre (b++(c++(e++post))) (pre.length+37)
  · have h:=job_kernel_head_append (pre++a) (c++(e++post)) (pre.length+156) done
    rw [List.length_append,al] at h
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using h
  · have f:=frame_call_append (pre++a++b) (e++post)
    rw [ab] at f
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using f
  · have tail:=frame_tail_append (pre++a++b++c) post (pre.length+37)
    rw [abc] at tail
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using tail

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_bit_append (pre post : Program) (done : ℕ) :
    ProjectionBitAt (pre++projectionBitCode pre.length done++post) pre.length done := by
  let a:=projectionBitOps.map Assignment.instr
  let b : Program := [.bltz 55 done]
  let e:=projectionBitEmitOps.map Assignment.instr
  let f:=projectionPushCode (pre.length+10) done
  have al : a.length=6 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_push_append (pre++a++b++e) post done
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem pause_label_append (pre post : Program) : PauseLabelAt (pre++pauseLabelCode++post) pre.length := by
  let a:=pauseLabelArgs.map Assignment.instr
  let b:=putFieldCode
  let e:Program:=[.bor 12 19 19]
  have al : a.length=14 := rfl
  have bl : b.length=26 := rfl
  constructor
  · intro j hj
    simpa only [a,b,e,pauseLabelCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(e++post)) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) e post 0 (show 0 < e.length by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelResume -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem resume_label_append (pre post : Program) : ResumeLabelAt (pre++resumeLabelCode++post) pre.length := by
  let a:=resumeLabelArgs.map Assignment.instr
  let b:=getFieldCode
  let e:=resumeLabelDecode.map Assignment.instr
  have al : a.length=9 := rfl
  have bl : b.length=16 := rfl
  constructor
  · intro j hj
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using inline_append pre a (b++e++post) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e post j (show j < e.length from hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionWordLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_word_append (pre post : Program) (done : ℕ) :
    ProjectionWordAt (pre++projectionWordCode pre.length done++post) pre.length done := by
  let a:=projectionWordCount.map Assignment.instr
  let b : Program := [.bltz 54 done]
  let e:=projectionWordSelect.map Assignment.instr
  let f:=projectionBitCode (pre.length+6) pre.length
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_bit_append (pre++a++b++e) post pre.length
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackContinue -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 4096 in
theorem projection_callback_continue_append (pre post : Program) :
    ProjectionCallbackContinueAt (pre++projectionCallbackContinueCode pre.length++post) pre.length := by
  let w:=projectionWordCode (pre.length+34) (pre.length+373)
  have rl : resumeLabelCode.length=34 := rfl
  have wl : w.length=339 := rfl
  constructor
  · simpa only [projectionCallbackContinueCode,List.append_assoc] using resume_label_append pre (w++pauseLabelCode++post)
  · have h:=projection_word_append (pre++resumeLabelCode) (pauseLabelCode++post) (pre.length+373)
    rw [List.length_append,rl] at h
    simpa only [projectionCallbackContinueCode,List.append_assoc] using h
  · have h:=pause_label_append (pre++resumeLabelCode++w) post
    rw [List.length_append,List.length_append,rl,wl,show pre.length+34+339=pre.length+373 by omega] at h
    simpa only [w,projectionCallbackContinueCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushTransfer -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_transfer_append (pre post : Program) :
    FlushTransferAt (pre++flushTransferCode++post) pre.length := by
  constructor <;> first
  | intro j hj
    have h:=inline_append pre flushTransferCode post
    first
    | simpa [flushTransferCode,List.getElem?_append_left (show j < (flushLoadArgs.map Assignment.instr).length from hj),
        List.getElem?_map] using h j (show j < flushTransferCode.length by change j < 62; omega)
    | simpa only [flushTransferCode,List.append_assoc,Nat.add_assoc,
        List.getElem?_append_right (show (flushLoadArgs.map Assignment.instr).length ≤ 4+j by change 4 ≤ 4+j; omega),
        show (flushLoadArgs.map Assignment.instr).length=4 from rfl,Nat.add_sub_cancel_left,
        List.getElem?_append_left (show j < getFieldCode.length from hj)] using
        h (4+j) (show 4+j < flushTransferCode.length by change 4+j < 62; omega)
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode).length=pre.length+20 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode) (flushMoveOps.map Assignment.instr)
        (putFieldCode++([.bor 12 19 19]++post)) j (show j < (flushMoveOps.map Assignment.instr).length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc,List.getElem?_map] using B
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr).length=pre.length+35 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr)
        putFieldCode ([.bor 12 19 19]++post) j (show j < putFieldCode.length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc] using B
  | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode).length=pre.length+61 := by simp only [List.length_append]; rfl
    have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode)
      [.bor 12 19 19] post 0 (by decide)
    rw [A] at B
    simpa only [flushTransferCode,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using B

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_projection_append (pre post : Program) (done : Nat) :
    FlushProjectionAt (pre++flushProjectionCode pre.length done++post) pre.length done := by
  let a:=flushGuardOps.map Assignment.instr
  let b : Program:=[.bltz 10 done]
  let c:=flushTransferCode
  let d:=jobKernelHead (pre.length+65) (pre.length+184) pre.length
  let e:=frameCallCode (pre.length+184)
  let f:=frameTailCode (pre.length+300) (pre.length+65)
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have cl : c.length=62 := rfl
  have dl : d.length=119 := rfl
  have el : e.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+3 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+65 := by rw [List.length_append,ab,cl]
  have abcd : (pre++a++b++c++d).length=pre.length+184 := by rw [List.length_append,abc,dl]
  have abcde : (pre++a++b++c++d++e).length=pre.length+300 := by rw [List.length_append,abcd,el]
  constructor
  · intro j hj
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++e++f++post) j (show j < a.length from hj)
  · have h:=inline_append (pre++a) b (c++d++e++f++post) 0 (show 0 < b.length from Nat.zero_lt_succ 0)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=flush_transfer_append (pre++a++b) (d++e++f++post)
    rw [ab] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=job_kernel_head_append (pre++a++b++c) (e++f++post) (pre.length+184) pre.length
    rw [abc] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_call_append (pre++a++b++c++d) (f++post)
    rw [abcd] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_tail_append (pre++a++b++c++d++e) post (pre.length+65)
    rw [abcde] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionHeapHashEnd -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem heap_hash_end_append (pre post : Program) :
    HeapHashEndAt (pre++heapHashEndCode++post) pre.length := by
  constructor
  · intro j hj
    have left : j < heapHashEndCode.length := by change j < 12; omega
    rw [List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_left hj]
  · intro j hj
    have left : 5+j < heapHashEndCode.length := by change 5+j < 12; omega
    rw [Nat.add_assoc,List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_right (show heapHashEndArgs.length ≤ 5+j by change 5 ≤ 5+j; omega)]
    simp [heapHashEndArgs]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPadding -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_pad_append (pre post : Program) (done : ℕ) :
    ProjectionPadAt (pre++projectionPadCode pre.length done++post) pre.length done := by
  let a:=projectionPadOps.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j hj
    simpa only [a,projectionPadCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (projectionWordCode (pre.length+5) done++post) j (al ▸ hj)
  · have h:=projection_word_append (pre++a) post done
    rw [List.length_append,al] at h
    simpa only [projectionPadCode,a,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParsedHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_hash_return_append (pre post : Program) :
    ProjectionHashReturnAt (pre++projectionHashReturnCode pre.length++post) pre.length := by
  let a:=projectionPadCode pre.length (pre.length+344)
  let b:=flushProjectionCode (pre.length+344) (pre.length+695)
  let c:=heapHashEndCode
  have al : a.length=344 := rfl
  have bl : b.length=351 := rfl
  have ab : (pre++a++b).length=pre.length+695 := by rw [List.length_append,List.length_append,al,bl]
  constructor
  · simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using
      projection_pad_append pre (b++c++post) (pre.length+344)
  · have h:=flush_projection_append (pre++a) (c++post) (pre.length+695)
    rw [List.length_append,al] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h
  · have h:=heap_hash_end_append (pre++a++b) post
    rw [ab] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_last_label_append (pre post : Program) :
    ProjectionLastLabelAt (pre++projectionLastLabelCode pre.length++post) pre.length := by
  let a:=projectionWordCode pre.length (pre.length+339)
  let b:=projectionHashReturnCode (pre.length+339)
  have al : a.length=339 := rfl
  constructor
  · simpa only [projectionLastLabelCode,a,b,List.append_assoc] using
      projection_word_append pre (b++post) (pre.length+339)
  · have h:=projection_hash_return_append (pre++a) post
    rw [List.length_append,al] at h
    simpa only [projectionLastLabelCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

theorem projection_callback_end_append (pre post : Program) :
    ProjectionCallbackEndAt (pre++projectionCallbackEndCode pre.length++post) pre.length := by
  have len : resumeLabelCode.length=34 := rfl
  constructor
  · simpa only [projectionCallbackEndCode,List.append_assoc] using
      resume_label_append pre (projectionLastLabelCode (pre.length+34)++post)
  · have site:=projection_last_label_append (pre++resumeLabelCode) post
    rw [List.length_append,len] at site
    simpa only [projectionCallbackEndCode,List.append_assoc] using site

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem replay_group_append (pre post : Program) :
    ReplayGroupAt (pre++replayGroupCode pre.length++post) pre.length := by
  let a:=replayDispatchOps.map Assignment.instr
  let b:Program:=[.bltz 59 (pre.length+424)]
  let m:=projectionCallbackContinueCode (pre.length+9)
  let j:Program:=[.jmp pre.length]
  let z:=projectionCallbackEndCode (pre.length+424)
  have al:a.length=8 := rfl
  have ml:m.length=414 := rfl
  have atB:(pre++a).length=pre.length+8 := by rw [List.length_append,al]
  have atM:(pre++a++b).length=pre.length+9 := by rw [List.length_append,atB];rfl
  have atJ:(pre++a++b++m).length=pre.length+423 := by rw [List.length_append,atM,ml]
  have atZ:(pre++a++b++m++j).length=pre.length+424 := by rw [List.length_append,atJ];rfl
  constructor
  · intro i hi
    have h:=inline_append pre a (b++m++j++z++post) i (al ▸ hi)
    simpa only [a,replayGroupCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a) b (m++j++z++post) 0 (by change 0 < 1;decide)
    rw [atB,Nat.add_zero] at h
    simpa only [b,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_continue_append (pre++a++b) (j++z++post)
    rw [atM] at h
    simpa only [replayGroupCode,List.append_assoc] using h
  · have h:=inline_append (pre++a++b++m) j (z++post) 0 (by change 0 < 1;decide)
    rw [atJ,Nat.add_zero] at h
    simpa only [j,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_end_append (pre++a++b++m++j) post
    rw [atZ] at h
    simpa only [replayGroupCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 8192 in
theorem learned_group_append (pre post : Program) :
    LearnedGroupAt (pre++learnedGroupCode pre.length++post) pre.length := by
  let a:=projectionCallbackContinueCode pre.length
  let b:=replayGroupCode (pre.length+414)
  constructor
  · simpa only [learnedGroupCode,a,b,List.append_assoc] using projection_callback_continue_append pre (b++post)
  · have h:=replay_group_append (pre++a) post
    rw [List.length_append,show a.length=414 from rfl] at h
    simpa only [learnedGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedSlot -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_slot_append (pre post : Program) : SeedSlotAt (pre++seedSlotCode++post) pre.length := by
  let a:=seedLoadArgs.map Assignment.instr
  let b:=getFieldCode
  let c:=seedStoreArgs.map Assignment.instr
  have al : a.length=4 := rfl
  have bl : b.length=16 := rfl
  have cl : c.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using inline_append pre a (b++(c++(putFieldCode++post))) j (al ▸ h)
  · intro j h
    have item:=inline_append (pre++a) b (c++(putFieldCode++post)) j (bl ▸ h)
    rw [List.length_append,al] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item
  · intro j h
    have item:=inline_append (pre++a++b) c (putFieldCode++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using item
  · intro j h
    have item:=inline_append (pre++a++b++c) putFieldCode post j h
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_clear_append (pre post : Program) : SeedClearAt (pre++seedClearCode++post) pre.length := by
  let a:=seedClearArgs.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j h
    simpa only [seedClearCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a (putFieldCode++post) j (al ▸ h)
  · intro j h
    have atJ:=inline_append (pre++a) putFieldCode post j h
    rw [List.length_append,al] at atJ
    simpa only [seedClearCode,a,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedControl -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedControl_seed_choose_append (pre post : Program) (body done : ℕ) :
    SeedChooseAt (pre++seedChooseCode body done++post) pre.length body done := by
  let a:=seedChooseOps.map Assignment.instr
  let tail : Program := [.bltz 35 body,.jmp done]
  have al : a.length=4 := rfl
  have endAt (j : ℕ) (h : j<2) : (pre++seedChooseCode body done++post)[pre.length+4+j]?=tail[j]? := by
    have pos:=inline_append (pre++a) tail post j (show j< tail.length from h)
    rw [List.length_append,al] at pos; simpa only [seedChooseCode,a,tail,List.append_assoc] using pos
  constructor
  · intro j h
    simpa only [seedChooseCode,a,tail,List.append_assoc,List.getElem?_map] using inline_append pre a (tail++post) j (al ▸ h)
  · exact endAt 0 (by decide)
  · exact endAt 1 (by decide)

private theorem lemma92ProjectionSeedControl_seed_next_append (pre post : Program) (loop : ℕ) :
    SeedNextAt (pre++seedNextCode loop++post) pre.length loop := by
  let a:=seedNextOps.map Assignment.instr
  have al : a.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedNextCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a ([.jmp loop]++post) j (al ▸ h)
  · have pos:=inline_append (pre++a) [.jmp loop] post 0 (show 0<1 from by decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp loop]:Program)[0]?=some (.jmp loop) from rfl] at pos
    simpa only [seedNextCode,a,List.append_assoc] using pos

theorem seed_loop_append (pre post : Program) (done : ℕ) :
    SeedLoopAt (pre++seedInitLoop pre.length done++post) pre.length done := by
  let a:=seedClearCode
  let b:=seedChooseCode (pre.length+37) done
  let c:=seedSlotCode
  let e:=seedNextCode pre.length
  have al : a.length=31 := rfl
  have ab : (pre++a++b).length=pre.length+37 := by rw [List.length_append,List.length_append,al]; rfl
  have abc : (pre++a++b++c).length=pre.length+91 := by rw [List.length_append,ab]; rfl
  constructor
  · simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using seed_clear_append pre (b++(c++(e++post)))
  · have pos:=lemma92ProjectionSeedControl_seed_choose_append (pre++a) (c++(e++post)) (pre.length+37) done
    rw [List.length_append,al] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=seed_slot_append (pre++a++b) (e++post)
    rw [ab] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=lemma92ProjectionSeedControl_seed_next_append (pre++a++b++c) post pre.length
    rw [abc] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos

theorem projection_seed_init_append (pre post : Program) (done : ℕ) :
    ProjectionSeedInitAt (pre++projectionSeedInitCode pre.length done++post) pre.length done := by
  let a:=seedBeginOps.map Assignment.instr
  have al : a.length=6 := rfl
  constructor
  · intro j h
    simpa only [a,projectionSeedInitCode,List.append_assoc,List.getElem?_map] using inline_append pre a (seedInitLoop (pre.length+6) done++post) j (al ▸ h)
  · have pos:=seed_loop_append (pre++a) post done
    rw [List.length_append,al] at pos; simpa only [a,projectionSeedInitCode,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_group_start_append (pre post : Program) :
    ProjectionGroupStartAt (pre++projectionGroupStartCode pre.length++post) pre.length := by
  let a:=projectionSeedInitCode pre.length (pre.length+106)
  let b:=emptyParserOps.map Assignment.instr
  have al : a.length=106 := rfl
  have bl : b.length=2 := rfl
  constructor
  · simpa only [projectionGroupStartCode,a,b,List.append_assoc] using
      projection_seed_init_append pre (b++pauseLabelCode++post) (pre.length+106)
  · intro j hj
    have h:=inline_append (pre++a) b (pauseLabelCode++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,List.getElem?_map] using h
  · have h:=pause_label_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,Nat.add_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFirst -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

theorem projection_group_first_append (pre post : Program) :
    ProjectionGroupFirstAt (pre++projectionGroupFirstCode pre.length++post) pre.length := by
  let a:Program:=[.bor 56 37 37]
  let b:=projectionGroupStartCode (pre.length+1)
  let c:Program:=[.bor 37 56 56]
  have al : a.length=1 := rfl
  have bl : b.length=149 := rfl
  constructor
  · have h:=inline_append pre a (b++c++post) 0 (by decide)
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using h
  · have h:=projection_group_start_append (pre++a) (c++post)
    rw [List.length_append,al] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) c post 0 (by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupFromRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem learned_record_group_append (pre post : Program) :
    LearnedRecordGroupAt (pre++learnedRecordGroupCode pre.length++post) pre.length := by
  let a:=projectionGroupFirstCode pre.length
  let b:=learnedGroupCode (pre.length+151)
  constructor
  · simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using projection_group_first_append pre (b++post)
  · have h:=learned_group_append (pre++a) post
    rw [List.length_append,show a.length=151 from rfl] at h
    simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ReverseGeometry -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem parent_facts (F : GroupHash) (L D : Level) (h : Adjacent F L D) : ParentFacts L D := by
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  let W:=payload L.T L.AT L.i L.w L.u L.c L.v
  let f:=parentNode F L.i L.u L.v L.c
  obtain ⟨_,hlenZ,hz⟩:=payload_spec L.P L.AP L.i L.w L.u L.c L.v h.distinct
  obtain ⟨_,hlenW,hw⟩:=payload_spec L.T L.AT L.i L.w L.u L.c L.v h.distinct
  change Z.length=(pforest L).length at hlenZ
  change W.length=(tforest L).length at hlenW
  change Z.map Prod.snd=pforest L at hz
  change W.map Prod.snd=tforest L at hw
  obtain ⟨hp,ht,hA,hC,hsp,hst,hwidth⟩:=h.next
  change D.P=chunks f Z L.g at hp
  change D.T=chunks f W L.g at ht
  change D.stackP=tailNodes Z L.g++L.stackP at hsp
  change D.stackT=tailNodes W L.g++L.stackT at hst
  have tail : tailNodes Z L.g=rightPart L := by simp [rightPart,pcut,←hz,tailNodes,slice]
  have cover:=covered_leaves F L.i L.u L.v L.c W
  change leavesOf (chunks f W L.g)++leavesOf (tailNodes W L.g)=leavesOf (W.map Prod.snd) at cover
  rw [hw] at cover
  constructor
  · rw [hp]; simp [chunks,hlenZ]
  · rw [ht]; simp [chunks,hlenW]
  · exact hwidth
  · simp only [Level.Res,hsp,tail,leaves_append]
  · simp only [Level.Tbar,ht,hst,leaves_append,←List.append_assoc,cover]
  · change D.AT=groupedBits _ (W.length/L.g) L.g at hC
    rwa [hlenW] at hC

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem level_width_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) j).w≤2^bigL σ P.length := by
  let B:=seededBuild P T ω
  have bound (r : ℕ) (hr : r≤ topIndex B) : (lvl B r).w≤2^WeightProof.cost B r := by
    induction r with
    | zero =>
      rw [WeightProof.cost_zero,pow_zero]
      dsimp [B,seededBuild,build]; rw [buildFrom]; dsimp only
      split_ifs <;> exact le_rfl
    | succ r ih =>
      have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) r (show r< topIndex B by omega)
      have wnext : (lvl B (r+1)).w=(lvl B r).w*(lvl B r).g :=(parent_facts _ _ _ adj).width
      rw [wnext,WeightProof.cost,Finset.sum_range_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.le_pow_clog (by decide) _)
  exact (bound j hj).trans (Nat.pow_le_pow_right (by decide) (WeightProof.cost_bound P T ω hm hj))

end ExactPatternStream.SoundProof
end

/- Stage.ProjectionScannedCallback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_callback_append (pre post : Program) :
    ScannedCallbackAt (pre++scannedCallbackCode pre.length++post) pre.length := by
  let a:=scannedGroupCode
  let b:=(hashRoundCountCode.take 21).map (offsetInstr (pre.length+34))
  let c:=scannedBankOps.map Assignment.instr
  let g:Program:=[.bor 37 56 56]
  have al:a.length=34 := rfl
  have bl:b.length=21 := rfl
  have cl:c.length=10 := rfl
  have atA:(pre++a).length=pre.length+34 := by rw [List.length_append,al]
  have atB:(pre++a++b).length=pre.length+55 := by rw [List.length_append,atA,bl]
  have atC:(pre++a++b++c).length=pre.length+65 := by rw [List.length_append,atB,cl]
  constructor
  · intro j hj
    simpa only [scannedCallbackCode,a,b,c,g,List.append_assoc] using inline_append pre a (b++c++g++post) j (al ▸ hj)
  · have h:=atBoundary_append (pre++a) hashRoundCountCode (c++g++post) 21 (by decide)
    rw [atA] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (g++post) j (cl ▸ hj)
    rw [atB] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a++b++c) g post 0 (by decide)
    rw [atC,Nat.add_zero] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedScanned -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_learned_append (pre post : Program) :
    ScannedLearnedAt (pre++scannedLearnedCode pre.length++post) pre.length := by
  let a:=scannedCallbackCode pre.length
  let b:=scannedReplayArgs.map Assignment.instr
  let c:=learnedRecordGroupCode (pre.length+69)
  have al : a.length=66 := rfl
  have bl : b.length=3 := rfl
  constructor
  · simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using scanned_callback_append pre (b++c++post)
  · intro j hj
    have eq:=inline_append (pre++a) b (c++post) j (bl ▸ hj)
    rw [List.length_append,al] at eq
    simpa only [a,b,c,scannedLearnedCode,List.getElem?_map,List.append_assoc] using eq
  · have eq:=learned_record_group_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl,Nat.add_assoc] at eq
    simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using eq

end ExactPatternStream.HashProof
end

/- Stage.FirstCounterMergeValue -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_value_layout {Q : Program} {e x y dst : ℕ}
    (site : ∀ i<17,Q[e+i]?=(parentValueCode e x y dst)[i]?) : ParentValueAt Q e x y dst := by
  constructor
  · intro i hi;rw [site _ (by omega)];interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,site (4+i) (by omega)]
    interval_cases i <;> rfl
  · rw [site 16 (by decide)];rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterLoopControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

set_option maxRecDepth 5000 in
theorem parent_loop_layout {Q : Program} {e : ℕ}
    (site : ∀ i<78,Q[e+i]?=(parentLoopCode e)[i]?) : ParentLoopAt Q e := by
  constructor
  · intro i hi;rw [site i (by omega)];interval_cases i <;> rfl
  · rw [site 2 (by decide)];rfl
  · intro i hi;rw [Nat.add_assoc,site (3+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (9+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (26+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (43+i) (by omega)];interval_cases i <;> rfl
  · rw [site 60 (by decide)];rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (61+i) (by omega)];interval_cases i <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPacket -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem packet_sweep {I S R : Type} (sink : R→LevelEvent I Label→R)
    (fs : List (FlatStage I S)) (carry : Option Label) (r : R) :
    let q:=packetSweep fs carry
    sweep sink fs carry r=(q.1,q.2.trace.foldl sink r) := by
  have repeated (i : I) (n : ℕ) (x : R) :
      repeatLeaves sink i n x=(List.replicate n (LevelEvent.leaf i)).foldl sink x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [repeatLeaves,List.replicate_succ,List.foldl_cons] using ih (sink x (.leaf i))
  induction fs generalizing carry r with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some a =>
      let z:=f.update f.state a
      let up:=packetSweep fs z.2.2
      change ({f with state:=z.1}::(sweep sink fs z.2.2 _).1,(sweep sink fs z.2.2 _).2)=_
      rw [ih,repeated]
      simp [packetSweep,TopPacket.trace,z,List.foldl_append]

theorem discover_packet {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (packet : TopPacket LeafItem) (future : List (LevelEvent LeafItem Label)) :
    let z:=probePacket a q d packet
    discoverDigest a q d (packet.trace++future)=
      if z.2.2 then ((z.1,z.2.1),some future) else discoverDigest a z.1 z.2.1 future := by
  have leaves (ls : List LeafItem) (tail : List (LevelEvent LeafItem Label)) (init : ℕ×ZMod p) :
      discoverDigest a q init (ls.map LevelEvent.leaf++tail)=
        discoverDigest a q (ls.foldl (fun t i=> patternStep a t (some i)) init) tail := by
    induction ls generalizing init with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,x⟩:=packet
  cases x with
  | none => simpa [TopPacket.trace,probePacket] using leaves ls future d
  | some x =>
    rw [TopPacket.trace,List.append_assoc,leaves]
    simp [probePacket,discoverDigest]
    split <;> simp_all

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingSweep -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

private theorem lemma92TrainingSweep_probe_trace {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (v : TopPacket LeafItem) :
    v.trace.foldl (trainSink a) (q,d,false)=probePacket a q d v := by
  have items (ls : List LeafItem) (t : ℕ×ZMod p) :
      (ls.map (LevelEvent.leaf (α:=Label))).foldl (trainSink a) (q,t,false) =
        (q,ls.foldl (fun b x=> patternStep a b (some x)) t,false) := by
    induction ls generalizing t with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,parent⟩:=v
  cases parent <;> simp [TopPacket.trace,List.foldl_append,items,probePacket,trainSink]

theorem train_sweep_discover {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (future : List (LevelEvent LeafItem Label)) :
    let v:=packetSweep fs (some (.raw x))
    let next:=trainSweep a fs q d x
    next.1=v.1 ∧ discoverDigest a q d (.leaf (.one (.sym x))::(v.2.trace++future))=
      if next.2.2.2 then ((next.2.1,next.2.2.1),some future)
      else discoverDigest a next.2.1 next.2.2.1 future := by
  unfold trainSweep
  rw [packet_sweep,lemma92TrainingSweep_probe_trace]
  exact ⟨rfl,discover_packet a q _ _ _⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

end ExactPatternStream.MachineProof
end

/- Stage.FirstCountHeaderInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

theorem first_count_length (entry : ℕ) : (firstCountCode entry).length=145 := by
  simp only [firstCountCode,List.length_append,List.length_map,copyBank_length]
  rfl

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.OnlineReportRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof ImplementationProof

theorem seeded_padding_ranges {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (k : ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : 3≤ T.length)
    (hσ : σ≤ T.length^k) :
    let w:=(2*(64*(k+1)+33))*ell T.length
    let p : ℕ:=residualPrime T.length P.length σ
    let B:=seededBuild P T ω
    p*p≤2^w ∧ ∀ i≤ topIndex B,
      2*(lvl B i).w < 2^w ∧ 2*(lvl B i).Res.length < 2^w := by
  let p : ℕ:=residualPrime T.length P.length σ
  let B:=seededBuild P T ω
  have pc := residual_square_fits k T.length P.length σ hmn hn hσ
  have minPrime : 2≤ p := (residualPrime T.length P.length σ).property.two_le
  have lower := (residualPrime_bounds k T.length P.length σ hmn hn hσ).1
  change 2^(4*bigL σ P.length)< p at lower
  have wide : 2^(bigL σ P.length)< p :=
    (Nat.pow_le_pow_right (by decide) (by omega : bigL σ P.length≤4*bigL σ P.length)).trans_lt lower
  refine ⟨pc,?_⟩
  intro i hi
  have width := (SoundProof.level_width_bound P T ω hm i hi).trans_lt wide
  have short : (lvl B i).Res.length<(lvl B i).w :=
    (CompletenessProof.reachable_shape (seededF ω) (rawStr P) (rawStr T) i hi).1.remainder
  have fit : 2*(lvl B i).w < p*p := by
    change (lvl B i).w< p at width
    nlinarith [Nat.mul_le_mul_right p minPrime]
  exact ⟨fit.trans_le pc,(by omega : 2*(lvl B i).Res.length<2*(lvl B i).w).trans (fit.trans_le pc)⟩

end ExactPatternStream.OnlineReport
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_cursor_prefix_length (bank cache paused : ℕ) :
    (firstCursorPrefix bank cache paused).length=235 := by
  have init : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  simp only [firstCursorPrefix,List.length_append,init,List.length_cons,List.length_nil,call,parameterCacheCode,
    List.length_map,copyBank_length,calcLen,storeLen,emptyCursorOps]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstAdaptivePromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow PackedRAM MeasureTheory

private theorem lemma92FirstAdaptivePromotion_first_adaptive_lock_length (finish : ℕ) : (firstAdaptiveLockPrefix finish).length=288 := by
  simp only [firstAdaptiveLockPrefix,seededCountPrefix,List.length_append,first_cursor_prefix_length,
    show firstPatternPacketCode.length=20 from rfl,show (patternPhaseCode 259 finish).length=4 from rfl,
    show (countingRoundCode 259 288 finish).length=29 from rfl]

private theorem lemma92FirstAdaptivePromotion_first_adaptive_row_length (finish : ℕ) : (firstAdaptiveRowPrefix finish).length=389 := by
  rw [firstAdaptiveRowPrefix,List.length_append,lemma92FirstAdaptivePromotion_first_adaptive_lock_length]
  rfl

theorem first_adaptive_continuation_length (finish : ℕ) :
    (firstAdaptiveProgram finish []).length = 511 := by
  have row (entry : ℕ) : (countedRowCode entry 174 192 195).length=122 := by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  rw [firstAdaptiveProgram,List.length_append,List.length_append,lemma92FirstAdaptivePromotion_first_adaptive_row_length,row]
  rfl

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_record_code_length : (firstRecordCode 511).length=387 := by
  have rootLen : (firstRootSetupCode 511).length=236 := by
    simp only [firstRootSetupCode,List.length_append,first_count_length]
    rfl
  have writerLen : (initializeTrainedCode (511+254)).length=133 := by
    simp only [initializeTrainedCode,List.length_append,List.length_map,List.length_take,
      show trainLockedCode.length=58 from rfl]
    rfl
  simp only [firstRecordCode,List.length_append,rootLen,firstRecordSave,List.length_map,
    copyBank_length,writerLen]

theorem first_public_record_snoc (finish : ℕ) (post : Program) :
    firstPublicRecordProgram finish post=firstPublicRecordProgram finish []++post := by
  simp only [firstPublicRecordProgram,firstAdaptiveProgram,List.append_nil,List.append_assoc]

theorem first_public_record_length (finish : ℕ) : (firstPublicRecordProgram finish []).length=898 := by
  have eqn : firstPublicRecordProgram finish []=firstAdaptiveProgram finish []++firstRecordCode 511 := by
    simp only [firstPublicRecordProgram,firstAdaptiveProgram,List.append_nil,List.append_assoc]
  rw [eqn,List.length_append,first_adaptive_continuation_length,first_record_code_length]

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstDigestProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 8192 in
theorem first_digest_layout (pre post : Program) :
    FirstDigestAt (pre++firstDigestCode pre.length++post) pre.length := by
  let e:=pre.length
  let load:=firstHashLoad.map Assignment.instr
  let test:=hashReturnSelectCode (e+15) (e+26) (e+48)
  let args:=firstDigestShortArgs.map Assignment.instr
  let short:=firstShortGroupOps.map Assignment.instr
  let jump : Program:=[.jmp (e+2186)]
  let long:=scannedLearnedCode (e+48)
  have p1 : (pre++load).length=e+15 := by rw [List.length_append];rfl
  have p2 : (pre++load++test).length=e+26 := by rw [List.length_append,p1];rfl
  have p3 : (pre++load++test++args).length=e+31 := by rw [List.length_append,p2];rfl
  have p4 : (pre++load++test++args++short).length=e+47 := by rw [List.length_append,p3];rfl
  have p5 : (pre++load++test++args++short++jump).length=e+48 := by rw [List.length_append,p4];rfl
  constructor
  · intro i hi
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using
      inline_append pre load (test++args++short++jump++long++post) i hi
  · intro i hi
    have v:=inline_append (pre++load) test (args++short++jump++long++post) i hi
    rw [p1] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc] using v
  · intro i hi
    have v:=inline_append (pre++load++test) args (short++jump++long++post) i hi
    rw [p2] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using v
  · intro i hi
    have v:=inline_append (pre++load++test++args) short (jump++long++post) i hi
    rw [p3] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using v
  · have v:=inline_append (pre++load++test++args++short) jump (long++post) 0 (by simp [jump])
    rw [p4,Nat.add_zero] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_cons_zero] using v
  · have v:=scanned_learned_append (pre++load++test++args++short++jump) post
    rw [p5] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc] using v

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicDigest -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
theorem first_public_digest_layout (finish : ℕ) (post : Program) :
    let Q:=firstPublicDigestProgram finish post
    FirstDigestAt Q 994 ∧ ∀ i,Q[3180+i]?=post[i]? := by
  intro Q
  let p:=firstPublicRecordProgram finish []
  let pre:=p++firstReadbackCode 898
  have lenP : p.length=898 := first_public_record_length finish
  have lenR : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take];rfl
  have len : pre.length=994 := by rw [show pre=p++firstReadbackCode 898 from rfl,List.length_append,lenP,lenR]
  have expand : Q=pre++firstDigestCode 994++post := by
    change firstPublicRecordProgram finish _=_
    rw [first_public_record_snoc]
    simp only [pre,p,List.append_assoc]
  have s:=first_digest_layout pre post
  rw [len] at s
  refine ⟨expand ▸ s,?_⟩
  intro i
  have longSize : (scannedLearnedCode 1042).length=2138 := by decide
  have size : (firstDigestCode 994).length=2186 := by
    simp only [firstDigestCode,List.length_append,List.length_map,show 994+48=1042 from rfl,longSize]
    rfl
  have codeSize : (pre++firstDigestCode 994).length=3180 := by rw [List.length_append,len,size]
  rw [expand,List.getElem?_append_right (by rw [codeSize];omega),codeSize,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedScannedParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem scanned_parent_append (pre post : Program) :
    ScannedParentAt (pre++scannedParentCode pre.length++post) pre.length := by
  let A:=keepScanProbe.map Assignment.instr
  let S:=scannedLearnedCode (pre.length+4)
  let R:=restoreScanProbe.map Assignment.instr
  let F:=trainedFullParentCode (pre.length+2147)
  have al : A.length=4:=rfl
  have sl : S.length=2138:=rfl
  have rl : R.length=5:=rfl
  have fl : F.length=134:=rfl
  constructor
  · intro j hj
    have eq:=inline_append pre A (S++R++F++post) j (al.symm ▸ hj)
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · have eq:=scanned_learned_append (pre++A) (R++F++post)
    rw [List.length_append,al] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S) R (F++post) j (rl.symm ▸ hj)
    rw [List.length_append,List.length_append,al,sl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S++R) F post j (fl.symm ▸ hj)
    rw [List.length_append,List.length_append,List.length_append,al,sl,rl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainRecordAllocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92TrainRecordAllocation_alloc_prefix_length (pre : Program) : (lemma92TrainRecordAllocation_allocPrefix pre).length=pre.length+55 := by
  simp only [lemma92TrainRecordAllocation_allocPrefix,lemma92TrainRecordAllocation_allocSave,lemma92TrainRecordAllocation_allocArgs,List.length_append,List.length_map,copyBank_length]
  rfl

private theorem lemma92TrainRecordAllocation_header_end_len (pre : Program) : (appendHeaderFromCount pre []).length=pre.length+63 := by
  simp only [appendHeaderFromCount, List.length_append,List.length_nil,List.length_map]
  rfl

private theorem lemma92TrainRecordAllocation_header_concat (pre post : Program) :
    appendHeaderFromCount pre post=appendHeaderFromCount pre []++post := by
  simp only [appendHeaderFromCount,List.append_nil]

theorem alloc_append (pre post : Program) :
    allocateTrainedProgram pre post=allocateTrainedProgram pre []++post := by
  simp only [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post),
    lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) lemma92TrainRecordAllocation_allocRestore,List.append_nil,List.append_assoc]

theorem alloc_end_pc (pre : Program) : (allocateTrainedProgram pre []).length=pre.length+166 := by
  rw [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat,List.length_append,lemma92TrainRecordAllocation_header_end_len,lemma92TrainRecordAllocation_alloc_prefix_length]
  simp only [List.append_nil,lemma92TrainRecordAllocation_allocRestore,List.length_map,copyBank_length]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionInstallFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_capture_length (pre : Program) : (promotionCapturePrefix pre).length=pre.length+10 := by
  rw [promotionCapturePrefix,List.length_append];rfl

theorem promotion_installed_length (pre : Program) : (promotionInstalledPrefix pre).length=pre.length+309 := by
  rw [promotionInstalledPrefix,List.length_append,alloc_end_pc,promotion_capture_length]
  rfl

theorem promotion_scanner_length (pre : Program) : (promotionScannerPrefix pre).length=pre.length+330 := by
  rw [promotionScannerPrefix,List.length_append,promotion_installed_length];rfl

private theorem lemma92PromotionInstallFrame_allocation_starts (pre post : Program) : ∃ tail,allocateTrainedProgram pre post=pre++tail := by
  let front:=pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front ((copyBank 80 0 48).map Assignment.instr++post)=pre++tail
  simp only [appendHeaderFromCount,front,List.append_assoc]
  exact ⟨_,rfl⟩

theorem promote_packed_layout (pre post : Program) :
    let Q:=promotePackedProgram pre post
    let capPre:=promotionCapturePrefix pre
    let init:=allocateTrainedProgram capPre []
    let front:=promotionScannerPrefix pre
    let rest:=enterPromotionScanOps.map Assignment.instr++scannedParentCode front.length++post
    (∀ a<10,Q[pre.length+a]?=capturePromotionOps[a]?.map Assignment.instr) ∧
    Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest) ∧
    (∀ a<21,Q[(promotionInstalledPrefix pre).length+a]?=enterPromotionScanOps[a]?.map Assignment.instr) ∧
    ScannedParentAt Q front.length := by
  intro Q capPre init front rest
  have eq : Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest):=by
    rw [alloc_append]
    simp only [Q,promotePackedProgram,promotionScannerPrefix,promotionInstalledPrefix,rest,front,capPre,init,
      List.append_assoc]
  refine ⟨?_,eq,?_,scanned_parent_append front post⟩
  · intro a ha
    have begins : ∃ tail,Q=pre++capturePromotionOps.map Assignment.instr++tail:=by
      obtain ⟨tail,h⟩ :=lemma92PromotionInstallFrame_allocation_starts capPre (initializeTrainedCode init.length++rest)
      exact ⟨tail,eq.trans h⟩
    obtain ⟨tail,h⟩:=begins
    rw [h]
    simpa only [List.getElem?_map] using inline_append pre (capturePromotionOps.map Assignment.instr) tail a (by exact ha)
  · intro a ha
    have site:=inline_append (promotionInstalledPrefix pre) (enterPromotionScanOps.map Assignment.instr)
      (scannedParentCode front.length++post) a (by exact ha)
    simpa only [Q,front,promotePackedProgram,promotionScannerPrefix,List.append_assoc,List.getElem?_map] using site

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleSite -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem promotion_sample_lengths (pre : Program) :
    (promotionSampleEntry pre).length=pre.length+4 ∧ (promotionSampleReturn pre).length=pre.length+126 ∧
      (promotionSampleExit pre).length=pre.length+150 := by
  have four : (promotionSampleEntry pre).length=pre.length+4:=by rw [promotionSampleEntry,List.length_append];rfl
  have sampler (e : ℕ) : (countedRowCode e 174 192 195).length=122:=by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  have ret : (promotionSampleReturn pre).length=pre.length+126:=by rw [promotionSampleReturn,List.length_append,four,sampler]
  refine ⟨four,ret,?_⟩
  rw [promotionSampleExit,List.length_append,ret];rfl

theorem promote_packed_starts (pre post : Program) : ∃ tail,promotePackedProgram pre post=pre++tail := by
  obtain ⟨_,code,_,_⟩:=promote_packed_layout pre post
  rw [code]
  let front:=promotionCapturePrefix pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front _=pre++tail
  simp only [appendHeaderFromCount,front,promotionCapturePrefix,List.append_assoc]
  exact ⟨_,rfl⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6800
set_option maxHeartbeats 1600000

theorem sampled_training_sites (pre post : Program) :
    let Q:=sampledTrainingProgram pre post
    let A:=savedPromotionPrefix pre
    A.length=pre.length+7 ∧ (∀ r<7,Q[pre.length+r]?=savePromotionTop[r]?.map Assignment.instr) ∧
    (∀ r<20,Q[A.length+2761+r]?=advancePromotionTop[r]?.map Assignment.instr) := by
  intro Q A
  have len : A.length=pre.length+7:=by rw [show A=savedPromotionPrefix pre from rfl,savedPromotionPrefix,List.length_append];rfl
  have start : ∃ tail,Q=pre++savePromotionTop.map Assignment.instr++tail:=by
    obtain ⟨tail,h⟩:=promote_packed_starts (promotionSampleExit A) (advancePromotionTop.map Assignment.instr++post)
    simp only [promotionSampleExit,promotionSampleReturn,promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] at h
    refine ⟨savePromotionCursorOps.map Assignment.instr++countedRowCode (promotionSampleEntry A).length 174 192 195++
      promotionCopyCursorOps.map Assignment.instr++tail,?_⟩
    simpa only [Q,sampledTrainingProgram,sampledPromotionProgram,promotionSampleExit,promotionSampleReturn,
      promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] using h
  obtain ⟨more,first⟩:=start
  let front:=sampledPromotionProgram A []
  have full : Q=front++advancePromotionTop.map Assignment.instr++post:=by
    simp only [Q,sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have endPos : front.length=A.length+2761:=by
    let E:=promotionSampleExit A
    have packLen (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,packLen,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  refine ⟨len,?_,?_⟩
  · intro r hr
    rw [first]
    simpa only [List.getElem?_map] using inline_append pre (savePromotionTop.map Assignment.instr) more r hr
  · intro r hr
    rw [←endPos,full]
    simpa only [List.getElem?_map] using inline_append front (advancePromotionTop.map Assignment.instr) post r hr

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
theorem first_public_parent_layout (finish : ℕ) (post : Program) :
    let Q:=firstPublicParentProgram finish post
    FirstCounterSite Q 3180 ∧ ∀ i,Q[3284+i]?=post[i]? := by
  intro Q
  let e:=3180
  have get : ∀ i,Q[e+i]?=(firstParentCode e++post)[i]? :=
    (first_public_digest_layout finish (firstParentCode 3180++post)).2
  have len : (firstParentCode e).length=104 := rfl
  have inside (i : ℕ) (hi : i<104) : Q[e+i]?=(firstParentCode e)[i]? :=
    (get i).trans (List.getElem?_append_left (len.symm ▸ hi))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi;rw [inside i (by omega)];interval_cases i <;> rfl
  · apply parent_loop_layout
    intro i hi
    rw [show 3180+9+i=e+(9+i) by dsimp [e];omega,inside (9+i) (by omega)]
    have take : 9+i<9+(parentLoopCode (e+9)).length := by change 9+i<9+78;omega
    unfold firstParentCode
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by change 9≤9+i;omega),
      show 9+i-(parentStartOps.map Assignment.instr).length=i by change 9+i-9=i;omega,
      List.getElem?_append_left (by change i<78;exact hi)]
  · intro i hi;rw [show 3180+87+i=e+(87+i) by dsimp [e];omega,inside (87+i) (by omega)]
    interval_cases i <;> rfl
  · intro i hi;rw [show 3180+98+i=e+(98+i) by dsimp [e];omega,inside (98+i) (by omega)]
    interval_cases i <;> rfl
  · intro i
    rw [show 3284+i=e+(104+i) by dsimp [e];omega,get,
      List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_public_advance_layout (finish nextPattern trained : ℕ) (post : Program) :
    let Q:=firstPublicAdvanceProgram finish nextPattern trained post
    (∀ i<22,Q[3284+i]?=firstTrainingReset[i]?.map Assignment.instr) ∧
    (∀ i<4,Q[3306+i]?=(patternPhaseCode nextPattern trained)[i]?) ∧ ∀ i,Q[3310+i]?=post[i]? := by
  intro Q
  let body:=firstTrainingReset.map Assignment.instr
  let branch:=patternPhaseCode nextPattern trained
  have get : ∀ i,Q[3284+i]?=(body++branch++post)[i]? := (first_public_parent_layout finish _).2
  have bsize : body.length=22 := rfl
  have bsz : (body++branch).length=26 := by rw [List.length_append,bsize];rfl
  constructor
  · intro i hi
    rw [get,List.append_assoc,List.getElem?_append_left (bsize.symm ▸ hi),List.getElem?_map]
  constructor
  · intro i hi
    rw [show 3306+i=3284+(22+i) by omega,get,List.getElem?_append_left (bsz.symm ▸ (by omega : 22+i<26)),
      List.getElem?_append_right (by rw [bsize];omega),bsize,Nat.add_sub_cancel_left]
  · intro i
    rw [show 3310+i=3284+(26+i) by omega,get,List.getElem?_append_right (by rw [bsz];omega),
      bsz,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassLayout -/
section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem lock_allocator_placed (pre post : Program) :
    LockAllocatorAt (pre++lockAllocatorCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++lockAllocatorCode e++post
  have get (i : ℕ) (hi : i<51) : Q[e+i]?=(lockAllocatorCode e)[i]? :=
    inline_append pre _ post i (by exact hi)
  change LockAllocatorAt Q e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [get i (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<6 at hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [show e+2+6+i=e+(8+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<4 at hi
    rw [show e+2+15+i=e+(17+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

theorem pattern_promotion_sites (pre post : Program) (stay : ℕ) :
    let Q:=patternPromotionProgram pre post stay
    let e:=pre.length
    (∀ i< trainingDoneOps.length,Q[e+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[e+trainingDoneOps.length+i]?=(trainingLockCode stay (e+19))[i]?) ∧
    LockAllocatorAt Q (e+19) ∧ (lockSamplerPrefix pre stay).length=e+70 := by
  intro Q e
  let S:=lockSamplerPrefix pre stay
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨suffix,eqn⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++suffix at eqn
  have ext : ∃ more,Q=S++more:=by
    rw [eqn];simp only [H,A,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨more,ext⟩:=ext
  let F:=lockCallbackPrefix pre stay
  have flen : F.length=e+19:=by
    simp only [F,lockCallbackPrefix,List.length_append,List.length_map];rfl
  have slen : S.length=e+70:=by
    rw [show S=F++lockAllocatorCode (e+19) from rfl,List.length_append,flen];rfl
  have inc : Q=F++lockAllocatorCode (e+19)++more:=ext
  have one := lock_allocator_placed F more
  rw [flen,←inc] at one
  refine ⟨?_,?_,one,slen⟩
  · intro i hi
    rw [inc]
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.getElem?_map] using
      (inline_append pre (trainingDoneOps.map Assignment.instr)
        (trainingLockCode stay (e+19)++lockAllocatorCode (e+19)++more) i (by simpa only [List.length_map] using hi))
  · intro i hi
    rw [inc]
    have h:=inline_append (pre++trainingDoneOps.map Assignment.instr) (trainingLockCode stay (e+19))
      (lockAllocatorCode (e+19)++more) i (by exact hi)
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.length_append,List.length_map] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingDigestBound -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

private theorem lemma92TrainingDigestBound_append_items_length {p : ℕ} (a : ZMod p) (items : List LeafItem) (z : ℕ × ZMod p) :
    ((items.map some).foldl (patternStep a) z).1 =
      z.1 + (items.flatMap LeafItem.expand).length := by
  induction items generalizing z with
  | nil => simp
  | cons item items ih =>
    cases item <;>
      simp [patternStep, appendItem, LeafItem.expand, ih, Nat.add_assoc] <;> omega

private theorem lemma92TrainingDigestBound_prefix_items_length (items : List LeafItem) (r : ℕ) :
    ((items.take r).flatMap LeafItem.expand).length ≤ (items.flatMap LeafItem.expand).length := by
  have h := congrArg (fun xs : List LeafItem => (xs.flatMap LeafItem.expand).length)
    (List.take_append_drop r items)
  simp only [List.flatMap_append, List.length_append] at h
  omega

theorem training_segment_bound {p : ℕ} (a : ZMod p) (w : ℕ) (nodes : List ParseTree)
    (tail : List LeafItem) (nodeLen : ∀ t ∈ nodes, t.leaves.length ≤ w)
    (tailLen : (tail.flatMap LeafItem.expand).length ≤ w) (r : ℕ) :
    (((completionsOf nodes ++ tail.map some).take r).foldl (patternStep a) (0,0)).1 ≤ w := by
  induction nodes generalizing r with
  | nil =>
    simp only [completionsOf, List.flatMap_nil, List.nil_append, ← List.map_take, lemma92TrainingDigestBound_append_items_length,
      Nat.zero_add]
    exact (lemma92TrainingDigestBound_prefix_items_length tail r).trans tailLen
  | cons t ts ih =>
    let items := nodeItems t
    let segment := items.map some ++ [none]
    have chunks : completionsOf (t::ts) ++ tail.map some =
        segment ++ (completionsOf ts ++ tail.map some) := by simp [completionsOf, segment, items, List.append_assoc]
    rw [chunks]
    by_cases h : r ≤ items.length
    · have whole : r ≤ segment.length := by simp [segment]; omega
      have front : (segment.take r) = (items.take r).map some := by
        simp [segment, List.take_append, Nat.sub_eq_zero_of_le h]
      rw [List.take_append, Nat.sub_eq_zero_of_le whole, List.take_zero, List.append_nil, front]
      rw [lemma92TrainingDigestBound_append_items_length, Nat.zero_add]
      apply (lemma92TrainingDigestBound_prefix_items_length items r).trans
      simpa [items, expand_nodeItems] using nodeLen t (by simp)
    · have whole : segment.length ≤ r := by simp [segment]; omega
      have reset : segment.foldl (patternStep a) (0,0) = (0,0) := by
        simp [segment, List.foldl_append, patternStep]
      rw [List.take_append, List.take_of_length_le whole, List.foldl_append, reset]
      exact ih (fun u hu => nodeLen u (List.mem_cons_of_mem _ hu)) (r - segment.length)

end ExactPatternStream.OnlineReport
end

/- Stage.TrainingTerminalSink -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport SoundProof ImplementationProof

private theorem lemma92TrainingTerminalSink_terminal_digest_events (L : Level) :
    (patternTail L).map LevelEvent.leaf?=finishPhase L := by
  simp only [patternTail,levelTrace,nodeEvents,finishPhase,completionsOf,List.map_append,
    List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,LevelEvent.leaf?,List.map_cons,List.map_nil]

theorem stage_event_length_fits {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k w : ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (width : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (reach : j≤ topIndex (seededBuild P T seed)) (pre rest : List (LevelEvent LeafItem Label)) (e : LevelEvent LeafItem Label) :
    let B := seededBuild P T seed
    let L := lvl B j
    let digest := (pre.map LevelEvent.leaf?).foldl (patternStep a) (0,0)
    patternTail L=pre++e::rest → 2*(patternStep a digest e.leaf?).1 < 2^w := by
  intro B L digest split
  let part := pre++[e]
  have phase : finishPhase L=part.map LevelEvent.leaf? ++ rest.map LevelEvent.leaf? := by
    rw [←lemma92TrainingTerminalSink_terminal_digest_events,split]
    simp only [part,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
  have cut : (finishPhase L).take part.length=part.map LevelEvent.leaf? := by
    rw [phase]
    exact List.take_left' (List.length_map _)
  have shape := (CompletenessProof.reachable_shape (seededF seed) (rawStr P) (rawStr T) j reach).1
  have size := training_segment_bound a L.w (L.P.drop 1) (L.stackP.flatMap nodeItems)
    (fun t ht => (shape.width t (List.mem_of_mem_drop ht)).le)
    (by rw [expand_forest]; exact shape.remainder.le) part.length
  have margin := ((seeded_padding_ranges P T seed k hm hmn hn alphabet).2 j reach).1
  have bound := (Nat.mul_le_mul_left 2 size).trans_lt margin
  change 2*(((finishPhase L).take part.length).foldl (patternStep a) (0,0)).1 < _ at bound
  rw [cut] at bound
  have lift := bound.trans_le (Nat.pow_le_pow_right (by decide) width)
  simpa only [part,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,
    List.foldl_nil] using lift

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem PatternPassStorage.frame_exact {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r ∧ r≤339 ∨ 512≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := by
  have wide : 512≤(a.mem 328).toNat:=by rw [h.base];exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have bits (x : ℕ) : readBit c.mem (a.mem 328).toNat x=readBit a.mem (a.mem 328).toNat x:=by
    have hi : 512≤(a.mem 328).toNat+x/w:=wide.trans (Nat.le_add_right ..)
    rw [readBit,eq _ (by omega)];rfl
  refine ⟨(congrArg BitVec.toNat (eq 327 (by decide))).trans h.word,
    (congrArg BitVec.toNat (eq 328 (by decide))).trans h.base,
    (congrArg BitVec.toNat (eq 329 (by decide))).trans h.firstFree,
    (congrArg BitVec.toNat (eq 330 (by decide))).trans h.label,
    (congrArg BitVec.toNat (eq 331 (by decide))).trans h.slot,
    (congrArg BitVec.toNat (eq 14 (by decide))).trans h.level,
    (congrArg BitVec.toNat (eq 171 (by decide))).trans h.alphabet,
    (congrArg BitVec.toNat (eq 141 (by decide))).trans h.hash,
    (congrArg BitVec.toNat (eq 75 (by decide))).trans h.size,
    (congrArg BitVec.toNat (eq 192 (by decide))).trans h.prime,
    (congrArg BitVec.toNat (eq 193 (by decide))).trans h.block,
    (congrArg BitVec.toNat (eq 194 (by decide))).trans h.pack,(eq 337 (by decide)).trans h.rootBits,
    (eq 338 (by decide)).trans h.precision,(eq 339 (by decide)).trans h.rootTerm,h.lengths,?_,?_,?_⟩
  · rw [eq 328 (by decide)]
    intro r hr
    exact (bits (0+r)).trans (h.image r hr)
  · rw [eq 329 (by decide),eq 328 (by decide)]
    intro r hr;exact (bits r).trans (h.fresh r hr)
  · rw [eq 194 (by decide),eq 328 (by decide)]
    exact h.sampler.frame (fun r hr=> eq r (by omega))

theorem PatternPassStorage.frame {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := h.frame_exact (fun r hr=> eq r (by omega))

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrap -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem pattern_bootstrap_length (e : ℕ) : (patternBootstrapCode e).length=199 := by
  simp only [patternBootstrapCode,List.length_append,List.length_map,copyBank_length,parameterLogCode,parameterLogsCode,List.length_take]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateLoopProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem first_public_advance_append (noChange nextPattern trained : ℕ) (a b : Program) :
    firstPublicAdvanceProgram noChange nextPattern trained (a++b) =
      firstPublicAdvanceProgram noChange nextPattern trained a ++ b := by
  simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
    firstPublicRecordProgram,firstAdaptiveProgram,List.append_assoc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem first_public_advance_length (noChange nextPattern trained : ℕ) (a : Program) :
    (firstPublicAdvanceProgram noChange nextPattern trained a).length=3310+a.length := by
  simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram]
  rw [first_public_record_snoc,List.length_append,first_public_record_length]
  have readback : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take];rfl
  have long : (scannedLearnedCode 1042).length=2138 := by decide
  have digest : (firstDigestCode 994).length=2186 := by
    simp only [firstDigestCode,List.length_append,List.length_map,show 994+48=1042 from rfl,long]
    rfl
  have parent : (firstParentCode 3180).length=104 := rfl
  have reset : (firstTrainingReset.map Assignment.instr).length=22 := rfl
  have branch : (patternPhaseCode nextPattern trained).length=4 := rfl
  simp only [List.length_append,readback,digest,parent,reset,branch]
  omega

theorem sampled_training_suffix (pre post : Program) (i : ℕ) :
    (sampledTrainingProgram pre post)[pre.length+2788+i]?=post[i]? := by
  let A:=savedPromotionPrefix pre
  let front:=sampledPromotionProgram A []
  have endPos : front.length=A.length+2761:=by
    have scan (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,scan,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  have full : sampledTrainingProgram pre post=(front++advancePromotionTop.map Assignment.instr)++post:=by
    simp only [sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have len : (front++advancePromotionTop.map Assignment.instr).length=pre.length+2788:=by
    rw [List.length_append,endPos,show A.length=pre.length+7 from (sampled_training_sites pre post).1]
    rfl
  rw [full,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternCodeSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem public_pattern_loop_layout (noChange : ℕ) (sweep cacheInit text : Program) (rawExit : Option ℕ := none) :
    let callback:=3312+sweep.length
    let dispatch:=callback+2858
    let setup:=dispatch+4
    let trained:=setup+cacheInit.length+1
    let Q:=publicPatternLoop noChange sweep cacheInit text rawExit
    (∃ tail,Q=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep++tail)) ∧
    (∀ i < 2,Q[3310+i]?=trainingInputCode[i]?) ∧
    (∀ i < sweep.length,Q[3312+i]?=sweep[i]?) ∧
    (∀ i< trainingDoneOps.length,Q[callback+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[callback+trainingDoneOps.length+i]?=(trainingLockCode dispatch (callback+19))[i]?) ∧
    LockAllocatorAt Q (callback+19) ∧
    (∀ i<4,Q[dispatch+i]?=(patternPhaseCode 3310 trained)[i]?) ∧
    (∀ i< cacheInit.length,Q[setup+i]?=cacheInit[i]?) ∧
    Q[setup+cacheInit.length]?=some (.jmp 3310) ∧
    ∀ i,Q[trained+i]?=text[i]? := by
  intro callback dispatch setup trained Q
  let pre:=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep)
  let phase:=patternPhaseCode 3310 trained
  let post:=phase++cacheInit++[Instr.jmp 3310]++text
  let S:=lockSamplerPrefix pre dispatch
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨tail,h⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++tail at h
  have ext : ∃ suffix,Q=pre++suffix:=by
    rw [h]
    simp only [H,A,S,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,
      lockSamplerPrefix,lockCallbackPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨suffix,ext⟩:=ext
  have boot : Q=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep++suffix):=
    ext.trans (first_public_advance_append ..).symm
  have head (i : ℕ) : Q[3310+i]?=(trainingInputCode++sweep++suffix)[i]? := by
    rw [boot];exact (first_public_advance_layout ..).2.2 i
  have size : pre.length=callback := by
    rw [show pre=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) _ from rfl,first_public_advance_length,List.length_append]
    change 3310+(2+sweep.length)=3312+sweep.length
    omega
  obtain ⟨done,lock,allocator,entry⟩:=pattern_promotion_sites pre post dispatch
  have get (i : ℕ) : Q[dispatch+i]?=post[i]? := by
    have eq:=sampled_training_suffix S post i
    change S.length=pre.length+70 at entry
    change Q[S.length+2788+i]?=post[i]? at eq
    have idx : dispatch=S.length+2788:=by dsimp only [dispatch];rw [entry,size]
    exact (congrArg (fun a=> Q[a+i]?) idx).trans eq
  have plen : phase.length=4 := rfl
  have inSize : trainingInputCode.length=2 := rfl
  change (∀ i< trainingDoneOps.length,Q[pre.length+i]?=trainingDoneOps[i]?.map Assignment.instr) at done
  change (∀ i<3,Q[pre.length+trainingDoneOps.length+i]?=(trainingLockCode dispatch (pre.length+19))[i]?) at lock
  change LockAllocatorAt Q (pre.length+19) at allocator
  rw [size] at done lock allocator
  refine ⟨⟨suffix,boot⟩,?_,?_,done,lock,allocator,?_,?_,?_,?_⟩
  · intro i hi
    rw [head,List.append_assoc,List.getElem?_append_left (inSize.symm ▸ hi)]
  · intro i hi
    rw [show 3312+i=3310+(2+i) by omega,head,List.append_assoc,List.getElem?_append_right (by rw [inSize];omega),
      inSize,Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  · intro i hi
    rw [get]
    simp only [post,List.append_assoc,List.getElem?_append_left (plen.symm ▸ hi)]
    rfl
  · intro i hi
    rw [show setup+i=dispatch+(4+i) by dsimp [setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+i),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  · rw [show setup+cacheInit.length=dispatch+(4+cacheInit.length) by dsimp [setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+cacheInit.length),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i
    rw [show trained+i=dispatch+(4+(cacheInit.length+(1+i))) by dsimp [trained,setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+(cacheInit.length+(1+i))),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_add_right cacheInit.length (1+i))]
    rw [show 1+i=i+1 by omega]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
attribute [local irreducible] publicPatternLoop DynBrooks.run
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem public_trained_bootstrap_sites (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ := none) :
    let setup:=(3312+sweep.length)+2858+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    (∀ i<199,Q[setup+i]?=(patternBootstrapCode setup)[i]?) ∧
      Q[setup+199]?=some (.jmp 3310) ∧ Q[3310]?=some (.read 18) ∧
      ∀ i,Q[(setup+200)+i]?=text[i]? := by
  intro setup Q
  have h:=public_pattern_loop_layout noChange sweep (patternBootstrapCode setup) text rawExit
  rcases h with ⟨_,reader,_,_,_,_,_,init,back,tail⟩
  have len:=pattern_bootstrap_length setup
  change Q[setup+(patternBootstrapCode setup).length]?=some (.jmp 3310) at back
  change (∀ i,Q[setup+(patternBootstrapCode setup).length+1+i]?=text[i]?) at tail
  refine ⟨fun i hi=> init i (len.symm ▸ hi),?_,reader 0 (by decide),?_⟩
  · exact (congrArg (fun n=> Q[setup+n]?) len.symm).trans back
  · have target : setup+(patternBootstrapCode setup).length+1=setup+200:=by rw [len]
    intro i
    exact (congrArg (fun n=> Q[n+i]?) target.symm).trans (tail i)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixRows -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem training_tick_rows_prefix {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (c : TrainingState S p) (x : ℕ) :
    (afterTraining c).rows <+: (afterTraining (trainingTick install a c x)).rows := by
  cases c with
  | finished v => exact List.prefix_refl _
  | reading fs rows t =>
    change rows <+: (afterTraining (trainingTick install a (.reading fs rows t) x)).rows
    simp only [trainingTick]
    split
    · split <;> simp only [afterTraining] <;> first | exact List.prefix_append .. | exact List.prefix_refl _
    · exact List.prefix_refl _

theorem training_rows_prefix {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (c : TrainingState S p) (xs : List ℕ) :
    (afterTraining c).rows <+: (afterTraining (xs.foldl (trainingTick install a) c)).rows := by
  induction xs generalizing c with
  | nil => exact List.prefix_refl _
  | cons x xs ih => exact (training_tick_rows_prefix install a c x).trans (ih _)

theorem public_prefix_rows {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) :
    let B := seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state := ((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    (afterTraining state).rows <+: (List.range (topIndex B)).map (fun i=> hierarchyRow (lvl B i)) := by
  intro B initial state
  have h:=training_rows_prefix (canonicalRowInstaller seed T.length) a state ((P.drop j).map Fin.val)
  have join : ((P.take j).map Fin.val)++((P.drop j).map Fin.val)=P.map Fin.val := by
    rw [←List.map_append,List.take_append_drop]
  rw [←full_training_rows P T seed a hm hmn hn]
  simpa only [state,←List.foldl_append,join] using h

theorem public_lock_identity {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (old : List LearnedRow) (row : LearnedRow) :
    let B:=seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    (afterTraining state).rows=old++[row] →
      old.length< topIndex B ∧ row=hierarchyRow (lvl B old.length) := by
  intro B initial state lock
  have found := public_prefix_rows P T seed a hm hmn hn j
  change (afterTraining state).rows <+: (List.range (topIndex B)).map (fun i=> hierarchyRow (lvl B i)) at found
  rw [lock] at found
  have size:=found.length_le
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] at size
  have active : old.length< topIndex B:=by omega
  have last : (old++[row])[old.length]?=some row:=by simp
  obtain ⟨rest,eq⟩:=found
  have atLast:=congrArg (fun rows : List LearnedRow=> rows[old.length]?) eq
  simp only [List.getElem?_append_left (show old.length<(old++[row]).length by simp),last,
    List.getElem?_map, List.getElem?_range active,Option.map_some] at atLast
  exact ⟨active,Option.some.inj atLast⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixLock -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TrainingPrefixLock_packet_size {I S : Type} (fs : List (FlatStage I S)) (carry : Option Label) :
    (packetSweep fs carry).1.length=fs.length := by
  induction fs generalizing carry with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some v => simp only [packetSweep,List.length_cons,ih]

private theorem lemma92TrainingPrefixLock_sink_lock {p : ℕ} (a : ZMod p) (es : List TextEvent) (q : ProbeAcc p)
    (valid : q.2.2=true → q.1.locked=true) :
    (es.foldl (trainSink a) q).2.2=true → (es.foldl (trainSink a) q).1.locked=true := by
  induction es generalizing q with
  | nil => exact valid
  | cons e es ih =>
    apply ih
    cases e with
    | leaf x => exact valid
    | done x => exact id

theorem train_sweep_lock {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let result:=trainSweep a fs q d x
    result.1.length=fs.length ∧ (result.2.2.2=true →
      ∃ h u c v,result.2.1=.fixed h u c v) := by
  unfold trainSweep
  rw [packet_sweep]
  refine ⟨lemma92TrainingPrefixLock_packet_size ..,?_⟩
  intro locked
  have valid:=lemma92TrainingPrefixLock_sink_lock a _ (q,patternStep a d (some (.one (.sym x))),false) (by simp) locked
  generalize hh : (List.foldl (trainSink a) _ _).1=mode at valid ⊢
  cases mode <;> simp [Probe.locked] at valid ⊢

private theorem lemma92TrainingPrefixLock_sweep_flag {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (openProbe : q.locked=false) :
    let r:=trainSweep a fs q d x
    r.2.1.locked=r.2.2.2 := by
  have fold (es : List TextEvent) (acc : ProbeAcc p) (ok : acc.1.locked=acc.2.2) :
      (es.foldl (trainSink a) acc).1.locked=(es.foldl (trainSink a) acc).2.2 := by
    induction es generalizing acc with
    | nil => exact ok
    | cons e es ih =>
      apply ih
      cases e with
      | leaf _ => exact ok
      | done _ => rfl
  unfold trainSweep
  rw [packet_sweep]
  exact fold _ _ openProbe

theorem training_tick_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    {m used : ℕ} {state : TrainingState S p} (live : LiveTraining m used state) (x : ℕ)
    (bound : used< m) : LiveTraining m (used+1) (trainingTick install a state x) := by
  obtain ⟨fs,rows,top,rfl,size,index,fuel,prior,openProbe⟩:=live
  have ready:=train_sweep_lock a fs top.probe top.digest x
  let res:=trainSweep a fs top.probe top.digest x
  change res.1.length=fs.length ∧ (res.2.2.2=true → _) at ready
  by_cases hit : res.2.2.2=true
  · obtain ⟨h,u,c,v,mode⟩:=ready.2 hit
    change res.2.1=.fixed h u c v at mode
    obtain ⟨left,remaining⟩ : ∃ left,top.fuel=left+1 := ⟨top.fuel-1,by omega⟩
    simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_true,remaining,mode]
    refine ⟨_,_,_,rfl,?_,?_,?_,?_,rfl⟩ <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  · simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_false]
    exact ⟨_,_,_,rfl,ready.1.trans size,index,fuel,by omega,(lemma92TrainingPrefixLock_sweep_flag a fs top.probe top.digest x openProbe).trans (Bool.eq_false_iff.mpr hit)⟩

private theorem lemma92TrainingPrefixLock_fold_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (m : ℕ) (xs : List ℕ) (used : ℕ) (state : TrainingState S p) (live : LiveTraining m used state)
    (bound : used+xs.length≤ m) : LiveTraining m (used+xs.length) (xs.foldl (trainingTick install a) state) := by
  induction xs generalizing used state with
  | nil => simpa using live
  | cons x xs ih =>
    simp only [List.length_cons] at bound ⊢
    simpa only [List.foldl_cons,Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using
      ih (used+1) _ (training_tick_live install a live x (by omega)) (by omega)

theorem public_training_live {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (j : ℕ) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    LiveTraining P.length (min j P.length) state := by
  intro initial state
  have start : LiveTraining P.length 0 initial := ⟨[],[],_,rfl,rfl,rfl,by simp,by simp,rfl⟩
  simpa only [state,List.length_map,List.length_take,Nat.zero_add] using
    lemma92TrainingPrefixLock_fold_live (canonicalRowInstaller seed T.length) a P.length ((P.take j).map Fin.val) 0 initial start (by simp)

theorem public_sweep_lock {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow)
    (top : TopRegisters p) :
    let B:=seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let tick:=trainingTick (canonicalRowInstaller seed T.length) a
    let state:=((P.take j).map Fin.val).foldl tick initial
    let r:=trainSweep a fs top.probe top.digest P[j].val
    let L:=lvl B top.index
    state=.reading fs rows top → r.2.2.2=true →
      top.index< topIndex B ∧ top.width=L.w ∧
      r.2.1=.fixed (patternHead L) L.u L.c L.v ∧ 0< top.fuel := by
  intro B initial tick state r L atRead hit
  obtain ⟨fs',rows',top',he,_,index,fuel,bound,_⟩:=public_training_live P T seed a j
  change state=.reading fs' rows' top' at he
  rw [atRead] at he
  cases he
  obtain ⟨h,u,c,v,mode⟩:=(train_sweep_lock a fs top.probe top.digest P[j].val).2 hit
  let row : LearnedRow := ⟨top.index,top.width,h,u,c,v⟩
  have room : 0< top.fuel:=by omega
  have next : (afterTraining (((P.take (j+1)).map Fin.val).foldl tick initial)).rows=rows++[row] := by
    rw [List.take_succ_eq_append_getElem hj,List.map_append,List.foldl_append]
    change (afterTraining (tick state P[j].val)).rows=_
    rw [atRead]
    change r.2.1=.fixed h u c v at mode
    obtain ⟨left,fl⟩ : ∃ f,top.fuel=f+1:=⟨top.fuel-1,by omega⟩
    simp only [tick,trainingTick,←show r=trainSweep a fs top.probe top.digest P[j].val from rfl,
      hit,if_true,fl,mode,afterTraining,row]
  obtain ⟨active,matchRow⟩:=public_lock_identity P T seed a hm hmn hn (j+1) rows row next
  rw [←index] at active matchRow
  have width:=congrArg LearnedRow.width matchRow
  have head:=congrArg LearnedRow.head matchRow
  have ueq:=congrArg LearnedRow.symbol matchRow
  have count:=congrArg LearnedRow.count matchRow
  have veq:=congrArg LearnedRow.next matchRow
  change h=patternHead L at head
  change u=L.u at ueq
  change c=L.c at count
  change v=L.v at veq
  exact ⟨active,width,by simpa only [head,ueq,count,veq] using mode,room⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCompleteProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] publicPatternLoop

theorem public_trained_length (branch : ℕ) (sweep text : Program) (rawExit : Option ℕ) :
    (publicTrainedLoop branch sweep text rawExit).length=noChangeAddress sweep text := by
  let Q:=publicTrainedLoop branch sweep text rawExit
  let setup:=3312+sweep.length+2858+4
  obtain ⟨_,jmp,_,tail⟩:=public_trained_bootstrap_sites branch sweep text rawExit
  change Q[setup+199]?=some _ at jmp
  change ∀ i,Q[(setup+200)+i]?=text[i]? at tail
  have drop : Q.drop (setup+200)=text:=List.ext_getElem? (fun i=> by rw [List.getElem?_drop];exact tail i)
  have le : setup+199< Q.length:=of_getElem?_eq_some (c:=Q) (i:=setup+199) jmp
  have size:=congrArg List.length drop
  rw [List.length_drop] at size
  change Q.length=(setup+200)+text.length
  omega

theorem completed_program_layout (sweep text : Program) :
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let footer:=rawFinalFooter sweep text
    let base:=publicTrainedLoop nc sweep text (some raw)
    let pre:=homogeneousReporterPrefix sweep text
    let Q:=completePatternProgram sweep text
    let extension:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++footer
    Q=publicTrainedLoop nc sweep extension (some raw) ∧
      (∃ tail,Q=seededCountingProgram 174 192 195 288 nc tail) ∧
      (∀ i< noChangeReporterOps.length,Q[nc+i]?=noChangeReporterOps[i]?.map Assignment.instr) ∧
      pre.length=nc+noChangeReporterOps.length ∧ Q[pre.length]?=some (.read 28) ∧
      (∀ i<199,Q[raw+i]?=(patternBootstrapCode raw)[i]?) ∧ Q[raw+199]?=some (.jmp ((3312+sweep.length)+2858+4+200)) := by
  intro nc raw footer base pre Q extension
  have append (a b : Program) : publicTrainedLoop nc sweep (a++b) (some raw)=publicTrainedLoop nc sweep a (some raw)++b := by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,List.append_assoc]
  have linked : Q=publicTrainedLoop nc sweep extension (some raw):=by
    change ((base++_)++_)++_=publicTrainedLoop nc sweep (((text++_)++_)++_) (some raw)
    rw [append,append,append]
  let setup:=3312+sweep.length+2858+4
  obtain ⟨tail,expand⟩:=(public_pattern_loop_layout nc sweep (patternBootstrapCode setup) extension (some raw)).1
  change publicTrainedLoop nc sweep extension (some raw)=firstPublicAdvanceProgram nc setup raw _ at expand
  have counted : ∃ more,Q=seededCountingProgram 174 192 195 288 nc more:=by
    rw [linked,expand]
    simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
      firstPublicRecordProgram,firstAdaptiveProgram,firstAdaptiveRowPrefix,firstAdaptiveLockPrefix,seededCountingProgram,
      List.append_assoc]
    exact ⟨_,rfl⟩
  have blen : base.length=nc:=public_trained_length nc sweep text (some raw)
  have plen : pre.length=nc+noChangeReporterOps.length:=by
    change (base++noChangeReporterOps.map Assignment.instr).length=_
    rw [List.length_append,blen,List.length_map]
  let front:=pre++rootTextCode pre.length
  have ends : front.length=raw:=by
    change (pre++rootTextCode pre.length).length=rawFinalAddress sweep text
    rw [List.length_append,plen];rfl
  have full : Q=front++(patternBootstrapCode raw)++[.jmp (setup+200)]:=(List.append_assoc ..).symm
  refine ⟨linked,counted,?_,plen,?_,?_,?_⟩
  · intro i hi
    have h:=inline_append base (noChangeReporterOps.map Assignment.instr) (rootTextCode pre.length++footer) i
      (by simpa only [List.length_map] using hi)
    have split : Q=base++(noChangeReporterOps.map Assignment.instr++(rootTextCode pre.length++footer)):=by
      change ((base++_)++_)++_=_
      simp only [List.append_assoc]
      rfl
    rw [split,←blen]
    simpa only [List.append_assoc,List.getElem?_map] using h
  · change ((pre++rootTextCode pre.length)++footer)[pre.length]?=some (.read 28)
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i hi
    rw [full,←ends]
    exact inline_append front (patternBootstrapCode front.length) _ i ((pattern_bootstrap_length _).symm ▸ hi)
  · change Q[raw+199]?=some (.jmp (setup+200))
    rw [full,List.getElem?_append_right (by rw [List.length_append,ends,pattern_bootstrap_length]),List.length_append,
      ends,pattern_bootstrap_length,Nat.sub_self]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassCursor -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

theorem text_row_placement (pre post : Program) :
    TextRowAt (pre++readTextRowCode pre.length++post) pre.length := by
  let a:=readTextRowStart.map Assignment.instr
  let b:=scanCountCode.map (offsetInstr (pre.length+8))
  let c:=resetLayoutOps.map Assignment.instr
  let d:=readTextRowReturn.map Assignment.instr
  have s₁ : (pre++a).length=pre.length+8 := by rw [List.length_append]; rfl
  have s₂ : (pre++a++b).length=pre.length+37 := by rw [List.length_append,s₁]; rfl
  have s₃ : (pre++a++b++c).length=pre.length+60 := by rw [List.length_append,s₂]; rfl
  constructor
  · intro j hj
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++post) j hj
  · intro j hj
    have h:=inline_append (pre++a) b (c++d++post) j (by exact hj)
    rw [s₁] at h
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (d++post) j hj
    rw [s₂] at h
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h:=inline_append (pre++a++b++c) d post j hj
    rw [s₃] at h
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForward -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM

theorem text_forward_placement (pre post : Program) (row : ℕ→Program) :
    TextForwardAt (pre++textForwardCode pre.length row++post) pre.length row := by
  let base:=pre.length
  let a:=textForwardGate base (textForwardStop base row)
  let b:=readTextRowCode (base+5)
  let c:=row (base+82)
  let d:=textForwardNext.map Assignment.instr
  let e : Program := [.jmp base]
  have p₁ : (pre++a).length=base+5:=by rw [List.length_append];rfl
  have p₂ : (pre++a++b).length=base+82:=by rw [List.length_append,p₁];rfl
  have p₃ : (pre++a++b++c).length=base+82+c.length:=by rw [List.length_append,p₂]
  have p₄ : (pre++a++b++c++d).length=base+82+c.length+8:=by rw [List.length_append,p₃];rfl
  constructor
  · intro j hj
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc] using inline_append pre a (b++c++d++e++post) j hj
  · have h:=text_row_placement (pre++a) (c++d++e++post)
    rw [p₁] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (d++e++post) j hj
    rw [p₂] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b++c) d (e++post) j hj
    rw [p₃] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a++b++c++d) e post 0 (by rw [show e.length=1 from rfl];decide)
    rw [p₄,Nat.add_zero] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem text_packet_rows {S : Type} (limit : ℕ) (fs : List (FlatStage LeafItem S))
    (rows : PaddingRows fs) (x : Option Label) (total : ℕ) :
    PaddingRows (textPacket limit fs x total).1 := by
  induction fs generalizing x total with
  | nil => cases x <;> exact rows
  | cons f fs ih =>
    cases x with
    | none => exact rows
    | some x =>
      let z := f.update f.state x
      let amt := min limit (total+z.2.1*padWidth f.item)
      intro g hg
      change g∈{f with state:=z.1}::(textPacket limit fs z.2.2 amt).1 at hg
      rcases List.mem_cons.mp hg with first | later
      · subst g; exact rows f List.mem_cons_self
      · exact ih (fun v hv => rows v (List.mem_cons_of_mem _ hv)) z.2.2 amt g later

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixPosition -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

private theorem lemma92TrainingPrefixPosition_pattern_leaf_length {p : ℕ} (a : ZMod p) (items : List LeafItem) (d : ℕ×ZMod p) :
    ((items.map some).foldl (patternStep a) d).1=d.1+(items.flatMap LeafItem.expand).length := by
  induction items generalizing d with
  | nil => simp
  | cons i is ih =>
    cases i <;> simp [patternStep,appendItem,LeafItem.expand,ih,Nat.add_assoc] <;> omega

private theorem lemma92TrainingPrefixPosition_stage_prefix_length {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (wide : 2*(64*(k+1)+33)*ell T.length≤ w) (i : ℕ) (reach : i≤ topIndex (seededBuild P T seed))
    (before afterEvents : TrainingEvents) (pos : patternTail (lvl (seededBuild P T seed) i)=before++afterEvents) :
    2*((before.map LevelEvent.leaf?).foldl (patternStep a) (0,0)).1<2^w := by
  obtain null|⟨pre,e,shape⟩:=List.eq_nil_or_concat before
  · simp [null]
  · rw [List.concat_eq_append] at shape
    subst before
    rw [List.append_assoc,List.singleton_append] at pos
    have fits:=stage_event_length_fits P T seed a k w hm mn hn alphabet wide i reach pre afterEvents e pos
    simpa only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil] using fits

theorem public_pattern_padding_fits {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let packet:=(packetSweep fs (some (.raw P[j].val))).2
    state=.reading fs rows top →
    2*(top.digest.1+1+(packet.leaves.flatMap LeafItem.expand).length)<2^w := by
  intro initial state packet atRead
  obtain ⟨reach,_,seen,later,pos,_,digest⟩:=public_pattern_event_position P T seed a hm mn twice j hj fs rows top atRead
  let items : List LeafItem:=.one (.sym P[j].val)::packet.leaves
  let before:=seen++items.map LevelEvent.leaf
  let rest:=packet.parent.toList.map LevelEvent.done++later
  let L:=lvl (seededBuild P T seed) top.index
  change patternTail L=seen++(.leaf (.one (.sym P[j].val))::(packet.trace++later)) at pos
  have split : patternTail L=before++rest:=by
    simpa only [TopPacket.trace,before,rest,items,List.map_cons,List.append_assoc,List.cons_append] using pos
  have fits:=lemma92TrainingPrefixPosition_stage_prefix_length P T seed a k hm mn hn alphabet wide top.index reach before rest split
  have norm : (items.map (LevelEvent.leaf (α:=Label))).map LevelEvent.leaf?=items.map some := by
    simp only [List.map_map];rfl
  simp only [before,List.map_append,norm,List.foldl_append,←digest,lemma92TrainingPrefixPosition_pattern_leaf_length] at fits
  simpa only [items,List.flatMap_cons,LeafItem.expand,List.singleton_append,List.length_cons,Nat.add_assoc,
    Nat.add_comm 1] using fits

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPaddingTotal -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem packet_expanded_padding {S : Type} (fs : PatternBank S) (rows : PaddingRows fs)
    (limit : ℕ) (parent : Option Label) (total : ℕ) (bounded : total≤ limit) :
    let spec:=packetSweep fs parent
    let actual:=textPacket limit fs parent total
    actual.1=spec.1 ∧ actual.2.1=min limit (total+(spec.2.leaves.flatMap LeafItem.expand).length) ∧
      actual.2.2=spec.2.parent := by
  have repeated (item : LeafItem) (n : ℕ) :
      ((List.replicate n item).flatMap LeafItem.expand).length=n*item.expand.length := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.replicate_succ,List.flatMap_cons,List.length_append,ih,Nat.succ_mul];omega
  induction fs generalizing parent total with
  | nil => cases parent <;> exact ⟨rfl,(min_eq_right bounded).symm,rfl⟩
  | cons f fs ih =>
    cases parent with
    | none => exact ⟨rfl,(min_eq_right bounded).symm,rfl⟩
    | some x =>
      let z:=f.update f.state x
      let next:=min limit (total+z.2.1*padWidth f.item)
      have tail : PaddingRows fs:=fun g hg=> rows g (List.mem_cons_of_mem _ hg)
      obtain ⟨st,sum,last⟩:=ih tail z.2.2 next (Nat.min_le_left ..)
      have width : f.item.expand.length=padWidth f.item := by
        have eq:=rows f List.mem_cons_self
        conv_lhs => rw [eq]
        simp [LeafItem.expand]
      change _ ∧ (textPacket limit fs z.2.2 next).2.1 =
        min limit (total+((List.replicate z.2.1 f.item++(packetSweep fs z.2.2).2.leaves).flatMap LeafItem.expand).length) ∧ _
      let updated : FlatStage LeafItem S:={f with state:=z.1}
      refine ⟨congrArg (List.cons updated) st,?_,last⟩
      rw [sum,List.flatMap_append,List.length_append,repeated,width]
      dsimp only [next]
      omega

private theorem lemma92TrainingPaddingTotal_tick_padding {σ m p : ℕ} (seed : Seeds σ m) (n : ℕ) (a : ZMod p)
    (s : TrainingState LaneMemory p) (x : ℕ) (previous : lemma92TrainingPaddingTotal_RowsArePadding s) :
    lemma92TrainingPaddingTotal_RowsArePadding (trainingTick (canonicalRowInstaller seed n) a s x) := by
  cases s with
  | finished _ => trivial
  | reading fs rows top =>
    let r:=trainSweep a fs top.probe top.digest x
    have raw : PaddingRows fs:=previous
    have st:=(packet_expanded_padding fs raw 0 (some (.raw x)) 0 le_rfl).1
    have eq : r.1=(packetSweep fs (some (.raw x))).1:=(train_sweep_discover a fs top.probe top.digest x []).1
    have next : PaddingRows r.1:=eq.symm ▸ st ▸ text_packet_rows 0 fs raw (some (.raw x)) 0
    have extend (row : LearnedRow) : PaddingRows (r.1++[(canonicalRowInstaller seed n row).1]) := by
      intro f hf
      obtain prior|new:=List.mem_append.mp hf
      · exact next f prior
      · have t:=List.mem_singleton.mp new
        subst f
        rfl
    simp only [trainingTick,←show r=trainSweep a fs top.probe top.digest x from rfl]
    split
    · split <;> first | exact extend _ | trivial
    · exact next

theorem public_padding_lanes {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p)
    (j : ℕ) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    ((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial=.reading fs rows top →
      PaddingRows fs := by
  intro initial received
  have fold (xs : List ℕ) (state : TrainingState LaneMemory p) (old : lemma92TrainingPaddingTotal_RowsArePadding state) :
      lemma92TrainingPaddingTotal_RowsArePadding (xs.foldl (trainingTick (canonicalRowInstaller seed T.length) a) state) := by
    induction xs generalizing state with
    | nil => exact old
    | cons x xs ih => exact ih _ (lemma92TrainingPaddingTotal_tick_padding seed T.length a state x old)
  have ok:=fold ((P.take j).map Fin.val) initial (fun _ h=> by cases h)
  rw [received] at ok
  exact ok

theorem public_pattern_accumulator {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let spec:=packetSweep fs (some (.raw P[j].val))
    let actual:=textPacket ((2^w-1)/2) fs (some (.raw P[j].val)) 0
    state=.reading fs rows top → actual.1=spec.1 ∧ actual.2.2=spec.2.parent ∧
      actual.2.1=(spec.2.leaves.flatMap LeafItem.expand).length ∧ 2*(top.digest.1+1+actual.2.1)<2^w := by
  intro initial state spec actual received
  have pads:=public_padding_lanes P T seed a j fs rows top received
  have fits:=public_pattern_padding_fits P T seed a k hm mn twice hn alphabet wide j hj fs rows top received
  obtain ⟨st,count,last⟩:=packet_expanded_padding fs pads ((2^w-1)/2) (some (.raw P[j].val)) 0 (Nat.zero_le _)
  change 2*(top.digest.1+1+(spec.2.leaves.flatMap LeafItem.expand).length)<2^w at fits
  change actual.2.1=min ((2^w-1)/2) (0+(spec.2.leaves.flatMap LeafItem.expand).length) at count
  rw [Nat.zero_add,min_eq_right (by omega)] at count
  exact ⟨st,last,count,count.symm ▸ fits⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks Dispatch OnlineReport

theorem pattern_packet_padding_rows {S : Type} (fs : List (FlatStage LeafItem S)) (rows : PaddingRows fs)
    (carry : Option Label) : ∀ i∈(packetSweep fs carry).2.leaves,i=.padding (padWidth i) := by
  induction fs generalizing carry with
  | nil => cases carry <;> simp [packetSweep]
  | cons f fs ih =>
    cases carry with
    | none => simp [packetSweep]
    | some x =>
      intro i hi
      simp only [packetSweep,List.mem_append] at hi
      rcases hi with lo|high
      · have eq : i=f.item:=(List.eq_of_mem_replicate lo)
        exact eq ▸ rows f List.mem_cons_self
      · exact ih (fun t ht=> rows t (List.mem_cons_of_mem _ ht)) _ i high

private theorem lemma92PatternPassPacket_pattern_pad_fold {p : ℕ} (a : ZMod p) (xs : List LeafItem)
    (onlyPads : ∀ i∈xs,i=.padding (padWidth i)) (d : ℕ×ZMod p) :
    xs.foldl (fun t i=> appendItem a t i) d=appendItem a d (.padding (xs.map padWidth).sum) := by
  induction xs generalizing d with
  | nil => simp [appendItem]
  | cons i xs ih =>
    have h:=onlyPads i List.mem_cons_self
    have step:=ih (fun y hy=> onlyPads y (List.mem_cons_of_mem _ hy)) (appendItem a d i)
    rw [List.foldl_cons,step]
    conv_lhs => arg 2; rw [h]
    simp [appendItem,pow_add,Nat.add_assoc,mul_assoc]

theorem pattern_packet_finish {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (rows : PaddingRows fs) (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let packet:=packetSweep fs (some (.raw x))
    trainSweep a fs q d x=(packet.1,finishPatternPacket a q d x (packet.2.leaves.map padWidth).sum packet.2.parent) := by
  intro packet
  let digit:=appendItem a d (.one (.sym x))
  have step (xs : List LeafItem) (t : ℕ×ZMod p) :
       (xs.map (LevelEvent.leaf (α:=Label))).foldl (trainSink a) (q,t,false)=
         (q,xs.foldl (fun u i=> appendItem a u i) t,false) := by
    induction xs generalizing t with
    | nil => rfl
    | cons i xs ih => exact ih (appendItem a t i)
  have pads:=lemma92PatternPassPacket_pattern_pad_fold a packet.2.leaves (pattern_packet_padding_rows fs rows _) digit
  unfold trainSweep
  rw [packet_sweep]
  change (packet.1,packet.2.trace.foldl (trainSink a) (q,digit,false))=_
  simp only [TopPacket.trace,List.foldl_append,step,pads]
  cases h : packet.2.parent <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassReceiver -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM OnlineReport

theorem pattern_receiver_at {e phase : ℕ} {Q : Program}
    (hit : ∀ i<21,Q[e+i]?=(patternReceiverCode e phase)[i]?) : PatternReceiverAt Q e phase := by
  refine ⟨hit 0 (by decide),hit 1 (by decide),?_,hit 6 (by decide),?_,hit 19 (by decide),hit 20 (by decide)⟩
  · intro i hi
    change i<4 at hi
    rw [Nat.add_assoc,hit _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<12 at hi
    rw [show e+6+1+i=e+(7+i) by omega,hit _ (by omega)]
    interval_cases i <;> rfl

set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

theorem pattern_receiver_child {w e phase : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (c : Config w) (site : PatternReceiverAt Q e phase) (pc : c.pc=e)
    (enc : Label→BitVec w) (u : Label) (q : Probe) (init : trainingProbeRep enc c q)
    (active : q.locked=false) (child : c.mem 242=enc u) (carry : (c.mem 234).msb=true) :
    let z:=run Q ω c 2
    z.pc=e+21 ∧ z.mem 0=enc u ∧ trainingProbeRep enc z q ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ r,r≠0 → z.mem r=c.mem r) ∧ z.written=insert 0 c.written := by
  let b:={c with pc:=e+20}
  let z:=b.assign 0 (c.mem 242)
  have run : DynBrooks.run Q ω c 2=z:=by simp [DynBrooks.run,Function.iterate_succ_apply',step,pc,site.branch,site.child,b,z,carry]
  rw [run]
  have same (r : ℕ) (h : r≠0) : z.mem r=c.mem r:=Function.update_of_ne h ..
  refine ⟨rfl,by simpa [z,Config.assign,b] using child,?_,rfl,rfl,rfl,same,rfl⟩
  cases q with
  | fixed h u n v => simp [Probe.locked] at active
  | first => exact init
  | symbol h | counting h u n => simpa only [trainingProbeRep,same 1 (by decide),same 2 (by decide),same 3 (by decide),same 6 (by decide)] using init

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem forward_code_size (e : ℕ) (row : ℕ→Program) :
    e+(textForwardCode e row).length=textForwardStop e row:=by
  simp only [textForwardCode,List.length_append,List.length_map]
  change e+(5+77+(row (e+82)).length+8+1)=_
  unfold textForwardStop
  omega

theorem pattern_sweep_callback (e : ℕ) (row : ℕ→Program) :
    e+(patternSweepProgram e row).length=patternScanReceiver e row+21:=by
  simp only [patternSweepProgram,List.length_append,List.length_map]
  have size : ∀ a b,(patternReceiverCode a b).length=21:=fun _ _=> rfl
  simp only [size,patternScanEntry,patternScanReceiver]
  rw [←forward_code_size]
  omega

theorem pattern_sweep_at (pre post : Program) (row : ℕ→Program) :
    PatternSweepAt (pre++patternSweepProgram pre.length row++post) pre.length row:=by
  let e:=pre.length
  let a:=patternScanSave.map Assignment.instr
  let b:=patternScanSetup.map Assignment.instr
  let f:=textForwardCode (patternScanEntry e) row
  let r:=patternScanRestore.map Assignment.instr
  let v:=patternReceiverCode (patternScanReceiver e row) (patternScanReceiver e row+21+2858)
  have ea : (pre++a).length=e+patternScanSave.length:=by simp [a,e]
  have eb : (pre++a++b).length=patternScanEntry e:=by simp [patternScanEntry,e,a,b,Nat.add_assoc]
  have ef : (pre++a++b++f).length=textForwardStop (patternScanEntry e) row:=by rw [List.length_append,eb];exact forward_code_size ..
  have er : (pre++a++b++f++r).length=patternScanReceiver e row:=by simp only [List.length_append,ef,List.length_map,r,patternScanReceiver]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++f++r++v++post) i (by simpa only [a,List.length_map] using hi)
  · intro i hi
    have hit:=inline_append (pre++a) b (f++r++v++post) i (by simpa only [b,List.length_map] using hi)
    rw [ea] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc,List.getElem?_map] using hit
  · have hit:=text_forward_placement (pre++a++b) (r++v++post) row
    rw [eb] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc] using hit
  · intro i hi
    have hit:=inline_append (pre++a++b++f) r (v++post) i (by simpa only [r,List.length_map] using hi)
    rw [ef] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc,List.getElem?_map] using hit
  · apply pattern_receiver_at
    intro i hi
    have hit:=inline_append (pre++a++b++f++r) v post i (by exact hi)
    rw [er] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc] using hit

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanPlacement -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem pattern_sweep_at_of_inline {Q : Program} {e : ℕ} (row : ℕ→Program)
    (hit : ∀ i<(patternSweepProgram e row).length,Q[e+i]?=(patternSweepProgram e row)[i]?) :
    PatternSweepAt Q e row:=by
  let code:=patternSweepProgram e row
  have pos : 0< code.length:=by
    have eq:=pattern_sweep_callback e row
    have fw:=forward_code_size (patternScanEntry e) row
    dsimp only [patternScanReceiver,patternScanEntry] at eq fw
    change e+code.length=_ at eq
    omega
  have zero:=hit 0 pos
  change Q[e+0]?=code[0]? at zero
  rw [Nat.add_zero,List.getElem?_eq_getElem pos] at zero
  have inQ : e≤ Q.length:=Nat.le_of_lt (List.getElem?_eq_some_iff.mp zero).1
  have seg : (Q.drop e).take code.length=code:=by
    apply List.ext_getElem?
    intro i
    by_cases yes : i< code.length
    · rw [List.getElem?_take_of_lt yes,List.getElem?_drop]
      exact hit i yes
    · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
  let pre:=Q.take e
  let post:=(Q.drop e).drop code.length
  have pLen : pre.length=e:=by simp [pre,Nat.min_eq_left inQ]
  have defn : (pre++code)++post=Q:=by
    rw [List.append_assoc,←seg,List.take_append_drop,List.take_append_drop]
  have placed:=pattern_sweep_at pre post row
  rw [pLen] at placed
  change PatternSweepAt (pre++code++post) e row at placed
  rwa [defn] at placed

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPublicReceiver -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 5500
set_option maxHeartbeats 900000

theorem public_pattern_packet_model {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p:=.reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let actual:=textPacket ((2^w-1)/2) fs (some (.raw P[j].val)) 0
    let step:=trainSweep a fs top.probe top.digest P[j].val
    state=.reading fs rows top →
    step=(actual.1,finishPatternPacket a top.probe top.digest P[j].val actual.2.1 actual.2.2) ∧
      2*(top.digest.1+1+actual.2.1)<2^w := by
  intro initial state actual step atRead
  let spec:=packetSweep fs (some (.raw P[j].val))
  obtain ⟨lanes,parent,size,margin⟩:=public_pattern_accumulator P T seed a k hm mn twice hn alphabet wide j hj fs rows top atRead
  have pads:=public_padding_lanes P T seed a j fs rows top atRead
  have allPads:=pattern_packet_padding_rows fs pads (some (.raw P[j].val))
  have exactSum (ls : List LeafItem) (all : ∀ z∈ls,z=.padding (padWidth z)) :
      (ls.flatMap LeafItem.expand).length=(ls.map padWidth).sum:=by
    induction ls with
    | nil => rfl
    | cons u us ih =>
      have tail:=ih (fun z hz=> all z (List.mem_cons_of_mem _ hz))
      have one : u.expand.length=padWidth u:=by conv_lhs => rw [all u List.mem_cons_self];simp [LeafItem.expand]
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,one,tail]
  refine ⟨?_,margin⟩
  change actual.1=spec.1 at lanes
  change actual.2.2=spec.2.parent at parent
  change actual.2.1=(spec.2.leaves.flatMap LeafItem.expand).length at size
  rw [lanes,parent,size,exactSum _ allPads]
  exact pattern_packet_finish a fs pads top.probe top.digest P[j].val

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternInvariant -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

theorem public_pattern_state_succ {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) (hj : j< P.length) :
    publicPatternState P T s a (j+1)=trainingTick (canonicalRowInstaller s T.length) a
      (publicPatternState P T s a j) P[j].val := by
  simp only [publicPatternState,List.take_succ_eq_append_getElem hj,List.map_append,List.foldl_append,
    List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]

theorem word_from_nat {w n : ℕ} {u : BitVec w} (h : u.toNat=n) : u=BitVec.ofNat w n := by
  rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternStep -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

theorem counted_pattern_word_sites (row textRow : ℕ→Program) :
    PatternWordSites (countedPatternProgram (patternSweepProgram 3312 row) textRow) row := by
  let sweep:=patternSweepProgram 3312 row
  let text:=learnedTerminalProgram sweep textRow
  let nc:=noChangeAddress sweep text
  let raw:=rawFinalAddress sweep text
  let pre:=homogeneousReporterPrefix sweep text
  let ext:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++rawFinalFooter sweep text
  let callback:=3312+sweep.length
  let setup:=callback+2858+4
  let Q:=countedPatternProgram sweep textRow
  have linked : Q=publicPatternLoop nc sweep (patternBootstrapCode setup) ext (some raw):=
    (completed_program_layout sweep text).1
  have layout:=public_pattern_loop_layout nc sweep (patternBootstrapCode setup) ext (some raw)
  rw [←linked] at layout
  obtain ⟨_,read,scan,done,route,_⟩:=layout
  have addr : 3312+sweep.length=patternScanReceiver 3312 row+21:=pattern_sweep_callback 3312 row
  rw [addr] at done route
  exact ⟨read,pattern_sweep_at_of_inline row scan,done,route⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternPromote -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
attribute [local irreducible] DynBrooks.run

theorem pattern_fields_append {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (meaning : TextRowMeaning LaneMemory)
    (fs : PatternBank LaneMemory) (i : ℕ) (fresh : PatternBornRow (w:=w) P T s meaning i) (atLevel : fs.length=i) (payload : ℕ→List Bool) (row : List Bool) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let cap:=countHashBits σ P.length i L.c
    PatternRowFields P T s meaning fs payload → row.length=countPayloadBits σ P.length T.length i L.c →
    (∀ u< row.length,u< cap ∨ 2*cap≤ u → row[u]?.getD false=(promotionInitialRow (w:=w) P T s i)[u]?.getD false) →
    PatternRowFields P T s meaning (fs++[((canonicalRowInstaller s T.length) (hierarchyRow L)).1]) (Function.update payload i row) := by
  intro B L cap prior sz bits j stage atRow
  by_cases before : j < i
  · rw [List.getElem?_append_left (atLevel.symm ▸ before)] at atRow
    rw [Function.update_of_ne before.ne]
    exact prior j stage atRow
  · rw [List.getElem?_append_right (atLevel.symm ▸ (Nat.le_of_not_gt before)),atLevel] at atRow
    have eqn : j=i:=by
      by_contra ne
      rw [List.getElem?_eq_none (by simp;omega)] at atRow
      cases atRow
    subst j
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at atRow
    subst stage
    exact ⟨rfl,by simpa only [Function.update_self] using fresh row sz bits⟩

theorem pattern_promoting_core (k : ℕ) : ∃ C : ℕ,∀ {σ w j K : ℕ} {Q : Program}
    (P T : List (Fin σ)) (s : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (hj : j< P.length) (row : ℕ→Program) (sites : PatternWordSites Q row) (ω : Tape w) (c : Config w) (pc : c.pc=3310)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (meaning : ℕ→TextRowMeaning LaneMemory)
    (child : PatternChildKernels P T s a ω Q row meaning)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters (residualPrime T.length P.length σ : ℕ))
    (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    let cb:=patternScanReceiver 3312 row+21
    PublicPrefixLockHandoff P T Q cb (cb+2858) K ω (s,a) →
    publicPatternState P T s a j=.reading fs rows top → 0< top.index →
    PatternReadRegisters P a top c → PatternPassStorage P T s top.index c payload initial →
    PromotionRowCursor σ P.length p ω a top.index c.coinPos → PatternRowFields P T s (meaning j) fs payload →
    c.written⊆trainedParentArena w σ P.length T.length (seededBuild P T s) top.index →
    (trainSweep a fs top.probe top.digest P[j].val).2.2.2=true →
    PatternWordResult P T s a ω Q row (meaning (j+1)) j c := by
  obtain ⟨W,walk⟩:=public_pattern_scan_from_read_between k
  refine ⟨max W (2*(64*(k+1)+33)),?_⟩
  intro σ w j K Q P T s hm mn twice hn alpha wide hj row sites ω c pc a meaning child fs rows top payload initial p cb
    locks state pos regs data cur fields arena hit
  letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let B:=seededBuild P T s
  let L:=lvl B top.index
  let D:=lvl B (top.index+1)
  let x:=P[j]
  let f:=feed c [(streamWords P T).getD j 0]
  let pkt:=textPacket ((2^w-1)/2) fs (some (.raw x.val)) 0
  let r:=trainSweep a fs top.probe top.digest x.val
  have A : W*ell T.length≤ w:=(Nat.mul_le_mul_right _ (le_max_left ..)).trans wide
  have wideD : 2*(64*(k+1)+33)*ell T.length≤ w:=(Nat.mul_le_mul_right _ (le_max_right ..)).trans wide
  obtain ⟨fs',rows',t',atOld,sz,idx,_,_,openProbe⟩:=public_training_live P T s a j
  change publicPatternState P T s a j=.reading fs' rows' t' at atOld
  rw [state] at atOld;cases atOld
  have len : fs.length=top.index:=sz.trans idx.symm
  have live:=(public_sweep_lock P T s a hm mn twice j hj fs rows top state hit).1
  obtain ⟨t,loc,inp,out,coin,sink,_,carry,_,⟨new,stored,agree⟩,keep,foot⟩:=
    walk P T s hm mn twice hn alpha A hj pos live.le row sites.read sites.sweep ω c pc fs len top.probe top.digest
      openProbe payload initial (meaning j) (meaning (j+1)) data regs.sink regs.unit arena fields
      (child.stopped j hj fs rows top state) (child.evaluator j hj fs rows top state)
  let b:=run Q ω f t
  let d:=run Q ω b 2
  obtain ⟨model,_⟩:=public_pattern_packet_model P T s a k hm mn twice hn alpha wideD j hj fs rows top state
  change r=(pkt.1,finishPatternPacket a top.probe top.digest x.val pkt.2.1 pkt.2.2) at model
  have somePar : ∃ v,pkt.2.2=some v:=by
    cases h:pkt.2.2 with
    | some v => exact ⟨v,rfl⟩
    | none => change r.2.2.2=true at hit;rw [model,h] at hit;cases hit
  obtain ⟨v,sent⟩:=somePar
  obtain ⟨dp,value,dprobe,di,dout,dc,frame,dW⟩:=pattern_receiver_child ω b sites.sweep.recv loc
    (packedLabelWord w σ P.length top.index) v top.probe sink.probe openProbe (carry.value v sent)
    (carry.flag.trans (congrArg Option.isSome sent))
  have dh := stored.frame (c:=d) (fun n hr=> frame n (by omega))
  have dk (n : ℕ) (hr : n=8 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=32 ∨ n=170 ∨ n=172) :
      d.mem n=c.mem n:=(frame n (by omega)).trans (keep n hr)
  let ar:=trainedParentArena w σ P.length T.length B top.index
  have fixed : Finset.range 512⊆ar:=Finset.subset_union_left.trans Finset.subset_union_left
  have dw : d.written⊆ar:=by
    rw [show d.written=insert 0 b.written from dW]
    exact Finset.insert_subset (fixed (by decide)) (foot t le_rfl)
  have dCur : PromotionRowCursor σ P.length p ω a top.index d.coinPos:=(dc.trans coin).symm ▸ cur
  have par:=(public_pattern_accumulator P T s a k hm mn twice hn alpha wideD j hj fs rows top state).2.1
  change pkt.2.2=(packetSweep fs (some (.raw x.val))).2.parent at par
  have val (u : Label) (h : (packetSweep fs (some (.raw x.val))).2.parent=some u) :
      d.mem 0=packedLabelWord w σ P.length top.index u:=by
    have same : v=u:=Option.some.inj (sent.symm.trans (par.trans h))
    exact same ▸ value
  have gate:=locks j hj fs rows top state hit (top.index-1) (by omega)
  dsimp only at gate
  rw [Nat.sub_add_cancel pos] at gate
  obtain ⟨u,zp,newTop,_,zi,zo,zCursor,⟨dataRow,zStored,imm⟩,_,timer,zarea⟩:=gate d new initial dp dh
    ((dk 13 (by decide)).trans regs.width) ((dk 15 (by decide)).trans regs.fuel) dw dCur
    ((dk 8 (by decide)).trans regs.unit) dprobe val
  let z:=run Q ω d u
  let top' : TopRegisters p:=⟨top.fuel-1,top.index+1,D.w,.symbol (patternHead D),(0,0)⟩
  let fs':=r.1++[((canonicalRowInstaller s T.length) (hierarchyRow L)).1]
  have after : publicPatternState P T s a (j+1)=.reading fs' (rows++[hierarchyRow L]) top':=by
    rw [public_pattern_state_succ P T s a j hj,state]
    exact public_training_promote P T s a hm mn twice j hj fs rows top state hit
  have R : PatternReadRegisters P a top' z:=by
    refine ⟨⟨newTop.probe,?_,?_,newTop.lock⟩,word_from_nat newTop.nodeWidth,newTop.fuelWord,newTop.unit,
      (congrArg BitVec.toNat (newTop.residual.trans (dk 16 (by decide)))).trans regs.residual,
      (congrArg BitVec.toNat (newTop.modulus.trans (dk 17 (by decide)))).trans regs.modulus,
      (congrArg BitVec.toNat (newTop.deadlineWord.trans (dk 32 (by decide)))).trans regs.deadline⟩
    · rw [newTop.digestLength];rfl
    · rw [newTop.digest];change 0=(0:ZMod p).val;simp
  have oldFields : PatternRowFields P T s (meaning (j+1)) r.1 new:=by
    rw [model];exact agree
  have size:=zStored.lengths top.index (by omega)
  simp only [Function.update_self] at size
  have newFields:=pattern_fields_append P T s (meaning (j+1)) r.1 top.index (child.birth j hj fs rows top state hit)
    ((train_sweep_lock a fs top.probe top.digest x.val).1.trans len) new dataRow oldFields size imm
  have reached : Reach Q ω f z:=(show Reach Q ω f b from ⟨t,rfl⟩).trans
    ((show Reach Q ω b d from ⟨2,rfl⟩).trans ⟨u,rfl⟩)
  exact ⟨z,reached,zp,zi.trans (di.trans inp),zo.trans (dout.trans out),timer.trans (dk 172 (by decide)),
    fs',rows++[hierarchyRow L],top',Function.update new top.index dataRow,initial,after,Nat.zero_lt_succ _,R,zStored,zCursor,
    newFields,(zarea u le_rfl).1⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternKernelClosure -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
attribute [local irreducible] publicPatternLoop DynBrooks.run

theorem counted_pattern_from_children (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∀ {σ : ℕ}
    (P T : List (Fin σ)) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (s : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (row textRow : ℕ→Program)
    (meaning : ℕ→TextRowMeaning LaneMemory) (Kread Klast Klock : ℕ),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let p : ℕ:=residualPrime n m σ
    letI : NeZero p:=⟨(residualPrime n m σ).property.ne_zero⟩
    let sweep:=patternSweepProgram 3312 row
    let Q:=countedPatternProgram sweep textRow
    let read:=learnedReadAddress sweep
    let cb:=3312+sweep.length
    let change:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    ∀ (ω : Tape w),P≠List.replicate m (P[0]'hm) → PatternBornRow (w:=w) P T s (meaning (change+1)) 0 →
    PublicFirstPatternRead P T hm Q Kread ω (s,a) → PublicFinalChange P T hm Q read Klast ω (s,a) →
    PublicPrefixLockHandoff P T Q cb (cb+2858) Klock ω (s,a) →
    PatternChildKernels P T s a ω Q row meaning →
    (∀ j,change+1≤ j → j< m → CountedLivePrefix P T s a ω Q meaning j) ∧ CountedLearnedExit P T s a ω Q read (meaning m) := by
  obtain ⟨U,complete⟩:=pattern_all_changes k
  obtain ⟨V,next⟩:=pattern_quiet_core k
  obtain ⟨Z,promote⟩:=pattern_promoting_core k
  refine ⟨max U (max V Z),?_⟩
  intro cw wide σ P T hm mn twice hn alpha s a row textRow meaning Kread Klast Klock m n w p sweep Q read cb change
    ω nc born start rawLast locks child
  letI : NeZero p:=⟨(residualPrime n m σ).property.ne_zero⟩
  have vW : V*ell n≤ w:=Nat.mul_le_mul_right _ ((le_max_left V Z).trans ((le_max_right ..).trans wide))
  have zW : Z*ell n≤ w:=Nat.mul_le_mul_right _ ((le_max_right V Z).trans ((le_max_right ..).trans wide))
  apply complete cw ((le_max_left ..).trans wide) P T hm mn twice hn alpha s a row textRow meaning Kread Klast ω nc born start rawLast
  intro j earlier hj c pc core
  obtain ⟨fs,rows,top,payload,initial,model,pos,regs,stored,cur,fields,within⟩:=core
  have sites:=counted_pattern_word_sites row textRow
  by_cases hit : (trainSweep a fs top.probe top.digest P[j].val).2.2.2=true
  · have loc : cb=patternScanReceiver 3312 row+21:=pattern_sweep_callback 3312 row
    rw [loc] at locks
    exact promote P T s hm mn twice hn alpha zW hj row sites ω c pc a meaning child fs rows top payload initial
      locks model pos regs stored cur fields within hit
  · exact next P T s hm mn twice hn alpha vW hj row sites ω c pc a meaning child fs rows top payload initial
      model pos regs stored cur fields within (Bool.eq_false_iff.mpr hit)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem solution (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∀ {σ : ℕ}
    (P T : List (Fin σ)) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (s : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (row textRow : ℕ→Program)
    (meaning : ℕ→TextRowMeaning LaneMemory) (Kread Klast Klock : ℕ),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let p : ℕ:=residualPrime n m σ
    letI : NeZero p:=⟨(residualPrime n m σ).property.ne_zero⟩
    let sweep:=patternSweepProgram 3312 row
    let Q:=countedPatternProgram sweep textRow
    let read:=learnedReadAddress sweep
    let cb:=3312+sweep.length
    let change:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    ∀ (ω : Tape w),P≠List.replicate m (P[0]'hm) → PatternBornRow (w:=w) P T s (meaning (change+1)) 0 →
    PublicFirstPatternRead P T hm Q Kread ω (s,a) → PublicFinalChange P T hm Q read Klast ω (s,a) →
    PublicPrefixLockHandoff P T Q cb (cb+2858) Klock ω (s,a) →
    PatternChildKernels P T s a ω Q row meaning →
    (∀ j,change+1≤ j → j< m → CountedLivePrefix P T s a ω Q meaning j) ∧ CountedLearnedExit P T s a ω Q read (meaning m) :=
  @ExactPatternStream.ImplementationProof.counted_pattern_from_children k
