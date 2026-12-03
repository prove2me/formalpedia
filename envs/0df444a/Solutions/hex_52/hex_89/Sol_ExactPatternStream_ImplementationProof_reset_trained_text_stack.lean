-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.reset_trained_text_stack
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:50:12.20625+00:00
-- url     : https://prove2.me/submissions/be8c74a9-9acb-4bf2-98ed-8889ca407735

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

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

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

/- Stage.PackedWord -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem extract_word {w : ℕ} (hw : 0< w) (x : BitVec w) (j : ℕ) :
    (x >>> j) &&& 1 = bitWord w (x.getLsbD j) := by
  ext k hk
  rw [←BitVec.getLsbD_eq_getElem hk,←BitVec.getLsbD_eq_getElem hk]
  by_cases h : k=0 <;> cases hv : x.getLsbD j <;> simp [bitWord,h,hw,hv]

end ExactPatternStream.PackedRAM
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

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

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

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_block {P Q : Program} {base w : ℕ} (ω : ℕ → BitVec w)
    (body : ∀ i< Q.length, P[base+i]?=Q[i]?) (fall : ∀ I∈Q,FallThrough I)
    (c : Config w) (pc : c.pc=0) (t : ℕ) (ht : t≤ Q.length) :
    run P ω (atBase base c) t = atBase base (run Q ω c t) ∧
      (run Q ω c t).pc=t := by
  induction t with
  | zero => exact ⟨rfl,pc⟩
  | succ t ih =>
    obtain ⟨rec,ctr⟩ := ih (by omega)
    rw [run_succ,run_succ,rec]
    generalize hc : run Q ω c t=d at ctr ⊢
    have hi : t< Q.length := by omega
    have hinst : Q[t]?=some Q[t] := List.getElem?_eq_getElem hi
    have hP := (body t hi).trans hinst
    have hQ := fall Q[t] (List.getElem_mem hi)
    cases he : Q[t] with
    | halt | jmp _ | bltz _ _ | read _ => simp [he,FallThrough] at hQ
    | _ => simp [step,atBase,ctr,hP,hinst,he,Config.assign,Nat.add_assoc]

end ExactPatternStream.MachineProof
end

/- Stage.PackedAccess -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem addr_spec {w : ℕ} (c : Config w) (width : (c.mem 2).toNat=w)
    (h : (c.mem 3).toNat + (c.mem 1).toNat / w < 2^w) :
    addr c = (c.mem 3).toNat + (c.mem 1).toNat / w := by
  simp [addr,BitVec.toNat_add,BitVec.toNat_udiv,width,Nat.mod_eq_of_lt h]

private theorem lemma92PackedAccess_address_nat {w : ℕ} (c : Config w) :
    ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat)%2^w = addr c := by
  simp [addr,BitVec.toNat_udiv]

private theorem lemma92PackedAccess_frame (a : ℕ) (h : 10≤ a) :
    a≠5 ∧ a≠6 ∧ a≠7 ∧ a≠8 ∧ a≠9 := by omega

theorem get_result {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (ha : 10 ≤ addr c) :
    (run getProgram ω c 7).mem 7 = ((c.mem (addr c)) >>> offset c) &&& 1 := by
  obtain ⟨h5,h6,h7,h8,h9⟩ := lemma92PackedAccess_frame _ ha
  simp [run,Function.iterate_succ_apply',step,Config.assign,getProgram,Function.update,pc,
    BitVec.udiv_eq,BitVec.umod_eq,lemma92PackedAccess_address_nat,BitVec.toNat_umod,offset,h5,h6]

theorem get_correct {w : ℕ} (hw : 0< w) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=0) (width : (c.mem 2).toNat=w) (base : 10≤(c.mem 3).toNat)
    (cap : (c.mem 3).toNat + (c.mem 1).toNat / w < 2^w) :
    (run getProgram ω c 7).mem 7 =
      bitWord w (readBit c.mem (c.mem 3).toNat (c.mem 1).toNat) := by
  have ha := addr_spec c width cap
  rw [get_result ω c pc (ha.symm ▸ base.trans (Nat.le_add_right _ _)),ha]
  simpa [offset,width,readBit] using
    extract_word hw (c.mem ((c.mem 3).toNat+(c.mem 1).toNat/w)) ((c.mem 1).toNat%w)

end ExactPatternStream.PackedRAM
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_step {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (ω : ℕ → BitVec w) (c : Config w) (below : c.pc< s) :
    step P ω (atBase b c)=atBase b (step Q ω c) := by
  have inst:=contains c.pc below
  cases eqn : Q[c.pc]? with
  | none => simp [step,atBase,inst,eqn]
  | some I =>
    simp only [eqn,Option.map_some] at inst
    cases I <;> simp only [step,atBase,inst,eqn,offsetInstr,Config.assign]
    all_goals first | rfl | simp [Nat.add_assoc]
    all_goals split <;> rfl

private theorem lemma92InlineBoundary_frozen {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (h : step Q ω c=c) (t : ℕ) : run Q ω c t=c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,ih,h]

theorem inline_to_boundary {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length ≤ s+1) (atExit : Q[s]?=none ∨ Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=s) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  classical
  have ex : ∃ t,(run Q ω c t).pc=s := ⟨t,atT ▸ exitPC⟩
  let k:=Nat.find ex
  have hit : (run Q ω c k).pc=s := Nat.find_spec ex
  have kt : k≤ t := Nat.find_min' ex (atT ▸ exitPC)
  have track {j l : ℕ} (hj : j≤ l) (h : step Q ω (run Q ω c j)=run Q ω c j) :
      run Q ω c l=run Q ω c j := by
    rw [show l=j+(l-j) by omega,run_add,lemma92InlineBoundary_frozen ω _ h]
  have same : run Q ω c k=d :=
    (track kt (by rcases atExit with h|h <;> simp [step,hit,h])).symm.trans atT
  have below (j : ℕ) (hj : j< k) : (run Q ω c j).pc< s := by
    have ne : (run Q ω c j).pc≠s := Nat.find_min ex hj
    by_contra! ge
    have bound : Q.length≤(run Q ω c j).pc := by omega
    have stuck := track hj.le (by simp [step,List.getElem?_eq_none bound])
    exact ne (stuck ▸ hit)
  have states (j : ℕ) (hj : j≤ k) : run P ω (atBase b c) j=atBase b (run Q ω c j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ,run_succ,ih (by omega),atBoundary_step contains ω _ (below j (by omega))]
  exact ⟨k,kt,(states k le_rfl).trans (congrArg (atBase b) same),states⟩

theorem inline_to_end {P Q : Program} {b w : ℕ} (contains : AtBoundary P Q b Q.length)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=Q.length) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) :=
  inline_to_boundary contains (Nat.le_succ _) (.inl (List.getElem?_eq_none le_rfl)) ω c d t atT exitPC

end ExactPatternStream.MachineProof
end

/- Stage.PackedRecordArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem binary_horner_cons (accum : Nat) (b : Bool) (bits : List Bool) :
    (2*accum+b.toNat)*2^bits.length+(BitVec.ofBoolListBE bits).toNat =
      accum*2^(b::bits).length+(BitVec.ofBoolListBE (b::bits)).toNat := by
  simp only [List.length_cons,BitVec.ofBoolListBE,BitVec.toNat_cons',Nat.shiftLeft_eq,
    Nat.pow_succ,Nat.add_mul]
  have cover : 2*accum*2^bits.length=accum*(2^bits.length*2) := by
    rw [Nat.mul_comm 2 accum,Nat.mul_assoc,Nat.mul_comm 2 (2^bits.length)]
  rw [cover,Nat.add_assoc]

theorem decode_reversed_test_bits {c d : Nat} (fit : c<2^d) :
    (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).toNat=c := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).getLsbD j=c.testBit j
  rw [BitVec.getLsbD_ofBoolListBE,show ((List.range d).reverse.map fun j => c.testBit j).length=d by simp]
  by_cases h : j< d
  · have valid : d-1-j< d := by omega
    have rev : d-1-(d-1-j)=j := by omega
    simp [h,List.getD_eq_getElem?_getD,valid,List.getElem_reverse,rev]
  · have p : 2^d≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit p)]

theorem header_zero_test {w : Nat} (hw : 0< w) (x : BitVec w) (small : 2*x.toNat<2^w) :
    (x-1).msb=decide (x.toNat=0) := by
  by_cases zero : x.toNat=0
  · have eq : x=0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    simp [eq,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · rw [decide_eq_false zero]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have nowrap : ¬ BitVec.usubOverflow x 1 := by
      simp [BitVec.usubOverflow,BitVec.toNat_one hw]
      omega
    rw [BitVec.toNat_sub_of_not_usubOverflow nowrap]
    change 2*(x.toNat-(1#w).toNat)<2^w
    rw [BitVec.toNat_one hw]
    omega

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordNavigation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

private theorem lemma92PackedRecordNavigation_scanCount_readOnly : ∀ I∈scanCountCode,lemma92PackedRecordNavigation_ScanReadOnly scanCountCells I := by
  intro I h
  simp only [scanCountCode,getProgram,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [lemma92PackedRecordNavigation_ScanReadOnly,WritesWithin,scanCountCells]

private theorem lemma92PackedRecordNavigation_scanCount_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run scanCountCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉scanCountCells,d.mem a=c.mem a) ∧ d.written⊆c.written∪scanCountCells := by
  have one (q : Config w) :
      let d := step scanCountCode ω q
      d.input=q.input ∧ d.output=q.output ∧ d.coinPos=q.coinPos ∧
        (∀ a∉scanCountCells,d.mem a=q.mem a) ∧ d.written⊆q.written∪scanCountCells := by
    cases e : scanCountCode[q.pc]? with
    | none => simp [step,e,Finset.subset_union_left]
    | some i =>
      have h := lemma92PackedRecordNavigation_scanCount_readOnly i (List.mem_of_getElem? e)
      have fixed (k : ℕ) (hk : k∈scanCountCells) (v : BitVec w) :
          (∀ a∉scanCountCells,(q.assign k v).mem a=q.mem a) ∧
            (q.assign k v).written ⊆ q.written∪scanCountCells := by
        refine ⟨fun a ha=> Function.update_of_ne (by intro he; subst a; exact ha hk) _ _,?_⟩
        exact Finset.insert_subset (Finset.mem_union_right _ hk) Finset.subset_union_left
      cases i <;> simp only [lemma92PackedRecordNavigation_ScanReadOnly,WritesWithin] at h <;>
        simp only [step,e,Config.assign,true_and] <;>
        try exact False.elim h
      all_goals first
        | exact fixed _ h _
        | exact ⟨fun _ _ => trivial, Finset.subset_union_left⟩
        | split <;> simp [Finset.subset_union_left]
  induction t with
  | zero => simp [Finset.subset_union_left]
  | succ t ih =>
    rw [run_succ]
    obtain ⟨h1,h2,h3,h4,h5⟩ := one (run scanCountCode ω c t)
    exact ⟨h1.trans ih.1,h2.trans ih.2.1,h3.trans ih.2.2.1,
      fun a ha=>(h4 a ha).trans (ih.2.2.2.1 a ha),
      h5.trans (Finset.union_subset (ih.2.2.2.2) Finset.subset_union_right)⟩

theorem scan_count_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run scanCountCode ω c t).written⊆c.written∪scanCountCells :=
  (lemma92PackedRecordNavigation_scanCount_frame ω c t).2.2.2.2

private theorem lemma92PackedRecordNavigation_readAt {w : ℕ} (ω : ℕ→BitVec w) (q : Config w)
    (pc : q.pc=2 ∨ q.pc=17) (hw : 0< w) (width : (q.mem 2).toNat=w)
    (hb : 13≤(q.mem 3).toNat) (cap : (q.mem 3).toNat+(q.mem 1).toNat/w<2^w) :
    let z := run scanCountCode ω q 7
    z.pc=q.pc+7 ∧
      z.mem 7=bitWord w (readBit q.mem (q.mem 3).toNat (q.mem 1).toNat) ∧ z.mem 8=1 ∧
      ∀ a, a≠5 → a≠6 → a≠7 → a≠8 → z.mem a=q.mem a := by
  let q₀ := {q with pc:=0}
  have lift : atBase q.pc q₀=q := by simp [q₀,atBase]
  have body : ∀ i< getProgram.length,scanCountCode[q.pc+i]?=getProgram[i]? := by
    intro i hi
    have h : i<7 := hi
    have index : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases pc with pc|pc <;>
      rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [pc,scanCountCode,getProgram]
  have fall : ∀ I∈getProgram,FallThrough I := by
    intro I h
    simp only [getProgram,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  obtain ⟨eqn,t⟩ := inline_block ω body fall q₀ rfl 7 (by decide)
  rw [lift] at eqn
  have heap : 10≤(q₀.mem 3).toNat := (by decide : 10≤13).trans hb
  have yes := get_correct hw ω q₀ rfl width heap cap
  dsimp only
  rw [eqn]
  refine ⟨congrArg (q.pc+·) t,yes,?_,?_⟩
  · simp [atBase,run,Function.iterate_succ_apply',step,getProgram,q₀,Config.assign]
  · intro a h5 h6 h7 h8
    simp [atBase,run,Function.iterate_succ_apply',step,getProgram,q₀,Config.assign,
      Function.update_of_ne,h5,h6,h7,h8]

theorem header_image_of_append {w : ℕ} (q : Config w) (base start : ℕ)
    (pre post : List Bool) (count : ℕ)
    (image : HeaderImage q base start (pre++(countHeader count++post))) :
    HeaderImage q base (start+pre.length) (countHeader count) := by
  intro i hi
  have length : pre.length+i<(pre++(countHeader count++post)).length := by
    simp only [List.length_append]
    omega
  rw [Nat.add_assoc,image _ length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private theorem lemma92PackedRecordNavigation_sameRead {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t base i : ℕ)
    (hb : 13≤ base) :
    readBit (run scanCountCode ω c t).mem base i=readBit c.mem base i := by
  unfold readBit
  rw [(lemma92PackedRecordNavigation_scanCount_frame ω c t).2.2.2.1]
  have ha : 13≤ base+i/w := hb.trans (Nat.le_add_right _ _)
  simp [scanCountCells]
  omega

private theorem lemma92PackedRecordNavigation_bitNat {w : ℕ} (hw : 0< w) (b : Bool) :
    (bitWord w b).toNat=b.toNat := by cases b <;> simp [bitWord,BitVec.toNat_one hw]

private theorem lemma92PackedRecordNavigation_bitSign {w : ℕ} (big : 2<2^w) (b : Bool) :
    (bitWord w b-1).msb=(!b) := by
  have hw : 0< w := by cases w <;> simp_all
  have small : 2*(bitWord w b).toNat<2^w := by
    rw [lemma92PackedRecordNavigation_bitNat hw]
    cases b <;> simp_all <;> omega
  rw [header_zero_test hw (bitWord w b) small,lemma92PackedRecordNavigation_bitNat hw]
  cases b <;> rfl

private theorem lemma92PackedRecordNavigation_advanceNat {w p : ℕ} (x y : BitVec w) (hx : x.toNat=p) (hy : y=1)
    (lim : p+1<2^w) : (x+y).toNat=p+1 := by
  have hw : 0< w := by cases w <;> simp_all
  have one : y.toNat=1 := by rw [hy]; exact BitVec.toNat_one hw
  rw [BitVec.toNat_add,hx,one,Nat.mod_eq_of_lt lim]

private theorem lemma92PackedRecordNavigation_unaryBitRun {w : ℕ} (ω : ℕ→BitVec w) (r : Config w)
    (pc : r.pc=9) (separator : Bool) (sign : (r.mem 7-r.mem 8).msb=separator) :
    run scanCountCode ω r 3=lemma92PackedRecordNavigation_unaryBitState r separator := by
  let a := r.assign 1 (r.mem 1+r.mem 8)
  let b := a.assign 7 (r.mem 7-r.mem 8)
  have locA : a.pc=10 := by simp [a,Config.assign,pc]
  have locB : b.pc=11 := by simp [b,Config.assign,locA]
  have stepA : step scanCountCode ω r=a := by
    rw [step,pc] <;> rfl
  have stepB : step scanCountCode ω a=b := by
    rw [step,locA] <;> simp [scanCountCode,getProgram,b,a,Config.assign]
  have test : (b.mem 7).msb=separator := by simpa [b,Config.assign] using sign
  have stepC : step scanCountCode ω b=lemma92PackedRecordNavigation_unaryBitState r separator := by
    have instr : scanCountCode[11]?=some (.bltz 7 14) := rfl
    rw [step,locB,instr]
    change (if (b.mem 7).msb then {b with pc:=14} else {b with pc:=12})=_
    rw [test]
    cases separator <;> simp [lemma92PackedRecordNavigation_unaryBitState,b,a,Config.assign,pc]
  change run scanCountCode ω r (0+1+1+1)=_
  rw [run_succ,run_succ,run_succ,run_zero,stepA,stepB,stepC]

set_option maxHeartbeats 1000000 in
private theorem lemma92PackedRecordNavigation_unaryLoop {w : ℕ} (ω : ℕ→BitVec w) (q : Config w) (base start d : ℕ)
    (pc : q.pc=2) (ix : (q.mem 1).toNat=start) (width : (q.mem 2).toNat=w)
    (addr : (q.mem 3).toNat=base) (hb : 13≤ base) (init : q.mem 10=0) (zero : q.mem 12=0)
    (big : 2<2^w) (offsetFit : start+2*d+1<2^w) (heapFit : base+(start+2*d+1)/w<2^w)
    (bs : List Bool)
    (image : HeaderImage q base start (List.replicate d true ++ false::bs)) :
    let z := run scanCountCode ω q (12*d+11)
    z.pc=15 ∧ (z.mem 1).toNat=start+d+1 ∧ (z.mem 10).toNat=d ∧
      (z.mem 11).toNat=d ∧ z.mem 12=0 ∧ z.mem 8=1 := by
  have hw : 0< w := by cases w <;> simp_all
  have loop (j : ℕ) (hj : j≤ d) :
      let z := run scanCountCode ω q (12*j)
      z.pc=2 ∧ (z.mem 1).toNat=start+j ∧ (z.mem 10).toNat=j ∧ z.mem 12=0 := by
    induction j with
    | zero => simpa [init,zero] using And.intro pc ix
    | succ j ih =>
      let c := run scanCountCode ω q (12*j)
      obtain ⟨atLoop,idx,cnt,no⟩ := ih (by omega)
      change c.pc=2 at atLoop
      change (c.mem 1).toNat=start+j at idx
      change (c.mem 10).toNat=j at cnt
      change c.mem 12=0 at no
      have width' : (c.mem 2).toNat=w := by
        rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*j)).2.2.2.1 2 (by decide),width]
      have addr' : (c.mem 3).toNat=base := by
        rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*j)).2.2.2.1 3 (by decide),addr]
      have read := lemma92PackedRecordNavigation_readAt ω c (.inl atLoop) hw width' (by omega) (by
        rw [idx,addr']; apply lt_of_le_of_lt _ heapFit
        exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)
      let r := run scanCountCode ω c 7
      obtain ⟨atRead,value,unit,keep⟩ := read
      change r.pc=c.pc+7 at atRead
      have at9 : r.pc=9 := atRead.trans (by rw [atLoop])
      have bit : readBit c.mem base (start+j)=true := by
        rw [lemma92PackedRecordNavigation_sameRead ω q (12*j) base _ hb,image j (by simp; omega)]
        have lt : j< d := by omega
        rw [List.getElem?_append_left (by simpa)]
        simp [lt]
      have sign : (r.mem 7-r.mem 8).msb=false := by
        change r.mem 7=_ at value
        change r.mem 8=1 at unit
        rw [value,unit,idx,addr',bit]
        exact lemma92PackedRecordNavigation_bitSign big true
      have inc := lemma92PackedRecordNavigation_advanceNat (r.mem 1) (r.mem 8)
        (by rw [keep 1 (by decide) (by decide) (by decide) (by decide),idx]) unit
        (show start+j+1<2^w by omega)
      have more := lemma92PackedRecordNavigation_advanceNat (r.mem 10) (r.mem 8)
        (by rw [keep 10 (by decide) (by decide) (by decide) (by decide),cnt]) unit
        (show j+1<2^w by omega)
      have acc : r.mem 12=0 :=
        (keep 12 (by decide) (by decide) (by decide) (by decide)).trans no
      rw [show 12*(j+1)=12*j+(7+(3+2)) by omega,run_add,run_add,run_add]
      change (run scanCountCode ω (run scanCountCode ω r 3) 2).pc=2 ∧ _
      rw [lemma92PackedRecordNavigation_unaryBitRun ω r at9 false sign]
      simp [run,Function.iterate_succ_apply',step,scanCountCode,getProgram,Config.assign,
        lemma92PackedRecordNavigation_unaryBitState,inc,more,Nat.add_assoc,acc,-BitVec.toNat_add]
  let c := run scanCountCode ω q (12*d)
  obtain ⟨atLoop,idx,cnt,no⟩ := loop d le_rfl
  change c.pc=2 at atLoop
  change (c.mem 1).toNat=start+d at idx
  change (c.mem 10).toNat=d at cnt
  change c.mem 12=0 at no
  have width' : (c.mem 2).toNat=w := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d)).2.2.2.1 2 (by decide),width]
  have addr' : (c.mem 3).toNat=base := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d)).2.2.2.1 3 (by decide),addr]
  have read := lemma92PackedRecordNavigation_readAt ω c (.inl atLoop) hw width' (by omega) (by
    rw [idx,addr']; apply lt_of_le_of_lt _ heapFit
    exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)
  let r := run scanCountCode ω c 7
  obtain ⟨atRead,value,unit,keep⟩ := read
  change r.pc=c.pc+7 at atRead
  have at9 : r.pc=9 := atRead.trans (by rw [atLoop])
  have bit : readBit c.mem base (start+d)=false := by
    rw [lemma92PackedRecordNavigation_sameRead ω q (12*d) base _ hb,image d (by simp)]
    rw [List.getElem?_append_right (by simp)]
    simp
  have sign : (r.mem 7-r.mem 8).msb=true := by
    change r.mem 7=_ at value
    change r.mem 8=1 at unit
    rw [value,unit,idx,addr',bit]
    exact lemma92PackedRecordNavigation_bitSign big false
  have inc := lemma92PackedRecordNavigation_advanceNat (r.mem 1) (r.mem 8)
    (by rw [keep 1 (by decide) (by decide) (by decide) (by decide),idx]) unit
    (show start+d+1<2^w by omega)
  have acc : r.mem 12=0 := (keep 12 (by decide) (by decide) (by decide) (by decide)).trans no
  have widthValue : (r.mem 10).toNat=d :=
    (congrArg BitVec.toNat (keep 10 (by decide) (by decide) (by decide) (by decide))).trans cnt
  dsimp only
  rw [show 12*d+11=12*d+(7+(3+1)) by omega,run_add,run_add,run_add]
  change (run scanCountCode ω (run scanCountCode ω r 3) 1).pc=15 ∧ _
  rw [lemma92PackedRecordNavigation_unaryBitRun ω r at9 true sign]
  simp [run,Function.iterate_succ_apply',step,scanCountCode,getProgram,Config.assign,
    lemma92PackedRecordNavigation_unaryBitState,inc,widthValue,acc,-BitVec.toNat_add] <;> exact unit

private theorem lemma92PackedRecordNavigation_bitWord_ofNat {w : ℕ} (bit : Bool) : bitWord w bit=BitVec.ofNat w bit.toNat := by
  cases bit <;> rfl

private theorem lemma92PackedRecordNavigation_binaryGateRun {w : ℕ} (ω : ℕ→BitVec w) (q : Config w)
    (pc : q.pc=15) (empty : Bool) (sign : (q.mem 11-q.mem 8).msb=empty) :
    run scanCountCode ω q 2=lemma92PackedRecordNavigation_binaryGateState q empty := by
  let a := q.assign 7 (q.mem 11-q.mem 8)
  have loc : a.pc=16 := by simp [a,Config.assign,pc]
  have first : step scanCountCode ω q=a := by
    rw [step,pc] <;> rfl
  have test : (a.mem 7).msb=empty := by simpa [a,Config.assign] using sign
  have tail : step scanCountCode ω a=lemma92PackedRecordNavigation_binaryGateState q empty := by
    have instr : scanCountCode[16]?=some (.bltz 7 29) := rfl
    rw [step,loc,instr]
    change (if (a.mem 7).msb then {a with pc:=29} else {a with pc:=17})=_
    rw [test]
    cases empty <;> simp [lemma92PackedRecordNavigation_binaryGateState,a,Config.assign,pc]
  change run scanCountCode ω q (0+1+1)=_
  rw [run_succ,run_succ,run_zero,first,tail]

set_option maxHeartbeats 1000000 in
private theorem lemma92PackedRecordNavigation_binaryLoop {w : ℕ} (ω : ℕ→BitVec w) (q : Config w) (base start accum : ℕ)
    (bits : List Bool) (pc : q.pc=15) (ix : (q.mem 1).toNat=start) (width : (q.mem 2).toNat=w)
    (addr : (q.mem 3).toNat=base) (hb : 13≤ base) (unit : q.mem 8=1)
    (rem : (q.mem 11).toNat=bits.length) (value : q.mem 12=BitVec.ofNat w accum)
    (big : 2<2^w) (lenFit : 2*bits.length<2^w) (offsetFit : start+bits.length<2^w)
    (heapFit : base+(start+bits.length)/w<2^w) (image : HeaderImage q base start bits) :
    let z := run scanCountCode ω q (14*bits.length+2)
    z.pc=29 ∧ (z.mem 1).toNat=start+bits.length ∧ z.mem 10=q.mem 10 ∧
      z.mem 12=BitVec.ofNat w (accum*2^bits.length+(BitVec.ofBoolListBE bits).toNat) ∧ z.mem 8=1 := by
  have hw : 0< w := by cases w <;> simp_all
  have compare (c : Config w) (length : ℕ) (rem : (c.mem 11).toNat=length)
      (unit : c.mem 8=1) (lim : 2*length<2^w) :
      (c.mem 11-c.mem 8).msb=decide (length=0) := by
    rw [unit,header_zero_test hw (c.mem 11) (by omega),rem]
  induction bits generalizing q start accum with
  | nil =>
    have cmp' : (q.mem 11-q.mem 8).msb=true := by simpa using compare q _ rem unit lenFit
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.pow_zero,Nat.mul_one,BitVec.ofBoolListBE,BitVec.toNat_zero]
    rw [lemma92PackedRecordNavigation_binaryGateRun ω q pc true cmp']
    simp [lemma92PackedRecordNavigation_binaryGateState,Config.assign,ix,value,unit,BitVec.ofBoolListBE]
  | cons b bs ih =>
    have cmp' : (q.mem 11-q.mem 8).msb=false := by simpa using compare q _ rem unit lenFit
    let g:=run scanCountCode ω q 2
    have gate : g=lemma92PackedRecordNavigation_binaryGateState q false := lemma92PackedRecordNavigation_binaryGateRun ω q pc false cmp'
    have atGate : g.pc=17 := by rw [gate] <;> rfl
    have saved (a : ℕ) (ha : a≠7) : g.mem a=q.mem a := by
      simp [gate,lemma92PackedRecordNavigation_binaryGateState,Config.assign,Function.update_of_ne,ha]
    have sub : ∀ i, i≤ bs.length+1 → base+(start+i)/w<2^w := by
      intro i hi
      refine lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right ?_) _) heapFit
      simpa only [List.length_cons] using Nat.add_le_add_left hi start
    have read := lemma92PackedRecordNavigation_readAt ω g (.inr atGate) hw
      (by rw [saved 2 (by decide),width])
      (by rw [saved 3 (by decide),addr]; exact hb) (by
        rw [saved 3 (by decide),saved 1 (by decide),addr,ix]
        simpa using sub 0 (by omega))
    let r := run scanCountCode ω g 7
    obtain ⟨atRead,bit,one,keep⟩ := read
    change r.pc=g.pc+7 at atRead
    have at24 : r.pc=24 := atRead.trans (by rw [atGate])
    have idxG : (g.mem 1).toNat=start := (congrArg BitVec.toNat (saved 1 (by decide))).trans ix
    have baseG : (g.mem 3).toNat=base := (congrArg BitVec.toNat (saved 3 (by decide))).trans addr
    have bitAt : readBit q.mem base start=b := by
      simpa using image 0 (by simp)
    have hbit : r.mem 7=bitWord w b := by
      calc
        r.mem 7 = bitWord w (readBit g.mem (g.mem 3).toNat (g.mem 1).toNat) := bit
        _ = bitWord w (readBit g.mem base start) := by rw [baseG,idxG]
        _ = bitWord w b :=
          congrArg (bitWord w) ((lemma92PackedRecordNavigation_sameRead ω q 2 base start hb).trans bitAt)
    have track (a : ℕ) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) (h8 : a≠8) :
        r.mem a=q.mem a := (keep a h5 h6 h7 h8).trans (saved a h7)
    have stepIdx := lemma92PackedRecordNavigation_advanceNat (r.mem 1) (r.mem 8)
      (by rw [track 1 (by decide) (by decide) (by decide) (by decide),ix]) one
      (show start+1<2^w by simp at offsetFit; omega)
    have remNat : (r.mem 11).toNat=bs.length+1 := by
      rw [track 11 (by decide) (by decide) (by decide) (by decide),rem] <;> rfl
    have oneNat : (r.mem 8).toNat=1 := by rw [one]; exact BitVec.toNat_one hw
    have noWrap : ¬BitVec.usubOverflow (r.mem 11) (r.mem 8) := by
      simp [BitVec.usubOverflow,remNat,oneNat]
    have subRem : (r.mem 11-r.mem 8).toNat=bs.length := by
      rw [BitVec.toNat_sub_of_not_usubOverflow noWrap,remNat,oneNat] <;> omega
    have addValue : r.mem 12+r.mem 12+r.mem 7=BitVec.ofNat w (2*accum+b.toNat) := by
      rw [track 12 (by decide) (by decide) (by decide) (by decide),value,hbit,lemma92PackedRecordNavigation_bitWord_ofNat,
        ←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.two_mul]
    let p := run scanCountCode ω r 5
    have atNext : p.pc=15 ∧ (p.mem 1).toNat=start+1 ∧ (p.mem 11).toNat=bs.length ∧
        p.mem 12=BitVec.ofNat w (2*accum+b.toNat) ∧ p.mem 8=1 ∧
        p.mem 10=q.mem 10 ∧ p.mem 2=q.mem 2 ∧ p.mem 3=q.mem 3 := by
      simp [p,run,Function.iterate_succ_apply',step,scanCountCode,getProgram,Config.assign,at24,
        stepIdx,subRem,addValue,track 10 (by decide) (by decide) (by decide) (by decide),
        track 2 (by decide) (by decide) (by decide) (by decide),
        track 3 (by decide) (by decide) (by decide) (by decide),-BitVec.toNat_add,-BitVec.toNat_sub] <;> exact one
    obtain ⟨hp,ip,rp,vp,up,kp,wp,bp⟩ := atNext
    have baseStep (i : ℕ) : readBit p.mem base i=readBit q.mem base i := by
      exact (lemma92PackedRecordNavigation_sameRead ω r 5 base i hb).trans
        ((lemma92PackedRecordNavigation_sameRead ω g 7 base i hb).trans (lemma92PackedRecordNavigation_sameRead ω q 2 base i hb))
    have nextImage : HeaderImage p base (start+1) bs := by
      intro i hi
      rw [baseStep,show start+1+i=start+(i+1) by omega,image (i+1) (by simpa using hi)] <;> rfl
    have fit : start+1+bs.length=start+(b::bs).length := by simp; omega
    obtain ⟨done,pos,keep,aVal,one'⟩ := ih p (start+1) (2*accum+b.toNat) hp ip
      (by rw [wp,width]) (by rw [bp,addr]) up rp vp (by simp at lenFit; omega)
      (by rwa [fit]) (by rwa [fit]) nextImage
    dsimp only
    rw [show 14*(b::bs).length+2=2+(7+(5+(14*bs.length+2))) by simp; omega,run_add,run_add,run_add]
    change (run scanCountCode ω p (14*bs.length+2)).pc=29 ∧ _
    exact ⟨done,pos.trans fit,keep.trans kp,
      aVal.trans (congrArg (BitVec.ofNat w) (binary_horner_cons accum b bs)),one'⟩

theorem scan_count_header {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (base start count : ℕ)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=start) (width : (c.mem 2).toNat=w)
    (address : (c.mem 3).toNat=base) (hb : 13≤ base) (big : 2<2^w)
    (countFits : count<2^w)
    (offsetFit : start+(countHeader count).length<2^w)
    (heapFit : base+(start+(countHeader count).length)/w<2^w)
    (image : HeaderImage c base start (countHeader count)) :
    let d := Nat.clog 2 (count+2)
    let z := run scanCountCode ω c (15+26*d)
    z.pc=29 ∧ (z.mem 1).toNat=start+(countHeader count).length ∧
      (z.mem 10).toNat=d ∧ (z.mem 12).toNat=count ∧ z.mem 8=1 := by
  let d := Nat.clog 2 (count+2)
  let bits := natBits d count
  have len : bits.length=d := by simp [bits,natBits]
  have hlen : (countHeader count).length=2*d+1 := countHeader_len count
  rw [hlen] at offsetFit heapFit
  have off : start+2*d+1<2^w := by omega
  have heap : base+(start+2*d+1)/w<2^w := by rwa [Nat.add_assoc]
  let q := run scanCountCode ω c 2
  have init : q.pc=2 ∧ q.mem 1=c.mem 1 ∧ q.mem 2=c.mem 2 ∧ q.mem 3=c.mem 3 ∧
      q.mem 10=0 ∧ q.mem 12=0 := by
    simp [q,run,Function.iterate_succ_apply',step,scanCountCode,Config.assign,pc]
  obtain ⟨hq,iq,wq,bq,kq,zq⟩ := init
  have headerEq : countHeader count=List.replicate d true ++ false::bits := by
    simp [countHeader,d,bits,List.append_assoc]
  have image' : HeaderImage q base start (List.replicate d true ++ false::bits) := by
    rw [←headerEq]
    intro i hi
    exact (lemma92PackedRecordNavigation_sameRead ω c 2 base _ hb).trans (image i hi)
  let r := run scanCountCode ω q (12*d+11)
  obtain ⟨loc,pos,k,remaining,z,one⟩ := lemma92PackedRecordNavigation_unaryLoop ω q base start d hq
    (by rw [iq,ix]) (by rw [wq,width]) (by rw [bq,address]) hb kq zq big off heap bits image'
  have remaining' : (r.mem 11).toNat=bits.length := remaining.trans len.symm
  have binaryStart : HeaderImage r base (start+d+1) bits := by
    intro i hi
    have within : d+(1+i)<(List.replicate d true ++ false::bits).length := by simp; omega
    rw [lemma92PackedRecordNavigation_sameRead ω q (12*d+11) base _ hb,show start+d+1+i=start+(d+(1+i)) by omega,
      image' _ within,List.getElem?_append_right (by simp)]
    simp [Nat.add_comm 1 i]
  have endOffset : start+d+1+bits.length=start+(countHeader count).length := by rw [len,hlen]; omega
  have wR : (r.mem 2).toNat=w := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d+11)).2.2.2.1 2 (by decide),wq,width]
  have bR : (r.mem 3).toNat=base := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d+11)).2.2.2.1 3 (by decide),bq,address]
  have capBits : count<2^d :=
    (show count< count+2 by omega).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨endPc,endIx,stable,decoded,unit⟩ := lemma92PackedRecordNavigation_binaryLoop ω r base (start+d+1) 0 bits loc pos wR bR hb one
    remaining' z big (by rw [len]; omega) (by rw [len]; omega)
    (by rw [len,show start+d+1+d=start+2*d+1 by omega]; exact heap) binaryStart
  dsimp only
  rw [show 15+26*d=2+((12*d+11)+(14*bits.length+2)) by rw [len]; omega,run_add,run_add]
  refine ⟨endPc,endIx.trans endOffset,(congrArg BitVec.toNat stable).trans k,?_,unit⟩
  rw [decoded]
  have value : (BitVec.ofBoolListBE (natBits d count)).toNat=count :=
    decode_reversed_test_bits capBits
  simp [bits,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFits]

theorem inline_scan_count_header {w entry : ℕ} {Q : Program}
    (code : AtBoundary Q scanCountCode entry 29) (ω : ℕ→BitVec w) (c : Config w)
    (base start count : ℕ) (pc : c.pc=entry) (ix : (c.mem 1).toNat=start)
    (width : (c.mem 2).toNat=w) (address : (c.mem 3).toNat=base) (hb : 13≤ base) (big : 2<2^w)
    (countFits : count<2^w) (offsetFit : start+(countHeader count).length<2^w)
    (heapFit : base+(start+(countHeader count).length)/w<2^w)
    (image : HeaderImage c base start (countHeader count)) :
    ∃ t≤15+26*Nat.clog 2 (count+2),
      let z := run Q ω c t
      z.pc=entry+29 ∧ (z.mem 1).toNat=start+(countHeader count).length ∧
      (z.mem 10).toNat=Nat.clog 2 (count+2) ∧ (z.mem 12).toNat=count ∧ z.mem 8=1 ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ a∉scanCountCells,z.mem a=c.mem a) ∧
      ∀ j≤ t,(run Q ω c j).written⊆c.written∪scanCountCells := by
  let localInitial := {c with pc:=0}
  have lift : atBase entry localInitial=c := by simp [atBase,localInitial,←pc]
  let steps := 15+26*Nat.clog 2 (count+2)
  let result := run scanCountCode ω localInitial steps
  obtain ⟨halt,position,size,value,unit⟩ := scan_count_header ω localInitial base start count rfl
    ix width address hb big countFits offsetFit heapFit image
  have code' : AtBoundary Q scanCountCode entry scanCountCode.length := code
  have endPc : result.pc=scanCountCode.length := halt
  obtain ⟨t,bound,resultAt,trace⟩ := inline_to_end code' ω localInitial result steps rfl endPc
  rw [lift] at resultAt trace
  obtain ⟨input,output,coins,fixed,_⟩ := lemma92PackedRecordNavigation_scanCount_frame ω localInitial steps
  refine ⟨t,bound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [resultAt]; exact congrArg (entry+·) halt
  · rw [resultAt]; exact position
  · rw [resultAt]; exact size
  · rw [resultAt]; exact value
  · rw [resultAt]; exact unit
  · rw [resultAt]; exact input
  · rw [resultAt]; exact output
  · rw [resultAt]; exact coins
  · rw [resultAt]; exact fixed
  · intro j hj; rw [trace j hj]; exact scan_count_space ω localInitial j

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordScan -/
section
namespace ExactPatternStream.ImplementationProof

theorem record_heap_length (records : List (ℕ × List Bool)) :
    (recordHeap records).length=(records.map (fun r => (countHeader r.1).length+r.2.length)).sum := by
  induction records with
  | nil => rfl
  | cons hd records ih =>
    rcases hd with ⟨c,xs⟩
    simp [recordHeap,ih,Nat.add_assoc]

end ExactPatternStream.ImplementationProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reg_circuit {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (s : List Assignment) (c : Config w)
    (code : ∀ i< s.length,Q[c.pc+i]?=(s[i]?.map Assignment.instr)) :
    let d:=run Q ω c s.length
    d.pc=c.pc+s.length ∧ d.mem=regEval s c.mem ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written=c.written∪regCells s := by
  induction s generalizing c with
  | nil => simp [run,regEval,regCells]
  | cons a xs ih =>
    have inst : Q[c.pc]?=some a.instr := by simpa using code 0 (by simp)
    let d:=c.assign a.dst (a.op.eval (c.mem a.left) (c.mem a.right))
    have one : step Q ω c=d := by
      obtain ⟨op,k,u,v⟩:=a
      cases op <;> simp [step,inst,Assignment.instr,RegOp.eval,d] at *
    have tail : ∀ i< xs.length,Q[d.pc+i]?=(xs[i]?.map Assignment.instr) := by
      intro i hi
      simpa [d,Config.assign,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using code (i+1) (by simpa)
    have rest:=ih d tail
    dsimp only at rest ⊢
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,run_add]
    rw [show run Q ω c 1=d from one]
    obtain ⟨pc,mem,inp,out,cur,wr⟩:=rest
    refine ⟨by rw [pc]; dsimp [d,Config.assign]; omega,mem,inp,out,cur,?_⟩
    rw [wr]
    simp [d,Config.assign,regCells,Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.CountPayloadRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem packed_rate_word_fit (n bits E : ℕ) (hn : 3 ≤ n)
    (rate : (bits:ℝ) ≤ E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)) :
    bits < 2^((ell E+2)*ell n) := by
  let L := ell n
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have two : (1:ℝ) < 2 := by norm_num
  have large : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have nx : 0 < x := Real.logb_pos two large
  have powLog : Real.logb 2 ((2:ℝ)^L) = (L:ℝ) := by
    rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one]
  have nPow : (n:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (MainProof.lt_pow_ell n).le
  have lPow : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hx : x ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two (lt_trans (by norm_num) large) nPow).trans_eq powLog
  have hy : y ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two nx (hx.trans lPow)).trans_eq powLog
  have size : bits ≤ E*(L*L) := by
    have hp : x*y ≤ (L:ℝ)*L := (mul_le_mul_of_nonneg_left hy nx.le).trans
      (mul_le_mul_of_nonneg_right hx (by positivity))
    have bound : (bits:ℝ) ≤ (E:ℝ)*((L:ℝ)*L) :=
      rate.trans ((mul_assoc (E:ℝ) x y).le.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    exact_mod_cast bound
  have exp : ell E+L+L ≤ (ell E+2)*L := by
    have h := Nat.mul_le_mul_left (ell E) (MainProof.ell_pos n)
    change ell E*1 ≤ ell E*L at h
    rw [mul_one] at h
    rw [Nat.add_mul,two_mul]
    omega
  calc
    bits ≤ E*(L*L) := size
    _ ≤ E*(2^L*2^L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ < 2^(ell E)*(2^L*2^L) := Nat.mul_lt_mul_of_pos_right (MainProof.lt_pow_ell E) (by positivity)
    _ = 2^(ell E+L+L) := by rw [pow_add,pow_add,mul_assoc]
    _ ≤ 2^((ell E+2)*L) := Nat.pow_le_pow_right (by decide) exp

theorem count_records_offsets_fit (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length),
      3 ≤ n → 1 ≤ P.length → P.length ≤ n → σ ≤ n^k →
      ∀ j ≤ topIndex (seededBuild P T ω),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T ω) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) <
          2^(cw*ell n) := by
  obtain ⟨E,rate⟩ := count_records_rate k
  refine ⟨ell E+2,?_⟩
  intro σ n P T ω hn hm hmn alphabet j hj
  exact packed_rate_word_fit n _ E hn (rate P T ω hn hm hmn alphabet j hj)

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem startBit_succ (width : ℕ → ℕ) (i : ℕ) :
    startBit width (i+1)=startBit width i+width i := Finset.sum_range_succ ..

theorem startBit_mono (width : ℕ → ℕ) : Monotone (startBit width) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [startBit_succ]; omega

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordHeapSeek -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem record_heap_append (xs ys : List (ℕ×List Bool)) :
    recordHeap (xs++ys)=recordHeap xs++recordHeap ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,bits⟩ := x
    simp only [List.cons_append,recordHeap,ih,List.append_assoc]

private theorem lemma92PackedRecordHeapSeek_range_sum (f : ℕ→ℕ) (i : ℕ) :
    ((List.range i).map f).sum=startBit f i := by
  induction i with
  | zero => simp [startBit]
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,startBit_succ]
    simp

theorem count_record_heap_length (σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i)) :
    (countRecordHeap height counts payload).length=startBit (countRecordBits σ m n counts) height := by
  unfold countRecordHeap
  rw [record_heap_length,List.map_map]
  have widths : (List.range height).map
      ((fun row : ℕ×List Bool=>(countHeader row.1).length+row.2.length)
        ∘ (fun i=>(counts i,payload i))) =
      (List.range height).map (countRecordBits σ m n counts) := by
    apply List.map_congr_left
    intro i hi
    exact congrArg ((countHeader (counts i)).length+·) (sizes i (List.mem_range.mp hi))
  rw [widths,lemma92PackedRecordHeapSeek_range_sum]

theorem count_record_heap_decompose (σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (target : ℕ) (valid : target< height) :
    let rows := (List.range height).map (fun i => (counts i,payload i))
    let pre := recordHeap (rows.take target)
    let post := recordHeap (rows.drop (target+1))
    pre.length=startBit (countRecordBits σ m n counts) target ∧
      countRecordHeap height counts payload=pre++(countHeader (counts target)++(payload target++post)) := by
  let frame := fun i => (counts i,payload i)
  let rows := (List.range height).map frame
  have inside : target< rows.length := by simpa [rows] using valid
  let pre := recordHeap (rows.take target)
  let post := recordHeap (rows.drop (target+1))
  have atIdx : rows[target]=frame target := by simp [rows]
  have prefixRows : rows.take target=(List.range target).map frame := by
    simp [rows,← List.map_take,Nat.min_eq_left valid.le]
  refine ⟨?_,?_⟩
  · change (recordHeap (rows.take target)).length=_
    rw [prefixRows]
    exact count_record_heap_length σ m n target counts payload
      (fun i hi=> sizes i (hi.trans valid))
  · change countRecordHeap height counts payload=pre++(countHeader (counts target)++(payload target++post))
    calc
      countRecordHeap height counts payload=recordHeap (rows.take target++rows.drop target) :=
        congrArg recordHeap (List.take_append_drop target rows).symm
      _=_ := by
        rw [record_heap_append,List.drop_eq_getElem_cons inside,atIdx]
        rfl

theorem count_record_heap_slices {w : ℕ} (c : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage c base 0 (countRecordHeap height counts payload)) :
    ∀ j< height,
      HeaderImage c base (startBit (countRecordBits σ m n counts) j) (countHeader (counts j)) ∧
      HeaderImage c base (startBit (countRecordBits σ m n counts) j+(countHeader (counts j)).length)
        (payload j) := by
  intro j hj
  let rows := (List.range height).map (fun i => (counts i,payload i))
  let pre := recordHeap (rows.take j)
  let post := payload j ++ recordHeap (rows.drop (j+1))
  obtain ⟨length,split⟩ := count_record_heap_decompose σ m n height counts payload sizes j hj
  change pre.length=startBit (countRecordBits σ m n counts) j at length
  change countRecordHeap height counts payload=pre++(countHeader (counts j)++post) at split
  have packed := split ▸ image
  have decoded := header_image_of_append c base 0 pre post (counts j) packed
  refine ⟨by simpa only [length,Nat.zero_add] using decoded,?_⟩
  intro i hi
  have shift : pre.length+((countHeader (counts j)).length+i) <
      (pre++(countHeader (counts j)++post)).length := by
    simp only [List.length_append,post]
    omega
  have first : pre.length≤ pre.length+((countHeader (counts j)).length+i) :=
    Nat.le_add_right _ _
  have second : (countHeader (counts j)).length≤(countHeader (counts j)).length+i :=
    Nat.le_add_right _ _
  rw [←length,Nat.add_assoc,show pre.length+((countHeader (counts j)).length+i)=
    0+(pre.length+((countHeader (counts j)).length+i)) by rw [Nat.zero_add],
    packed _ shift,List.getElem?_append_right first,Nat.add_sub_cancel_left,
    List.getElem?_append_right second,Nat.add_sub_cancel_left,List.getElem?_append_left hi]

end ExactPatternStream.PackedRAM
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

theorem packed_area_interval {base bits w a : ℕ} :
    a∈packedArea base bits w ↔ base≤ a ∧ a< base+(bits+w-1)/w := by
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have pos := Finset.mem_range.mp hj
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a-base,Finset.mem_range.mpr (by omega),?_⟩
    omega

theorem record_guard_write {base bits w offset : ℕ} (pos : 0< w) (within : offset≤ bits) :
    base+offset/w ∈ guardedRecordArea base bits w ∧
    base+offset/w+1 ∈ guardedRecordArea base bits w := by
  have cmp : offset/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  have words : (bits+2*w+w-1)/w = (bits+w-1)/w+2 := by
    rw [show bits+2*w+w-1=(bits+w-1)+2*w by omega,Nat.add_mul_div_right _ _ pos]
  have first : base ≤ base+offset/w := Nat.le_add_right _ _
  constructor
  · exact packed_area_interval.mpr ⟨first,by rw [words]; omega⟩
  · exact packed_area_interval.mpr ⟨first.trans (Nat.le_succ _),by rw [words]; omega⟩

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

/- Stage.PackedRecordMutation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem count_record_heap_writeback {w : ℕ} (c d : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i))
    (old : HeaderImage c base 0 (countRecordHeap height counts payload))
    (target : ℕ) (valid : target< height) (replacement : List Bool)
    (fit : replacement.length=(payload target).length)
    (atTarget : HeaderImage d base
      (startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length) replacement)
    (unchanged : ∀ i : ℕ,
      let start := startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length
      i < start ∨ start+replacement.length ≤ i → readBit d.mem base i=readBit c.mem base i) :
    HeaderImage d base 0 (countRecordHeap height counts (Function.update payload target replacement)) := by
  let rows := (List.range height).map (fun i => (counts i,payload i))
  let pre := recordHeap (rows.take target)
  let post := recordHeap (rows.drop (target+1))
  let before := pre++countHeader (counts target)
  have lengthRows : rows.length=height := by simp [rows]
  obtain ⟨preLen,previous⟩ := count_record_heap_decompose σ m n height counts payload sizes target valid
  have first : before.length =
      startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length := by
    simp only [before,List.length_append]
    exact congrArg (·+(countHeader (counts target)).length) preLen
  have oldShape : countRecordHeap height counts payload=before++((payload target)++post) := by
    simpa only [before,List.append_assoc] using previous
  have nextRows : (List.range height).map (fun i => (counts i,Function.update payload target replacement i)) =
      rows.set target (counts target,replacement) := by
    apply List.ext_getElem
    · simp [lengthRows]
    · intro i h _
      by_cases same : i=target
      · subst i
        simp [Function.update,rows]
      · simp [Function.update_of_ne same,rows,List.getElem_set_ne (Ne.symm same)]
  have newShape : countRecordHeap height counts (Function.update payload target replacement)=
      before++(replacement++post) := by
    unfold countRecordHeap
    rw [nextRows,List.set_eq_take_append_cons_drop,if_pos (by rwa [lengthRows]),record_heap_append]
    change pre++(countHeader (counts target)++(replacement++post))=_
    simp only [before,List.append_assoc]
  rw [newShape]
  have old' : HeaderImage c base 0 (before++(payload target++post)) := oldShape ▸ old
  have new' : HeaderImage d base before.length replacement := by rw [first]; exact atTarget
  intro i hi
  have length : (before++(replacement++post)).length=(before++(payload target++post)).length := by
    simp only [List.length_append,fit]
  have reads (o : i< before.length ∨ before.length+replacement.length ≤ i) :
      readBit d.mem base (0+i)=(before++(payload target++post))[i]?.getD false := by
    rw [Nat.zero_add,unchanged i (by rwa [←first])]
    simpa only [Nat.zero_add] using old' i (length ▸ hi)
  by_cases prec : i< before.length
  · rw [reads (.inl prec),List.getElem?_append_left prec,List.getElem?_append_left prec]
  · have start : before.length ≤ i := by omega
    rw [List.getElem?_append_right start]
    by_cases inside : i< before.length+replacement.length
    · have hi' : i-before.length< replacement.length := by omega
      rw [List.getElem?_append_left hi']
      have atBit := new' (i-before.length) hi'
      simpa only [Nat.add_sub_of_le start,Nat.zero_add] using atBit
    · rw [reads (.inr (by omega)),List.getElem?_append_right start,
        List.getElem?_append_right (by omega : (payload target).length ≤ i-before.length),
        List.getElem?_append_right (by omega : replacement.length ≤ i-before.length),fit]

end ExactPatternStream.PackedRAM
end

/- Stage.LinearEvaluation -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92LinearEvaluation_step_local {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) {P : Program} {I : Instr}
    (lookup : P[c.pc]?=some I) (ok : isStraight I=true) :
    step P ω c=localInstruction ω c I ∧ (step P ω c).pc=c.pc+1 := by
  cases I <;> simp [isStraight] at ok <;> simp [localInstruction,atBase,step,lookup,Config.assign]

theorem run_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (P body : Program) (c : Config w)
    (lookup : ∀ i, i < body.length → P[c.pc+i]?=body[i]?)
    (straight : body.all isStraight=true) :
    run P ω c body.length=body.foldl (localInstruction ω) c := by
  induction body generalizing c with
  | nil => rfl
  | cons op ops ih =>
    have li : P[c.pc]?=some op := by simpa using lookup 0 (by simp)
    simp only [List.all_cons,Bool.and_eq_true] at straight
    obtain ⟨act,pc⟩:=lemma92LinearEvaluation_step_local ω c li straight.1
    rw [List.length_cons,run_succ_first,List.foldl_cons,←act]
    apply ih _ _ straight.2
    intro i hi
    have l:=lookup (i+1) (by simpa using hi)
    simpa [pc,Nat.add_assoc,Nat.add_comm 1 i] using l

theorem own_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (body : Program) (c : Config w)
    (pc : c.pc=0) (straight : body.all isStraight=true) :
    run body ω c body.length=body.foldl (localInstruction ω) c :=
  run_instruction_fold ω body body c (by simp [pc]) straight

end ExactPatternStream.MachineProof
end

/- Stage.HashReaderPacked -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

theorem lowBits_bit {w q : ℕ} (hq : q ≤ w) (j : ℕ) : (lowBits w q).getLsbD j=decide (j < q) := by
  rw [lowBits,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes]
  rw [decide_eq_decide]
  omega

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPackedWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92HashReaderPackedWrite_masked_bit {w : ℕ} (old mask src : BitVec w) (j : ℕ) :
    (maskedWord old mask src).getLsbD j=if mask.getLsbD j then src.getLsbD j else old.getLsbD j := by
  cases a : old.getLsbD j <;> cases b : mask.getLsbD j <;> cases d : src.getLsbD j <;>
    simp [maskedWord,a,b,d]

theorem write_window_lo {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) (hj : j < w) :
    ((writeWindow lo hi src o q).1).getLsbD j=
      if o ≤ j ∧ j < o+q then src.getLsbD (j-o) else lo.getLsbD j := by
  simp only [writeWindow,lemma92HashReaderPackedWrite_masked_bit,BitVec.getLsbD_shiftLeft,hj,decide_true,Bool.true_and,lowBits_bit hq]
  by_cases h : j < o
  · simp [h,(Nat.not_le.mpr h)]
  · by_cases hi : j < o+q
    · simp [h,hi,show o ≤ j by omega,show j-o < q by omega]
    · simp [h,hi,show ¬j-o < q by omega]

theorem write_window_hi {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) :
    ((writeWindow lo hi src o q).2).getLsbD j=
      if w-o+j < q then src.getLsbD (w-o+j) else hi.getLsbD j := by
  simp [writeWindow,lemma92HashReaderPackedWrite_masked_bit,lowBits_bit hq]

theorem write_field_bit {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ)
    (src : BitVec w) (hq : q ≤ w) (j : ℕ) :
    readBit (writeField mem base i q src) base j =
      if i ≤ j ∧ j < i+q then src.getLsbD (j-i) else readBit mem base j := by
  have hi:=Nat.mod_lt i hw
  have hj:=Nat.mod_lt j hw
  have di:=Nat.div_add_mod' i w
  have dj:=Nat.div_add_mod' j w
  by_cases same : j/w=i/w
  · have addr : base+j/w=base+i/w := by rw [same]
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).1 := by
      rw [addr]
      simp [writeField, Nat.ne_of_lt (Nat.lt_succ_self (base+i/w))]
    rw [same] at dj
    have eq : (i%w ≤ j%w ∧ j%w < i%w+q) ↔ (i ≤ j ∧ j < i+q) := by omega
    have diff : j%w-i%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_lo hq _ _ _ _ _ hj]
    simp only [eq]
    rw [diff,addr]
  by_cases next : j/w=i/w+1
  · have addr : base+j/w=base+i/w+1 := by omega
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).2 := by
      rw [addr]
      simp [writeField]
    rw [next,Nat.add_mul,one_mul] at dj
    have eq : w-i%w+j%w < q ↔ i ≤ j ∧ j < i+q := by omega
    have diff : w-i%w+j%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_hi hq]
    simp only [eq]
    rw [diff,addr]
  have ne0 : base+j/w≠base+i/w := by omega
  have ne1 : base+j/w≠base+i/w+1 := by omega
  have out : ¬(i ≤ j ∧ j < i+q) := by
    rintro ⟨hle,hrt⟩
    have jm : i/w ≤ j/w := Nat.div_le_div_right hle
    have upper : j/w ≤ i/w+1 := by
      have bound : j<(i/w+2)*w := by rw [Nat.add_mul]; omega
      have v: j/w < i/w+2 := (Nat.div_lt_iff_lt_mul hw).mpr bound
      omega
    omega
  simp [readBit,writeField,Function.update_of_ne ne1,Function.update_of_ne ne0,out]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem put_field_words {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (r : ℕ) (hr : 16 ≤ r) :
    (run putFieldCode ω c 26).mem r = writeField c.mem base i q (c.mem 15) r := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [fw,sw]; exact hq),sw,fw]
  have r0 (k : ℕ) (hk : k < 16) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 16) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 16) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 16) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  have reg (k : ℕ) (hk : k < 16) : r≠k := (hk.trans_le hr).ne.symm
  by_cases e : r=base+i/w <;> by_cases f : r=base+i/w+1
  · omega
  all_goals simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,writeField,
    writeWindow,maskedWord,lowBits,e,f,reg]

theorem packed_field_write {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    readBit (run putFieldCode ω c 26).mem base j =
      if i ≤ j ∧ j < i+q then (c.mem 15).getLsbD (j-i) else readBit c.mem base j := by
  rw [←write_field_bit hw c.mem base i q (c.mem 15) hq j]
  unfold readBit
  rw [put_field_words hw hq ω c pc ix sw bs fw safe cap _ (safe.trans (Nat.le_add_right _ _))]

end ExactPatternStream.HashProof
end

/- Stage.PackedFieldStoreFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldStoreFrame_put_field_straight (I : Instr) (h : I ∈ putFieldCode) :
    FallThrough I := by
  simp only [putFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem lemma92PackedFieldStoreFrame_put_field_local_frame {w base i : ℕ} (hw : 0< w)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (index : (c.mem 1).toNat=i)
    (width : (c.mem 2).toNat=w) (area : (c.mem 3).toNat=base) (safe : 16≤ base)
    (cap : base+i/w+1<2^w) :
    let d := run putFieldCode ω c 26
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.written ⊆ c.written∪putFieldCells base i w := by
  have address : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat)%2^w=base+i/w := by
    rw [index,width,area,Nat.mod_eq_of_lt (by omega)]
  have scratch (r : ℕ) (hr : r<16) : r≠base+i/w :=
    (hr.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have writer (r : ℕ) (hr : r<16) : r∈c.written∪putFieldCells base i w :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hr))
  have word0 : base+i/w ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  have word1 : base+i/w+1 ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,
    BitVec.udiv_eq,address,Nat.mod_eq_of_lt cap,BitVec.toNat_one hw,scratch,Finset.insert_subset_iff,word0,word1,writer,
    Finset.subset_union_left]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in

theorem inline_packed_field_store {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j<26,Q[entry+j]?=putFieldCode[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0< w) (hq : q≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 16≤ base) (cap : base+i/w+1<2^w) :
    let d := run Q ω c 26
    d.pc=entry+26 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,readBit d.mem base j =
      if i ≤ j ∧ j < (i + q) then (c.mem 15).getLsbD (j-i) else readBit c.mem base j) ∧
    (∀ a∉putFieldCells base i w,d.mem a=c.mem a) ∧
    ∀ t≤26,(run Q ω c t).written ⊆ c.written∪putFieldCells base i w := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=putFieldCode)
    code lemma92PackedFieldStoreFrame_put_field_straight z rfl 26 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,writes⟩ := lemma92PackedFieldStoreFrame_put_field_local_frame hw ω z rfl index width area safe cap
  have bits (j : ℕ) :=
    packed_field_write hw hq ω z rfl index width area field safe cap j
  have keeps (a : ℕ) (away : a∉putFieldCells base i w) :
      (run putFieldCode ω z 26).mem a=z.mem a := by
    have outside : 16≤ a ∧ a≠base+i/w ∧ a≠base+i/w+1 := by
      simpa [putFieldCells,not_lt,and_assoc,and_comm,and_left_comm] using away
    rw [put_field_words hw hq ω z rfl index width area field safe cap a outside.1]
    simp [writeField,Function.update_of_ne outside.2.1,Function.update_of_ne outside.2.2]
  generalize hResult : run putFieldCode ω z 26 = result at loc halt input output coin writes bits keeps
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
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

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem regEval_preserves {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops mem i = mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at outside
    rw [show regEval (a::ops) mem = regEval ops (a.apply mem) from rfl,
      ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem clear_projection_slot {P : Program} {w base off width entry : ℕ}
    (site : SeedClearAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (pos : (c.mem 20).toNat=off) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (stride : (c.mem 23).toNat=width) (hw : 0< w) (wide : width≤ w)
    (safe : 16≤ base) (cap : base+off/w+1<2^w) :
    let e:=run P ω c 31
    e.pc=entry+31 ∧ (∀ j,readBit e.mem base j=if off≤ j ∧ j< off+width then false else readBit c.mem base j) ∧
    e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
    (∀ j,16≤ j → j< base → e.mem j=c.mem j) ∧
    ∀ t≤31,(run P ω c t).written⊆c.written∪putFieldCells base off w := by
  let a:=run P ω c 5
  obtain ⟨atA,mem,ina,outa,coina,wra⟩:=reg_circuit P ω seedClearArgs c (by rw [pc]; exact site.args)
  have loc : a.pc=entry+5 := atA.trans (congrArg (·+5) pc)
  change a.mem=regEval seedClearArgs c.mem at mem
  have args : a.mem 15=0 ∧ (a.mem 1).toNat=off ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=width := by
    rw [mem]; simp [seedClearArgs,regEval,Assignment.apply,RegOp.eval,pos,word,area,stride]
  have save (j : ℕ) (hi : 16≤ j) : a.mem j=c.mem j := by
    rw [mem]; apply regEval_preserves
    change j∉({15,1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨done,ins,outs,coins,bits,keep,writes⟩:=inline_packed_field_store site.store ω a loc hw wide
    args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 safe cap
  have eqRun : run P ω c 31=run P ω a 26 := by change run P ω c (5+26)=_; rw [run_add]
  have earlier : a.written⊆c.written∪putFieldCells base off w := by
    change (run P ω c seedClearArgs.length).written⊆_; rw [wra]
    exact Finset.union_subset_union_right ((by decide : regCells seedClearArgs⊆Finset.range 16).trans Finset.subset_union_left)
  dsimp only
  rw [eqRun]
  refine ⟨done,?_,ins.trans ina,outs.trans outa,coins.trans coina,?_,?_⟩
  · intro j; rw [bits]; split
    · rw [args.1]; simp
    · unfold readBit; rw [save _ (safe.trans (Nat.le_add_right _ _))]
  · intro j lo hi
    apply (keep j ?_).trans (save j lo)
    have h:=hi.trans_le (Nat.le_add_right base (off/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  · intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [eqRun]; exact (writes 26 le_rfl).trans (Finset.union_subset earlier Finset.subset_union_right))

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

/- Stage.SeedFirstAddressBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem first_record_address_bounds {k n m σ j w : ℕ} (hm : 1≤ m) (mn : m≤ n) (npos : 3≤ n)
    (alph : 1≤ σ) (alphabet : σ≤ n^k) (trigger : j≤ m)
    (word : (2048*(k+1))*ell n≤ w) :
    0< w ∧ 544<2^w ∧ 2≤ m+σ ∧ 4*(m+σ)<2^w ∧ 4*(j+2)<2^w ∧
    512+68*(8*Nat.clog 2 (m+σ))+1<2^w ∧ 2*Nat.clog 2 (j+2)+1<2^w := by
  let e:=ell n
  let a:=(k+1)*e
  have ep : 1≤ e := le_max_left _ _
  have ea : e≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have spacious : 2048*a≤ w := by simpa only [a,e,Nat.mul_assoc] using word
  have nBound : n+1≤2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have mBound : m≤2^a := (mn.trans (by omega : n≤2^e)).trans (Nat.pow_le_pow_right (by decide) ea)
  have σBound : σ≤2^a := calc
    σ ≤ (2^e)^k := alphabet.trans (Nat.pow_le_pow_left (by omega : n≤2^e) _)
    _ = 2^(e*k) := by rw [pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a];rw [Nat.mul_comm e k,Nat.succ_mul];omega)
  have b4 : 16*(2^a)≤2^w := calc
    _ = 2^(a+4) := by rw [pow_add];omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have powPos : 0<2^a := Nat.two_pow_pos _
  have mlog : Nat.clog 2 (m+σ)≤ a+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have jlog : Nat.clog 2 (j+2)≤ a+2 := Nat.clog_le_of_le_pow (by rw [pow_add];omega)
  have wlt : w<2^w := Nat.lt_two_pow_self
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.TrainedNodeWidth -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof

theorem trained_width_product {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    let B := seededBuild P T ω
    (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g := by
  let B := seededBuild P T ω
  change i≤ topIndex B at hi
  change (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g
  induction i with
  | zero =>
    change (lvl (build (seededF ω) (rawStr P) (rawStr T)) 0).w=_
    unfold build; rw [buildFrom]; dsimp only
    split_ifs <;> simp [lvl,lastLevel]
  | succ i ih =>
    have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i (by omega : i< topIndex B)
    have next : (lvl B (i+1)).w=(lvl B i).w*(lvl B i).g := (parent_facts _ _ _ adj).width
    rw [Finset.prod_range_succ,next,ih (by omega)]

theorem trained_width_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) i).w<2^(4*ell T.length) := by
  let B := seededBuild P T ω
  let n := T.length
  change i≤ topIndex B at hi
  change (lvl B i).w<2^(4*ell n)
  have entire : (∏ j ∈ Finset.range (topIndex B),(lvl B j).g)≤(P.length+1)^3 := by
    simpa [B,seededBuild,rawStr,Level.g] using group_sizes_product (seededF ω) (rawStr P) (rawStr T)
  have prefix_bound : (Finset.range i).prod (fun j=>(lvl B j).g) ≤
      (Finset.range (topIndex B)).prod (fun j=>(lvl B j).g) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hi) (fun j _ _ => by simp [Level.g])
  have word : n+1 ≤ 2^ell n :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have high : ell n>0 := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  calc
    _ = ∏ j ∈ Finset.range i,(lvl B j).g := trained_width_product P T ω i hi
    _ ≤ (P.length+1)^3 := prefix_bound.trans entire
    _ ≤ (2^ell n)^3 := Nat.pow_le_pow_left ((Nat.add_le_add_right hmn 1).trans word) _
    _ < 2^(4*ell n) := by
      rw [←pow_mul]; apply Nat.pow_lt_pow_right (by decide : 1<2); omega

theorem trained_count_field_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i< topIndex (seededBuild P T ω)) :
    Nat.clog 2 ((lvl (seededBuild P T ω) i).c+2)≤4*ell T.length := by
  let B := seededBuild P T ω
  have pos : 0<(∏ j ∈ Finset.range i,(lvl B j).g) :=
    Finset.prod_pos fun j _ => by simp [Level.g]
  have small := trained_width_fits P T ω hmn (i+1) hi
  rw [trained_width_product P T ω (i+1) hi,Finset.prod_range_succ] at small
  have cg : (lvl B i).g ≤ (∏ j ∈ Finset.range i,(lvl B j).g)*(lvl B i).g :=
    Nat.le_mul_of_pos_left _ pos
  exact Nat.clog_le_of_le_pow ((cg.trans_lt small).le)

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

/- Stage.TextLaneClear -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof

private theorem lemma92TextLaneClear_clearSite {Q : Program} {e : ℕ}
    (placed : ∀ k<35, Q[e+k]?=(textClearCode e)[k]?) :
    Q[e]?=some (.sub 24 24 23) ∧ Q[e+1]?=some (.bltz 24 (e+35)) ∧
    SeedClearAt Q (e+2) ∧ Q[e+33]?=some (.add 20 20 23) ∧ Q[e+34]?=some (.jmp e) := by
  refine ⟨?_,placed 1 (by decide),?_,placed 33 (by decide),placed 34 (by decide)⟩
  · have atZero:=placed 0 (by decide)
    rw [Nat.add_zero] at atZero;exact atZero
  constructor
  · intro k hk;rw [Nat.add_assoc,placed (2+k) (by omega)];interval_cases k <;> rfl
  · intro k hk;rw [Nat.add_assoc, Nat.add_assoc,placed (2+(5+k)) (by omega)]; interval_cases k <;> rfl

private theorem lemma92TextLaneClear_clearBranch {Q : Program} {w e stop k : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=e) (sub : Q[e]?=some (.sub 24 24 23))
    (branch : Q[e+1]?=some (.bltz 24 stop)) (one : c.mem 23=1)
    (count : (c.mem 24).toNat=k) (hw : 0< w) (small : 2*k<2^w) :
    let d:=run Q ω c 2
    d.pc=(if k=0 then stop else e+2) ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 24=c.mem 24-1 ∧ (∀ r,r≠24 → d.mem r=c.mem r) ∧ d.written=insert 24 c.written := by
  let b:=c.assign 24 (c.mem 24-1)
  have fst : step Q ω c=b := by simp [step,pc,sub,one,b]
  have p : b.pc=e+1 := by simp [b,Config.assign,pc]
  have bit : (b.mem 24).msb=decide (k=0) := by
    simp only [b,Config.assign,Function.update_self]
    rw [header_zero_test hw _ (by rwa [count]),count]
  have endStep : step Q ω b={b with pc:=if k=0 then stop else e+2} := by
    by_cases z : k=0 <;> simp [step,p,branch,bit,z]
  have done : run Q ω c 2={b with pc:=if k=0 then stop else e+2} := by
    change step Q ω (step Q ω c)=_;rw [fst,endStep]
  dsimp only
  rw [done]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · simp [b,Config.assign]
  · intro r hr;exact Function.update_of_ne hr _ _

private theorem lemma92TextLaneClear_clearNext {Q : Program} {w e off : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=e+33) (inc : Q[e+33]?=some (.add 20 20 23))
    (jump : Q[e+34]?=some (.jmp e)) (one : c.mem 23=1)
    (pos : (c.mem 20).toNat=off) (small : off+1<2^w) :
    let d:=run Q ω c 2
    d.pc=e ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 20).toNat=off+1 ∧ (∀ r,r≠20 → d.mem r=c.mem r) ∧ d.written=insert 20 c.written := by
  let b:=c.assign 20 (c.mem 20+1)
  have fst : step Q ω c=b := by simp [step,pc,inc,one,b]
  have p : b.pc=e+34 := by simp [b,Config.assign,pc]
  have done : run Q ω c 2={b with pc:=e} := by
    change step Q ω (step Q ω c)=_;rw [fst];simp [step,p,jump]
  dsimp only
  rw [done]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · have hw : 0< w := by cases w with
                        | zero => simp at small
                        | succ n => omega
    have u : (1:BitVec w).toNat=1:=BitVec.toNat_one hw
    simp only [b,Config.assign,Function.update_self,BitVec.toNat_add,pos,u,
      Nat.mod_eq_of_lt small]
  · intro r hr;exact Function.update_of_ne hr _ _

private theorem lemma92TextLaneClear_clearCells {w base limit off : ℕ} (hw : 0< w) (h : off≤ limit) :
    putFieldCells base off w ⊆ Finset.range 25 ∪ guardedRecordArea base limit w := by
  obtain ⟨x,y⟩ := record_guard_write (base:=base) hw h
  apply Finset.union_subset
  · exact (Finset.range_mono (by decide : 16≤25)).trans Finset.subset_union_left
  · exact (Finset.insert_subset x (Finset.singleton_subset_iff.mpr y)).trans Finset.subset_union_right

theorem clear_text_range {Q : Program} {w e base limit : ℕ}
    (placed : ∀ k<35,Q[e+k]?=(textClearCode e)[k]?) (ω : ℕ→BitVec w)
    (hw : 0< w) (safe : 25≤ base) (wordEnd : limit<2^w) (address : base+limit/w+1<2^w)
    (length off : ℕ) (c : Config w) (pc : c.pc=e) (pos : (c.mem 20).toNat=off)
    (word : (c.mem 21).toNat=w) (heap : (c.mem 22).toNat=base) (one : c.mem 23=1)
    (count : (c.mem 24).toNat=length) (small : 2*length<2^w) (inside : off+length≤ limit) :
    ∃ t,let z:=run Q ω c t
      z.pc=e+35 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j, readBit z.mem base j=if off≤ j ∧ j< off+length then false else readBit c.mem base j) ∧
      (∀ r, 21≤ r → r≠24 → r< base → z.mem r=c.mem r) ∧
      ∀ s≤ t,(run Q ω c s).written ⊆ c.written ∪ (Finset.range 25 ∪ guardedRecordArea base limit w) := by
  obtain ⟨sub,br,site,inc,jump⟩:=lemma92TextLaneClear_clearSite placed
  let arena:=Finset.range 25 ∪ guardedRecordArea base limit w
  have in20 : 20∈arena:=Finset.mem_union_left _ (by decide : 20∈Finset.range 25)
  have in24 : 24∈arena:=Finset.mem_union_left _ (by decide : 24∈Finset.range 25)
  induction length generalizing off c with
  | zero =>
    obtain ⟨loc,ii,oo,cc,_,same,used⟩:=lemma92TextLaneClear_clearBranch ω c pc sub br one count hw small
    refine ⟨2,by simpa using loc,ii,oo,cc,?_,?_,?_⟩
    · intro j
      rw [if_neg (by omega)]
      unfold readBit
      rw [same _ (by have h:=Nat.le_add_right base (j/w);omega)]
    · exact fun r _ h _=> same r h
    · intro s hs
      apply (run_written_mono Q ω c hs).trans
      rw [used];exact Finset.insert_subset (Finset.mem_union_right _ in24) Finset.subset_union_left
  | succ k ih =>
    let b:=run Q ω c 2
    let f:=run Q ω b 31
    let a:=run Q ω f 2
    obtain ⟨pB,bi,bo,bc,subWord,keepB,useB⟩:=lemma92TextLaneClear_clearBranch ω c pc sub br one count hw small
    have locB : b.pc=e+2:=by simpa using pB
    have mask : base+off/w+1<2^w := (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.div_le_div_right (by omega : off≤ limit)) base) 1).trans_lt address
    obtain ⟨pf,bits,fi,fo,fc,keepF,useF⟩:=clear_projection_slot (width:=1) site ω b locB
      ((congrArg BitVec.toNat (keepB 20 (by decide))).trans pos)
      ((congrArg BitVec.toNat (keepB 21 (by decide))).trans word)
      ((congrArg BitVec.toNat (keepB 22 (by decide))).trans heap)
      (by rw [keepB 23 (by decide),one];exact BitVec.toNat_one hw) hw (by omega) (by omega) mask
    have kf (r : ℕ) (lo : 16≤ r) (hi : r< base) : f.mem r=b.mem r := keepF r lo hi
    obtain ⟨pa,ai,ao,ac,newPos,keepA,useA⟩:=lemma92TextLaneClear_clearNext ω f pf inc jump
      ((kf 23 (by decide) (by omega)).trans ((keepB 23 (by decide)).trans one))
      ((congrArg BitVec.toNat ((kf 20 (by decide) (by omega)).trans (keepB 20 (by decide)))).trans pos)
      (by omega)
    have same (r : ℕ) (lo : 21≤ r) (ne : r≠24) (hi : r< base) : a.mem r=c.mem r :=
      (keepA r (by omega)).trans ((kf r (by omega) hi).trans (keepB r ne))
    have rem : (a.mem 24).toNat=k := by
      rw [keepA 24 (by decide),kf 24 (by decide) (by omega),subWord]
      have v : c.mem 24=BitVec.ofNat w (k+1) := by rw [←count]; simp
      rw [v,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,
        BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : k<2^w)]
    obtain ⟨u,pz,zi,zo,zc,last,keepZ,wZ⟩ := ih (off+1) a pa newPos
      ((congrArg BitVec.toNat (same 21 (by decide) (by decide) (by omega))).trans word)
      ((congrArg BitVec.toNat (same 22 (by decide) (by decide) (by omega))).trans heap)
      ((same 23 (by decide) (by decide) (by omega)).trans one) rem (by omega) (by omega)
    have chain : run Q ω c ((2+31+2)+u)=run Q ω a u:=by
      rw [run_add,run_add,run_add]
    refine ⟨(2+31+2)+u,?_⟩
    dsimp only
    rw [chain]
    refine ⟨pz,zi.trans (ai.trans (fi.trans bi)),zo.trans (ao.trans (fo.trans bo)),
      zc.trans (ac.trans (fc.trans bc)),?_,fun r lo ne hi=>(keepZ r lo ne hi).trans (same r lo ne hi),?_⟩
    · intro j
      have h : base≤ base+j/w:=Nat.le_add_right .. 
      have eA : readBit a.mem base j=readBit f.mem base j := by unfold readBit;rw [keepA _ (by omega)]
      have eB : readBit b.mem base j=readBit c.mem base j := by unfold readBit;rw [keepB _ (by omega)]
      rw [last j,eA,bits j,eB]
      split_ifs <;> (first | rfl | omega)
    · intro s hs
      apply (run_written_mono Q ω c hs).trans
      rw [chain]
      have ub : b.written⊆c.written∪arena := by rw [useB]; exact Finset.insert_subset (Finset.mem_union_right _ in24) Finset.subset_union_left
      have uf : f.written⊆c.written∪arena := (useF 31 le_rfl).trans
        (Finset.union_subset ub ((lemma92TextLaneClear_clearCells hw (by omega : off≤ limit)).trans Finset.subset_union_right))
      have ua : a.written⊆c.written∪arena := by rw [useA];exact Finset.insert_subset (Finset.mem_union_right _ in20) uf
      exact (wZ u le_rfl).trans (Finset.union_subset ua Finset.subset_union_right)

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassStore -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

theorem sweep_pass_store {Q : Program} {w g c base pos : ℕ} (ω : ℕ→BitVec w)
    (cfg : Config w) (q : TriggerState c) (r : ℕ)
    (site : ∀ j< sweepStoreCode.length,Q[cfg.pc+j]?=sweepStoreCode[j]?)
    (len : cfg.mem 4=BitVec.ofNat w q.1.val) (active : cfg.mem 5=bitWord w q.2)
    (remaining : cfg.mem 23=BitVec.ofNat w r)
    (depth : (cfg.mem 24).toNat=g) (ww : (cfg.mem 25).toNat=w)
    (heap : (cfg.mem 26).toNat=base) (offset : (cfg.mem 27).toNat=pos)
    (fit : 3*g+1≤ w) (safe : 28≤ base) (cap : base+pos/w+1<2^w) :
    let z:=run Q ω cfg sweepStoreCode.length
    let val:=sweepControlWord w g q.1.val q.2 r
    z.pc=cfg.pc+sweepStoreCode.length ∧ z.input=cfg.input ∧ z.output=cfg.output ∧
    z.coinPos=cfg.coinPos ∧ z.mem 21=cfg.mem 21 ∧ z.mem 22=cfg.mem 22 ∧
    (∀ j,16≤ j → j< base → z.mem j=cfg.mem j) ∧
    (∀ j,readBit z.mem base j=if pos≤ j ∧ j< pos+(3*g+1) then val.getLsbD (j-pos) else readBit cfg.mem base j) ∧
    ∀ t≤ sweepStoreCode.length,(run Q ω cfg t).written⊆cfg.written∪putFieldCells base pos w := by
  have code (j : ℕ) (hj : j< sweepStoreArgs.length) :
      Q[cfg.pc+j]?=sweepStoreArgs[j]?.map Assignment.instr := by
    rw [site j (by change j<37;change j<11 at hj;omega),sweepStoreCode,
      List.getElem?_append_left (by simpa using hj : j<(sweepStoreArgs.map Assignment.instr).length),
      List.getElem?_map]
  let a:=run Q ω cfg 11
  obtain ⟨pcA,memA,inA,outA,coA,wA⟩:=reg_circuit Q ω sweepStoreArgs cfg code
  change a.mem=regEval sweepStoreArgs cfg.mem at memA
  have pcA' : a.pc=cfg.pc+11:=pcA
  have next (j : ℕ) (hj : j<26) : Q[a.pc+j]?=putFieldCode[j]? := by
    rw [pcA',Nat.add_assoc,site (11+j) (by change 11+j<37;omega),sweepStoreCode,
      List.getElem?_append_right (show (sweepStoreArgs.map Assignment.instr).length≤11+j from Nat.le_add_right 11 j)]
    simp only [show (sweepStoreArgs.map Assignment.instr).length=11 from rfl,Nat.add_sub_cancel_left]
  have hw : 0< w:=by omega
  have unit : (1:BitVec w).toNat=1:=BitVec.toNat_one hw
  have digits : g+g+1<2^w:=(by omega : g+g+1≤ w).trans_lt Nat.lt_two_pow_self
  have shift : (cfg.mem 24+cfg.mem 24+1).toNat=g+g+1:=by
    simp only [BitVec.toNat_add,depth,unit,Nat.mod_add_mod,Nat.mod_eq_of_lt digits]
  have args : (a.mem 1).toNat=pos ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧
      (a.mem 4).toNat=3*g+1 ∧ a.mem 15=sweepControlWord w g q.1.val q.2 r := by
    rw [memA]
    change (cfg.mem 27 ||| cfg.mem 27).toNat=pos ∧ (cfg.mem 25 ||| cfg.mem 25).toNat=w ∧
      (cfg.mem 26 ||| cfg.mem 26).toNat=base ∧ (cfg.mem 24+cfg.mem 24+1+cfg.mem 24).toNat=3*g+1 ∧
      ((cfg.mem 23 <<< (cfg.mem 24+cfg.mem 24+1).toNat) ||| (cfg.mem 4+cfg.mem 4+cfg.mem 5))=_
    simp only [BitVec.or_self,offset,ww,heap,BitVec.toNat_add,depth,unit,Nat.mod_add_mod,
      show g+g+1+g=3*g+1 by omega,Nat.mod_eq_of_lt (fit.trans_lt Nat.lt_two_pow_self),true_and]
    rw [Nat.mod_eq_of_lt digits,remaining,len,active,←BitVec.ofNat_add]
    rfl
  have small : regCells sweepStoreArgs⊆Finset.range 16:=by decide
  have keepA (j : ℕ) (hi : 16≤ j) : a.mem j=cfg.mem j:=by
    rw [memA];exact regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (small h)).not_ge hi)
  have stable (j : ℕ) : readBit a.mem base j=readBit cfg.mem base j:=by
    unfold readBit;rw [keepA _ ((by omega : 16≤ base).trans (Nat.le_add_right ..))]
  obtain ⟨pcZ,inZ,outZ,coZ,bits,frame,foot⟩:=inline_packed_field_store next ω a rfl hw fit
    args.1 args.2.1 args.2.2.1 args.2.2.2.1 (by omega) cap
  have outside (j : ℕ) (low : 16≤ j) (hi : j< base) : j∉putFieldCells base pos w := by
    have h : j< base+pos/w:=hi.trans_le (Nat.le_add_right ..)
    simp [putFieldCells,Nat.not_lt.mpr low,h.ne,(h.trans (Nat.lt_succ_self _)).ne]
  have all : run Q ω cfg sweepStoreCode.length=run Q ω a 26:=run_add Q ω cfg 11 26
  dsimp only
  rw [all]
  refine ⟨pcZ.trans (by rw [pcA'];rfl),inZ.trans inA,outZ.trans outA,coZ.trans coA,
    (frame 21 (outside 21 (by decide) (by omega))).trans (keepA 21 (by decide)),
    (frame 22 (outside 22 (by decide) (by omega))).trans (keepA 22 (by decide)),
    fun j lo hi=>(frame j (outside j lo hi)).trans (keepA j lo),?_,?_⟩
  · intro j;rw [bits,args.2.2.2.2,stable]
  · intro t ht
    apply (run_written_mono Q ω cfg ht).trans
    rw [all]
    apply (foot 26 le_rfl).trans
    rw [show a.written=cfg.written∪regCells sweepStoreArgs from wA]
    exact Finset.union_subset (Finset.union_subset_union_right (small.trans Finset.subset_union_left)) Finset.subset_union_right

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassImage -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

theorem sweep_control_reinstalled {w c base pos g : ℕ} {a b : ℕ→BitVec w}
    (q : TriggerState c) (r : ℕ) (room : 3*g+1≤ w)
    (fits : q.1.val<2^g)
    (set : ∀ j,readBit b base j=if pos≤ j ∧ j< pos+(3*g+1)
      then (sweepControlWord w g q.1.val q.2 r).getLsbD (j-pos) else readBit a base j) :
    SweepControlAt b base pos g q r := by
  have cap : 2*q.1.val+q.2.toNat<2^(g+1):=by
    rw [Nat.pow_succ];have hi : q.2.toNat≤1:=by cases q.2 <;> decide
    omega
  have add : BitVec.ofNat w (q.1.val+q.1.val)+MachineProof.bitWord w q.2 =
      BitVec.ofNat w (2*q.1.val+q.2.toNat):=by
    cases q.2 <;> simp [Nat.two_mul,BitVec.ofNat_add,MachineProof.bitWord]
  constructor
  · intro j hj
    rw [set,if_pos (by omega),Nat.add_sub_cancel_left,sweepControlWord,add,BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
    simp only [BitVec.getLsbD_ofNat,show j< w by omega,show j< g+g+1 by omega,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.true_and,Bool.false_or]
  · intro j hj
    let k:=g+g+1+j
    have kw : k< w:=by dsimp [k];omega
    have top : g+1≤ k:=by dsimp [k];omega
    have low : (2*q.1.val+q.2.toNat).testBit k=false:=
      Nat.testBit_lt_two_pow (cap.trans_le (Nat.pow_le_pow_right (by decide) top))
    rw [set,if_pos (by dsimp [k] at *;omega),show pos+(g+g+1)+j-pos=k by dsimp [k];omega,
      sweepControlWord,add,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
    simp only [kw,show ¬k< g+g+1 by dsimp [k];omega,show k-(g+g+1)=j by dsimp [k];omega,
      BitVec.getLsbD_ofNat,show j< w by omega,low,decide_true,decide_false,Bool.not_false,
      Bool.true_and,Bool.and_self,Bool.or_false]

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

theorem reset_text_lane_control {Q : Program} {w i c g base pos : ℕ}
    (ω : ℕ → BitVec w) (a : Config w)
    (site : ∀ k< textLaneResetCode.length, Q[a.pc+k]? = textLaneResetCode[k]?)
    (level : (a.mem 28).toNat = i) (count : a.mem 32 = BitVec.ofNat w c)
    (depth : (a.mem 24).toNat = g) (ww : (a.mem 25).toNat = w)
    (heap : (a.mem 26).toNat = base) (offset : (a.mem 27).toNat = pos)
    (room : 3*g+1 ≤ w) (safe : 33 ≤ base) (address : base+pos/w+1 < 2^w) :
    let z := run Q ω a textLaneResetCode.length
    let q := triggerStart c (decide (i=0))
    z.pc = a.pc+textLaneResetCode.length ∧ z.input = a.input ∧ z.output = a.output ∧
    z.coinPos = a.coinPos ∧ SweepControlAt z.mem base pos g q (c+1) ∧
    (∀ j, readBit z.mem base j = if pos≤ j ∧ j< pos+(3*g+1)
       then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos) else readBit a.mem base j) ∧
    (∀ r, 24≤ r → r< base → z.mem r = a.mem r) ∧
    ∀ t≤ textLaneResetCode.length, (run Q ω a t).written ⊆ a.written ∪
      (Finset.range 24 ∪ putFieldCells base pos w) := by
  let e := run Q ω a 5
  have first (k : ℕ) (hk : k< textLaneResetOps.length) :
      Q[a.pc+k]? = textLaneResetOps[k]?.map Assignment.instr := by
    rw [site k (hk.trans_le (by decide : textLaneResetOps.length ≤ textLaneResetCode.length)),
      textLaneResetCode,List.getElem?_append_left (by simpa using hk : k<(textLaneResetOps.map _).length),
      List.getElem?_map]
  obtain ⟨loc,memory,ie,oe,ce,we⟩ := reg_circuit Q ω textLaneResetOps a first
  change e.mem = regEval textLaneResetOps a.mem at memory
  change e.pc = a.pc+5 at loc
  have store (k : ℕ) (hk : k< sweepStoreCode.length) : Q[e.pc+k]? = sweepStoreCode[k]? := by
    rw [loc,Nat.add_assoc,site (5+k) (by change 5+k<42; change k<37 at hk; omega),
      textLaneResetCode,List.getElem?_append_right (show (textLaneResetOps.map _).length≤5+k from Nat.le_add_right 5 k)]
    simp only [show (textLaneResetOps.map Assignment.instr).length=5 from rfl,Nat.add_sub_cancel_left]
  let q := triggerStart c (decide (i=0))
  have isZero : a.mem 28=0 ↔ i=0 := by
    rw [←level]
    constructor
    · intro h;rw [h];rfl
    · intro h;exact BitVec.eq_of_toNat_eq h
  have flag : e.mem 5=MachineProof.bitWord w (decide (i=0)) := by
    rw [memory]; change 1-a.mem 28/a.mem 28=_
    by_cases h : a.mem 28 = 0#w
    · have hi : i=0:=isZero.mp h
      simp [h,hi,MachineProof.bitWord]
    · have hi : i≠0:=fun x=> h (isZero.mpr x)
      simp [BitVec.udiv_self,h,hi,MachineProof.bitWord]
  have runZero : e.mem 4=BitVec.ofNat w q.1.val := by rw [memory];change (1:BitVec w)-1=0;simp
  have rem : e.mem 23=BitVec.ofNat w (c+1) := by
    rw [memory];change a.mem 32+1=_;rw [count,BitVec.ofNat_add];rfl
  have used : regCells textLaneResetOps ⊆ Finset.range 24 := by decide
  have keep (r : ℕ) (hr : 24≤ r) : e.mem r=a.mem r := by
    rw [memory];exact regEval_preserves _ _ _ (fun h => (Finset.mem_range.mp (used h)).not_ge hr)
  obtain ⟨pz,iz,oz,cz,_,_,kz,bits,foot⟩ := sweep_pass_store ω e q (c+1) store runZero flag rem
    ((congrArg BitVec.toNat (keep 24 (by decide))).trans depth)
    ((congrArg BitVec.toNat (keep 25 (by decide))).trans ww)
    ((congrArg BitVec.toNat (keep 26 (by decide))).trans heap)
    ((congrArg BitVec.toNat (keep 27 (by decide))).trans offset) room (by omega) address
  have eqRun : run Q ω a textLaneResetCode.length = run Q ω e sweepStoreCode.length := run_add .. 
  have installed := sweep_control_reinstalled q (c+1) room (by change 0<2^g; positivity) bits
  have old (j : ℕ) : readBit e.mem base j=readBit a.mem base j := by
    unfold readBit;rw [keep _ ((by omega : 24≤ base).trans (Nat.le_add_right ..))]
  dsimp only
  rw [eqRun]
  refine ⟨pz.trans (by rw [loc];change a.pc+5+37=a.pc+42;omega),iz.trans ie,oz.trans oe,cz.trans ce,installed,?_,?_,?_⟩
  · intro j; rw [bits,old];rfl
  · intro r lo hi;exact (kz r (by omega) hi).trans (keep r lo)
  · intro t ht
    apply (run_written_mono Q ω a ht).trans
    rw [eqRun]
    have eWrites : e.written ⊆ a.written ∪ Finset.range 24 := by
      rw [show e.written=a.written∪regCells textLaneResetOps from we]
      exact Finset.union_subset_union_right used
    exact (foot _ le_rfl).trans (Finset.union_subset (eWrites.trans (Finset.union_subset_union_right
      Finset.subset_union_left)) (Finset.subset_union_right.trans Finset.subset_union_right))

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetPhase -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof ImplementationProof

theorem ResetLaneRun.trans {w base limit : ℕ} {Q : Program} {ω : ℕ→BitVec w} {c d z : Config w}
    (h : ResetLaneRun Q ω base limit c d) (h' : ResetLaneRun Q ω base limit d z) :
    ResetLaneRun Q ω base limit c z :=
  ⟨h.reach.trans h'.reach,h'.input.trans h.input,h'.output.trans h.output,h'.coin.trans h.coin,
    fun r lo hi=>(h'.keep r lo hi).trans (h.keep r lo hi),
    h'.writes.trans (Finset.union_subset h.writes Finset.subset_union_right)⟩

theorem clear_saved_range {Q : Program} {w e base limit : ℕ}
    (start size : ℕ) (hstart : 33≤ start) (hsize : 33≤ size) (ω : ℕ→BitVec w)
    (placed : ∀ j<40,Q[e+j]?=(resetSliceCode e start size)[j]?)
    (hw : 0< w) (safe : 50≤ base) (wordEnd : limit<2^w) (address : base+limit/w+1<2^w)
    (off span : ℕ) (c : Config w) (pc : c.pc=e) (regs : ResetRangeOperands c base)
    (first : (c.mem start).toNat=off) (len : (c.mem size).toNat=span)
    (small : 2*span<2^w) (inside : off+span≤ limit) :
    ∃ z, ResetLaneRun Q ω base limit c z ∧ z.pc=e+40 ∧
      ∀ j, readBit z.mem base j=if off≤ j ∧ j< off+span then false else readBit c.mem base j := by
  let ops:=lemma92TextLaneResetPhase_resetArgs start size
  let b:=run Q ω c 5
  have site (k : ℕ) (hk : k< ops.length) : Q[c.pc+k]?=ops[k]?.map Assignment.instr := by
    change k<5 at hk
    rw [pc,placed k (by omega),resetSliceCode,List.getElem?_append_left (show k<((lemma92TextLaneResetPhase_resetArgs start size).map Assignment.instr).length from hk),List.getElem?_map]
  obtain ⟨pB,mem,bi,bo,bc,useB⟩:=reg_circuit Q ω ops c site
  change b.mem=regEval ops c.mem at mem
  have code (i : ℕ) (hi : i<35) : Q[(e+5)+i]?=(textClearCode (e+5))[i]? := by
    rw [Nat.add_assoc,placed (5+i) (by omega),resetSliceCode,
      List.getElem?_append_right (show ((lemma92TextLaneResetPhase_resetArgs start size).map _).length≤5+i from Nat.le_add_right 5 i)]
    simp only [show ((lemma92TextLaneResetPhase_resetArgs start size).map Assignment.instr).length=5 from rfl,Nat.add_sub_cancel_left]
  have args : (b.mem 20).toNat=off ∧ (b.mem 21).toNat=w ∧ (b.mem 22).toNat=base ∧
      b.mem 23=1 ∧ (b.mem 24).toNat=span := by
    rw [mem]
    have ne20:size≠20:=by omega
    have ne21:size≠21:=by omega
    have ne22:size≠22:=by omega
    have ne23:size≠23:=by omega
    simp [ops,lemma92TextLaneResetPhase_resetArgs,regEval,Assignment.apply,RegOp.eval,ne20,ne21,ne22,ne23,first,len,regs.word,regs.heap]
  have low : regCells ops ⊆ Finset.range 25 := by
    change ({20,21,22,23,24} : Finset ℕ) ⊆ Finset.range 25
    decide
  have frame (r : ℕ) (hr : 25≤ r) : b.mem r=c.mem r := by
    rw [mem];exact regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (low h)).not_ge hr)
  obtain ⟨t,pz,zi,zo,zc,bits,kept,used⟩:=clear_text_range code ω hw (by omega) wordEnd address span off
    b (pB.trans (by rw [pc];rfl)) args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 small inside
  let z:=run Q ω b t
  refine ⟨z,⟨⟨5+t,run_add ..⟩,zi.trans bi,zo.trans bo,zc.trans bc,?_,?_⟩,pz,?_⟩
  · intro r lo hi;exact (kept r (by omega) (by omega) hi).trans (frame r (by omega))
  · have le : Finset.range 25 ⊆ resetLaneArea base limit w :=
      (Finset.range_mono (by decide : 25≤33)).trans Finset.subset_union_left
    have ub : b.written⊆c.written∪resetLaneArea base limit w := by
      rw [show b.written=c.written∪regCells ops from useB]
      exact Finset.union_subset_union_right (low.trans le)
    exact (used t le_rfl).trans (Finset.union_subset ub ((Finset.union_subset le Finset.subset_union_right).trans Finset.subset_union_right))
  · intro k
    have read : readBit b.mem base k=readBit c.mem base k := by
      unfold readBit;rw [frame _ ((by omega : 25≤ base).trans (Nat.le_add_right ..))]
    rw [bits k,read]

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneReset -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof ImplementationProof

private theorem ResetRecordOperands.frame {w base start h u g tail i c : ℕ} {a b : Config w}
    (r : ResetRecordOperands a base start h u g tail i c) (safe : 50≤ base)
    (same : ∀ j,33≤ j → j< base → b.mem j=a.mem j) :
    ResetRecordOperands b base start h u g tail i c := by
  constructor
  all_goals first
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.hashStart
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.hashSize
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.tailStart
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.tailSize
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.word
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.heap
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.controlStart
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.depth
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.level
    | exact (same _ (by decide) (by omega)).trans r.count

private theorem lemma92TextLaneReset_resetTextRecord_tail {w e base limit start h u g tail i c : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (args : ∀ k<6,Q[e+k]?=lemma92TextLaneReset_textControlArgs[k]?.map Assignment.instr)
    (store : ∀ k<42,Q[e+6+k]?=textLaneResetCode[k]?)
    (op : ResetRecordOperands a base start h u g tail i c)
    (room : 3*g+1≤ w) (safe : 50≤ base) (inside : start+2*h+2*u≤ limit)
    (address : base+limit/w+1<2^w) :
    ∃ z, ResetLaneRun Q ω base limit a z ∧ z.pc=e+48 ∧
      let pos:=start+2*h+2*u
      SweepControlAt z.mem base pos g (triggerStart c (decide (i=0))) (c+1) ∧
      ∀ j, readBit z.mem base j=if pos≤ j ∧ j< pos+(3*g+1)
        then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos) else readBit a.mem base j := by
  let b:=run Q ω a 6
  let pos:=start+2*h+2*u
  have site (k : ℕ) (hk : k< lemma92TextLaneReset_textControlArgs.length) : Q[a.pc+k]?=lemma92TextLaneReset_textControlArgs[k]?.map Assignment.instr := by
    rw [pc];exact args k hk
  obtain ⟨pb,mem,bi,bo,bc,used⟩:=reg_circuit Q ω lemma92TextLaneReset_textControlArgs a site
  change b.mem=regEval lemma92TextLaneReset_textControlArgs a.mem at mem
  have regs : (b.mem 28).toNat=i ∧ b.mem 32=BitVec.ofNat w c ∧ (b.mem 24).toNat=g ∧
      (b.mem 25).toNat=w ∧ (b.mem 26).toNat=base ∧ (b.mem 27).toNat=pos := by
    rw [mem];simpa [lemma92TextLaneReset_textControlArgs,regEval,Assignment.apply,RegOp.eval,pos] using
      And.intro op.level (And.intro op.count (And.intro op.depth (And.intro op.word (And.intro op.heap op.controlStart))))
  have low : regCells lemma92TextLaneReset_textControlArgs⊆Finset.range 33:=by decide
  have keep (x : ℕ) (hx : 33≤ x) : b.mem x=a.mem x := by
    rw [mem];exact regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (low h)).not_ge hx)
  have atB : b.pc=e+6:=pb.trans (by rw [pc];rfl)
  obtain ⟨pz,zi,zo,zc,image,bits,frame,foot⟩:=reset_text_lane_control ω b
    (atB.symm ▸ store) regs.1 regs.2.1 regs.2.2.1 regs.2.2.2.1 regs.2.2.2.2.1 regs.2.2.2.2.2
    room (by omega) ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right inside) base) 1).trans_lt address)
  let z:=run Q ω b textLaneResetCode.length
  refine ⟨z,⟨⟨6+textLaneResetCode.length,run_add ..⟩,zi.trans bi,zo.trans bo,zc.trans bc,
    fun r lo hi=>(frame r (by omega) hi).trans (keep r lo),?_⟩,
    pz.trans (by rw [atB];rfl),image,?_⟩
  · have small : regCells lemma92TextLaneReset_textControlArgs⊆resetLaneArea base limit w:=low.trans Finset.subset_union_left
    have ub : b.written⊆a.written∪resetLaneArea base limit w:= by
      rw [show b.written=a.written∪regCells lemma92TextLaneReset_textControlArgs from used];exact Finset.union_subset_union_right small
    have r33 : Finset.range 33⊆resetLaneArea base limit w:=Finset.subset_union_left
    obtain ⟨l,r⟩:=record_guard_write (base:=base) (by omega : 0< w) inside
    have bank : putFieldCells base pos w⊆resetLaneArea base limit w:=Finset.union_subset
      ((Finset.range_mono (by decide : 16≤33)).trans r33)
      ((Finset.insert_subset l (Finset.singleton_subset_iff.mpr r)).trans Finset.subset_union_right)
    exact (foot _ le_rfl).trans (Finset.union_subset ub ((Finset.union_subset
      ((Finset.range_mono (by decide : 24≤33)).trans r33) bank).trans Finset.subset_union_right))
  · intro j
    have eq : readBit b.mem base j=readBit a.mem base j:=by
      unfold readBit;rw [keep _ ((by omega : 33≤ base).trans (Nat.le_add_right ..))]
    rw [bits j,eq]

theorem reset_text_record {w e base start h u g tail i c limit : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (placed : ∀ k<128,Q[e+k]?=(resetTextRecordCode e)[k]?)
    (op : ResetRecordOperands a base start h u g tail i c)
    (safe : 50≤ base) (room : 3*g+1≤ w) (hashFit : 2*h<2^w) (tailFit : 2*tail<2^w)
    (wordEnd : limit<2^w) (address : base+limit/w+1<2^w)
    (inside : start+2*h+2*u+(3*g+1)+tail ≤ limit) :
    ∃ t, let z:=run Q ω a t
      let pos:=start+2*h+2*u
      let stop:=pos+(3*g+1)
      z.pc=e+128 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      SweepControlAt z.mem base pos g (triggerStart c (decide (i=0))) (c+1) ∧
      (∀ j, readBit z.mem base j =
        if pos≤ j ∧ j< stop then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos)
        else if (start+h≤ j ∧ j< start+2*h) ∨ (stop≤ j ∧ j< stop+tail) then false
        else readBit a.mem base j) ∧
      (∀ r,33≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪resetLaneArea base limit w := by
  let x:=resetSliceCode e 40 41
  let y:=resetSliceCode (e+40) 42 43
  let args:=lemma92TextLaneReset_textControlArgs.map Assignment.instr
  have xs : x.length=40:=rfl
  have ys : y.length=40:=rfl
  have ls : args.length=6:=rfl
  have all (k : ℕ) (hk : k<128) : Q[e+k]?=(x++(y++(args++textLaneResetCode)))[k]? := placed k hk
  have left (k : ℕ) (hk : k<40) : Q[e+k]?=x[k]? := by
    rw [all k (by omega),List.getElem?_append_left (xs.symm ▸ hk)]
  have right (k : ℕ) (hk : k<88) : Q[e+40+k]?=(y++(args++textLaneResetCode))[k]? := by
    rw [Nat.add_assoc,all (40+k) (by omega),List.getElem?_append_right (by rw [xs];omega),xs,Nat.add_sub_cancel_left]
  have middle (k : ℕ) (hk : k<40) : Q[e+40+k]?=y[k]? := by
    rw [right k (by omega),List.getElem?_append_left (ys.symm ▸ hk)]
  have last (k : ℕ) (hk : k<48) : Q[(e+80)+k]?=(args++textLaneResetCode)[k]? := by
    rw [show e+80+k=(e+40)+(40+k) by omega,right (40+k) (by omega),
      List.getElem?_append_right (by rw [ys];omega),ys,Nat.add_sub_cancel_left]
  have lastArgs (k : ℕ) (hk : k<6) : Q[e+80+k]?=lemma92TextLaneReset_textControlArgs[k]?.map Assignment.instr := by
    rw [last k (by omega),List.getElem?_append_left (ls.symm ▸ hk),show args=lemma92TextLaneReset_textControlArgs.map Assignment.instr from rfl,List.getElem?_map]
  have lastStore (k : ℕ) (hk : k<42) : Q[(e+80)+6+k]?=textLaneResetCode[k]? := by
    rw [Nat.add_assoc,last (6+k) (by omega),List.getElem?_append_right (by rw [ls];omega),ls,Nat.add_sub_cancel_left]
  obtain ⟨b,ab,pb,bitsB⟩:=clear_saved_range 40 41 (by decide) (by decide) ω left (by omega)
    safe wordEnd address (start+h) h a pc ⟨op.word,op.heap⟩ op.hashStart op.hashSize hashFit (by omega)
  have ob:=op.frame safe ab.keep
  let stop:=start+2*h+2*u+(3*g+1)
  obtain ⟨d,bd,pd,bitsD⟩:=clear_saved_range 42 43 (by decide) (by decide) ω middle (by omega)
    safe wordEnd address stop tail b pb ⟨ob.word,ob.heap⟩ ob.tailStart ob.tailSize tailFit inside
  have od:=ob.frame safe bd.keep
  obtain ⟨z,dz,pz,image,bitsZ⟩:=lemma92TextLaneReset_resetTextRecord_tail ω d pd lastArgs lastStore od room safe (by omega) address
  have az:=(ab.trans bd).trans dz
  obtain ⟨t,runZ⟩:=az.reach
  refine ⟨t,?_⟩
  dsimp only
  rw [runZ]
  refine ⟨pz,az.input,az.output,az.coin,image,?_,az.keep,?_⟩
  · intro j;rw [bitsZ j,bitsD j,bitsB j]
    dsimp only [stop]
    split_ifs <;> (first | rfl | omega)
  · intro s hs;exact (run_written_mono Q ω a hs).trans (runZ.symm ▸ az.writes)

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetLayout -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

theorem text_payload_length (σ m n i c : ℕ) :
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let g:=Nat.clog 2 (c+2)
    let t:=(g+1)*slotBits (kCnt σ m) n+5
    countPayloadBits σ m n i c=2*h+2*u+(3*g+1)+t := by
  intro h u g t
  have v : Nat.clog 2 (2*(c+2))=g+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(c+2))]
    rw [show (2*(c+2)+2-1)/2=c+2 by omega]
  simp only [countPayloadBits,v]
  dsimp only [t,u,g,h]; omega

theorem prepare_text_reset {Q : Program} {w σ m n i c base start : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (site : ∀ k< resetLayoutOps.length,Q[a.pc+k]?=resetLayoutOps[k]?.map Assignment.instr)
    (ptr : (a.mem 1).toNat=start) (word : (a.mem 2).toNat=w) (heap : (a.mem 3).toNat=base)
    (unit : a.mem 8=1) (depth : (a.mem 10).toNat=Nat.clog 2 (c+2)) (count : (a.mem 12).toNat=c)
    (level : (a.mem 14).toNat=i)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m))
    (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (bits : a.mem 36=BitVec.ofNat w (levelBits σ m i)) (slot : a.mem 37=BitVec.ofNat w (slotBits (kCnt σ m) n))
    (hw : 0< w) (endFits : start+countPayloadBits σ m n i c<2^w) :
    let z:=run Q ω a 23
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let g:=Nat.clog 2 (c+2)
    let tail:=(g+1)*slotBits (kCnt σ m) n+5
    z.pc=a.pc+23 ∧ ResetRecordOperands z base start h u g tail i c ∧
    (z.mem 50).toNat=start+countPayloadBits σ m n i c ∧
    z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
    (∀ r, r<38 ∨ 51≤ r → z.mem r=a.mem r) ∧
    z.written⊆a.written∪Finset.range 51 := by
  intro z h u g tail
  obtain ⟨pc,mem,zi,zo,zc,zw⟩:=reg_circuit Q ω resetLayoutOps a site
  change z.mem=regEval resetLayoutOps a.mem at mem
  let W:=BitVec.ofNat w
  have cast {r v : ℕ} (hr : (a.mem r).toNat=v) : a.mem r=W v:=by rw [←hr];simp [W]
  have len : countPayloadBits σ m n i c=2*h+2*u+(3*g+1)+tail := text_payload_length .. 
  have endWord : start+2*h+2*u+(3*g+1)+tail<2^w:=by omega
  let t:=slotBits (kCnt σ m) n
  let rootTerm:=if i=0 then bigL σ m else 0
  let triple:=a.mem 10+a.mem 10+a.mem 10
  let doubleHash:=a.mem 34*(triple+a.mem 35)
  let origin:=a.mem 1+doubleHash+a.mem 36+a.mem 36
  let sh:=doubleHash >>> (a.mem 8).toNat
  let tailPos:=origin+triple+a.mem 8
  let tailSize:=(a.mem 10+a.mem 8)*a.mem 37+(a.mem 8+a.mem 8+(a.mem 8+a.mem 8)+a.mem 8)
  have exactRegs : z.mem 40=a.mem 1+sh ∧ z.mem 41=sh ∧ z.mem 42=tailPos ∧ z.mem 43=tailSize ∧
      z.mem 44=a.mem 2 ∧ z.mem 45=a.mem 3 ∧ z.mem 46=origin ∧ z.mem 47=a.mem 10 ∧
      z.mem 48=a.mem 14 ∧ z.mem 49=a.mem 12 ∧ z.mem 50=tailPos+tailSize := by
    rw [mem]
    simp [resetLayoutOps,regEval,Assignment.apply,RegOp.eval,triple,doubleHash,origin,sh,tailPos,tailSize]
  have tri : triple=W (3*g) := by dsimp [triple];rw [cast depth];simp only [W,←BitVec.ofNat_add];congr 1;omega
  have dh : doubleHash=W (2*h) := by
    dsimp only [doubleHash];rw [scale,tri,root]
    dsimp only [h,countHashBits,g,W];rw [←BitVec.ofNat_add,←BitVec.ofNat_mul]
    congr 1;ring
  have half : sh=W h := by
    dsimp only [sh];rw [dh,unit,show (1:BitVec w).toNat=1 from BitVec.toNat_one hw]
    apply BitVec.eq_of_toNat_eq
    simp [W,BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (by omega : 2*h<2^w),Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : h<2^w)]
  have po : origin=W (start+2*h+2*u) := by
    dsimp only [origin];rw [cast ptr,dh,bits];simp only [W,←BitVec.ofNat_add];congr 1;dsimp only [u];omega
  have tp : tailPos=W (start+2*h+2*u+(3*g+1)) := by
    dsimp only [tailPos];rw [po,tri,unit];simp only [W,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add];congr 1
  have ts : tailSize=W tail := by
    dsimp only [tailSize];rw [cast depth,unit,slot]
    simp only [W,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul];rfl
  obtain ⟨v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50⟩:=exactRegs
  have val (x : ℕ) (hx : x<2^w) : (W x).toNat=x := by simp [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  refine ⟨pc,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,zi,zo,zc,?_,?_⟩
  · rw [v40,cast ptr,half,show W start+W h=W (start+h) from (BitVec.ofNat_add ..).symm,val _ (by omega)]
  · rw [v41,half,val _ (by omega)]
  · rw [v42,tp,val _ (by omega)]
  · rw [v43,ts,val _ (by omega)]
  · exact (congrArg BitVec.toNat v44).trans word
  · exact (congrArg BitVec.toNat v45).trans heap
  · rw [v46,po,val _ (by omega)]
  · exact (congrArg BitVec.toNat v47).trans depth
  · exact (congrArg BitVec.toNat v48).trans level
  · exact v49.trans (cast count)
  · rw [v50,tp,ts,show W (start+2*h+2*u+(3*g+1))+W tail=W (start+2*h+2*u+(3*g+1)+tail) from (BitVec.ofNat_add ..).symm,
      val _ endWord,len];omega
  · intro r hr;rw [mem];apply regEval_preserves
    intro hit
    have bounded : regCells resetLayoutOps⊆Finset.Icc 38 50:=by decide
    have := Finset.mem_Icc.mp (bounded hit);omega
  · rw [show z.written=a.written∪regCells resetLayoutOps from zw]
    exact Finset.union_subset_union_right (by decide)
end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetHeap -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

@[simp] theorem text_reset_payload_length (w σ m i c : ℕ) (old : List Bool) :
    (textResetPayload w σ m i c old).length = old.length := by simp [textResetPayload]

theorem text_reset_heap_writeback {w σ m n base height i : ℕ}
    (a z : Config w) (counts : ℕ→ℕ) (payload : ℕ→List Bool) (valid : i< height)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage a base 0 (countRecordHeap height counts payload)) :
    let c:=counts i
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let g:=Nat.clog 2 (c+2)
    let start:=startBit (countRecordBits σ m n counts) i+(countHeader c).length
    let pos:=start+2*h+2*u
    let stop:=pos+(3*g+1)
    let tail:=(g+1)*slotBits (kCnt σ m) n+5
    (∀ j,readBit z.mem base j=
      if pos≤ j ∧ j< stop then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos)
      else if (start+h≤ j ∧ j< start+2*h) ∨ (stop≤ j ∧ j< stop+tail) then false else readBit a.mem base j) →
    let rows:=Function.update payload i (textResetPayload w σ m i c (payload i))
    HeaderImage z base 0 (countRecordHeap height counts rows) ∧
    (∀ j< height,(rows j).length=countPayloadBits σ m n j (counts j)) ∧
    ∀ j, j< start ∨ start+(payload i).length≤ j → readBit z.mem base j=readBit a.mem base j := by
  intro c h u g start pos stop tail mask rows
  let off:=2*h+2*u
  let ctlEnd:=off+(3*g+1)
  have sz : (payload i).length=off+(3*g+1)+tail:=(sizes i valid).trans (text_payload_length ..)
  have pos' : pos=start+off:=by dsimp only [pos,off];omega
  have stop' : stop=start+ctlEnd:=by dsimp only [stop,ctlEnd];omega
  have keep (x : ℕ) (hx : x< start ∨ start+(payload i).length≤ x) :
      readBit z.mem base x=readBit a.mem base x := by
    rw [mask x]
    dsimp only [stop,pos,off] at *
    split_ifs <;> (first | rfl | omega)
  have old : HeaderImage a base start (payload i):=
    (count_record_heap_slices a base σ m n height counts payload sizes image i valid).2
  have newImage : HeaderImage z base start (textResetPayload w σ m i c (payload i)) := by
    intro k hk
    have hlen : k<(payload i).length := by simpa using hk
    rw [mask (start+k),pos',stop']
    have sub : start+k-(start+off)=k-off:=by omega
    simp only [textResetPayload,List.getElem?_ofFn,hlen,dif_pos,Option.getD_some,sub]
    change (if start+off≤ start+k ∧ start+k< start+ctlEnd then _
      else if (start+h≤ start+k ∧ start+k< start+2*h) ∨ (start+ctlEnd≤ start+k ∧ start+k< start+ctlEnd+tail)
        then false else _) =
        (if off≤ k ∧ k< ctlEnd then _ else if (h≤ k ∧ k<2*h) ∨ ctlEnd≤ k then false else _)
    have inRange : k< ctlEnd+tail:=by dsimp only [ctlEnd];omega
    have ix : (start+off≤ start+k ∧ start+k< start+ctlEnd) ↔ off≤ k ∧ k< ctlEnd:=by omega
    have ix' : ((start+h≤ start+k ∧ start+k< start+2*h) ∨ (start+ctlEnd≤ start+k ∧ start+k< start+ctlEnd+tail)) ↔
      (h≤ k ∧ k<2*h) ∨ ctlEnd≤ k:=by omega
    simp only [ix,ix',old k hlen] <;> rfl
  refine ⟨count_record_heap_writeback a z base σ m n height counts payload sizes image i valid _
    (text_reset_payload_length ..) newImage (by simpa using keep),?_,keep⟩
  intro j hj
  by_cases same : j=i
  · subst j;simpa [rows] using sizes i valid
  · simpa [rows,Function.update_of_ne same] using sizes j hj

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetScan -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof ImplementationProof

private theorem lemma92TextLaneResetScan_scanLayout {Q : Program} {e : ℕ}
    (site : ∀ k<180, Q[e+k]?=(resetAtHeaderCode e)[k]?) :
    AtBoundary Q scanCountCode e 29 ∧
    (∀ k<23,Q[e+29+k]?=resetLayoutOps[k]?.map Assignment.instr) ∧
    (∀ k<128,Q[e+52+k]?=(resetTextRecordCode (e+52))[k]?) := by
  let x:=scanCountCode.map (offsetInstr e)
  let y:=resetLayoutOps.map Assignment.instr
  let z:=resetTextRecordCode (e+52)
  have lx : x.length=29:=rfl
  have ly : y.length=23:=rfl
  have all (k : ℕ) (hk : k<180) : Q[e+k]?=(x++(y++z))[k]? := site k hk
  have later (k : ℕ) (hk : k<151) : Q[e+29+k]?=(y++z)[k]? := by
    rw [Nat.add_assoc,all _ (by omega),List.getElem?_append_right (by rw [lx];omega),lx,Nat.add_sub_cancel_left]
  refine ⟨?_,?_,?_⟩
  · intro k hk;rw [all _ (by omega),List.getElem?_append_left (lx.symm ▸ hk)]
    exact List.getElem?_map
  · intro k hk;rw [later _ (by omega),List.getElem?_append_left (ly.symm ▸ hk)]
    exact List.getElem?_map
  · intro k hk;rw [show e+52+k=e+29+(23+k) by omega,later _ (by omega),
      List.getElem?_append_right (by rw [ly];omega),ly,Nat.add_sub_cancel_left]

theorem reset_text_record_from_header {Q : Program} {w e base σ m n height i : ℕ}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (placed : ∀ k<180,Q[e+k]?=(resetAtHeaderCode e)[k]?)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool) (valid : i< height)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage a base 0 (countRecordHeap height counts payload))
    (op : TextResetScanRegs a σ m n i base (startBit (countRecordBits σ m n counts) i))
    (safe : 51≤ base) (big : 2<2^w) (countFits : counts i<2^w)
    (room : 3*Nat.clog 2 (counts i+2)+1≤ w)
    (wordEnd : 2*startBit (countRecordBits σ m n counts) height<2^w)
    (address : base+startBit (countRecordBits σ m n counts) height/w+1<2^w) :
    let c:=counts i
    let g:=Nat.clog 2 (c+2)
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let start:=startBit (countRecordBits σ m n counts) i+(countHeader c).length
    let rows:=Function.update payload i (textResetPayload w σ m i c (payload i))
    let limit:=startBit (countRecordBits σ m n counts) height
    ∃ t,let z:=run Q ω a t
      z.pc=e+180 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap height counts rows) ∧
      (∀ j< height,(rows j).length=countPayloadBits σ m n j (counts j)) ∧
      SweepControlAt z.mem base (start+2*h+2*u) g (triggerStart c (decide (i=0))) (c+1) ∧
      (z.mem 50).toNat=startBit (countRecordBits σ m n counts) (i+1) ∧
      (z.mem 44).toNat=w ∧ (z.mem 45).toNat=base ∧ (z.mem 48).toNat=i ∧
      (∀ r, (33≤ r ∧ r<38 ∨ 51≤ r) → r< base → z.mem r=a.mem r) ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪(Finset.range 51∪guardedRecordArea base limit w) := by
  intro c g h u start rows limit
  let next:=startBit (countRecordBits σ m n counts) (i+1)
  let width:=countPayloadBits σ m n i c
  let tail:=(g+1)*slotBits (kCnt σ m) n+5
  have finish : start+width=next:=by
    dsimp only [start,width,c,next]
    rw [startBit_succ,countRecordBits];omega
  have len : width=2*h+2*u+(3*g+1)+tail:=text_payload_length ..
  have lim : next≤ limit:=startBit_mono _ (Nat.succ_le_of_lt valid)
  change base+limit/w+1<2^w at address
  change 2*limit<2^w at wordEnd
  have pos : 0< w:=by omega
  have wordLimit : limit<2^w:=by change 2*limit<2^w at wordEnd;omega
  have payloadFit : start+width<2^w:=by omega
  obtain ⟨scan,layout,reset⟩:=lemma92TextLaneResetScan_scanLayout placed
  have head:= (count_record_heap_slices a base σ m n height counts payload sizes image i valid).1
  obtain ⟨t,_,pcB,ptr,depth,arity,unit,bi,bo,bc,keepB,useB⟩:=inline_scan_count_header scan ω a base _ c pc op.pointer
    op.word op.heap (by omega) big countFits (by change start<2^w;omega)
    (by change base+start/w<2^w
        exact (Nat.add_le_add_left (Nat.div_le_div_right (by omega : start≤ limit)) base).trans_lt (by omega)) head
  let b:=run Q ω a t
  let d:=run Q ω b 23
  have un (r : ℕ) (lo : 13≤ r) : b.mem r=a.mem r:=keepB r (by simp [scanCountCells];omega)
  have keep2 : b.mem 2=a.mem 2:=keepB 2 (by decide)
  have keep3 : b.mem 3=a.mem 3:=keepB 3 (by decide)
  obtain ⟨pd,regs,endD,di,dout,dc,keepD,useD⟩:=prepare_text_reset (σ:=σ) (m:=m) (n:=n) (i:=i) ω b
    (pcB.symm ▸ layout) ptr ((congrArg BitVec.toNat keep2).trans op.word) ((congrArg BitVec.toNat keep3).trans op.heap)
    unit depth arity ((congrArg BitVec.toNat (un 14 (by decide))).trans op.index)
    ((un 34 (by decide)).trans op.scale) ((un 35 (by decide)).trans op.root)
    ((un 36 (by decide)).trans op.label) ((un 37 (by decide)).trans op.slot) pos payloadFit
  have loc : d.pc=e+52:=pd.trans (by rw [pcB])
  obtain ⟨v,pz,zi,zo,zc,ctl,bits,keepZ,useZ⟩:=reset_text_record ω d loc reset regs (by omega) room
    (by change 2*h<2^w;omega) (by change 2*tail<2^w;omega)
    wordLimit address (by change start+2*h+2*u+(3*g+1)+tail≤ limit;omega)
  let z:=run Q ω d v
  have before (j : ℕ) : readBit d.mem base j=readBit a.mem base j:=by
    unfold readBit
    have low : 51≤ base+j/w:=safe.trans (Nat.le_add_right ..)
    rw [keepD _ (Or.inr low),un _ (by omega)]
  have finalMask (j : ℕ) := (bits j).trans (by rw [before j])
  have ⟨full,lens,away⟩:=text_reset_heap_writeback a z counts payload valid sizes image finalMask
  have keep (r : ℕ) (lo : 33≤ r) (hi : r< base) : z.mem r=d.mem r:=keepZ r lo hi
  have all : run Q ω a (t+23+v)=z:=by rw [run_add,run_add]
  refine ⟨t+23+v,?_⟩
  dsimp only
  rw [all]
  refine ⟨pz,zi.trans (di.trans bi),zo.trans (dout.trans bo),zc.trans (dc.trans bc),full,lens,ctl,
    (congrArg BitVec.toNat (keep 50 (by decide) (by omega))).trans (endD.trans finish),
    (congrArg BitVec.toNat (keep 44 (by decide) (by omega))).trans regs.word,
    (congrArg BitVec.toNat (keep 45 (by decide) (by omega))).trans regs.heap,
    (congrArg BitVec.toNat (keep 48 (by decide) (by omega))).trans regs.level,?_,?_,?_⟩
  · intro r hr hi;exact (keep r (by omega) hi).trans ((keepD r (by omega)).trans (un r (by omega)))
  · intro j hj;apply away j (Or.inr ?_);rw [sizes i valid];change start+width≤ j;omega
  · intro s hs;apply (run_written_mono Q ω a hs).trans
    rw [all]
    let arena:=Finset.range 51∪guardedRecordArea base limit w
    have low : Finset.range 51⊆arena:=Finset.subset_union_left
    have ub : b.written⊆a.written∪arena:=(useB t le_rfl).trans (Finset.union_subset_union_right
      ((by decide : scanCountCells⊆Finset.range 51).trans low))
    have ud : d.written⊆a.written∪arena:=useD.trans (Finset.union_subset ub (low.trans Finset.subset_union_right))
    have subset : resetLaneArea base limit w⊆arena:=Finset.union_subset
      ((Finset.range_mono (by decide : 33≤51)).trans low) Finset.subset_union_right
    exact (useZ v le_rfl).trans (Finset.union_subset ud (subset.trans Finset.subset_union_right))

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof ImplementationProof

theorem reset_stack_test {Q : Program} {w e remaining : ℕ} (site : ResetStackAt Q e)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e) (left : (a.mem 55).toNat=remaining)
    (hw : 0< w) (small : 2*remaining<2^w) :
    let b:=run Q ω a 3
    b.pc=(if remaining=0 then e+192 else e+3) ∧ b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
    (0< remaining → (b.mem 56).toNat=remaining-1) ∧
    (∀ r,r≠8 → r≠56 → b.mem r=a.mem r) ∧ b.written⊆a.written∪Finset.range 57 := by
  let z:=run Q ω a 2
  obtain ⟨pz,mem,zi,zo,zc,zu⟩:=reg_circuit Q ω textResetTest a (pc.symm ▸ site.test)
  have loc : z.pc=e+2:=pz.trans (congrArg (·+2) pc)
  change z.mem=regEval textResetTest a.mem at mem
  have digit : z.mem 56=a.mem 55-1:=by rw [mem];rfl
  have sign : (z.mem 56).msb=decide (remaining=0):=by rw [digit,header_zero_test hw _ (by rwa [left]),left]
  have last : run Q ω a 3={z with pc:=if remaining=0 then e+192 else e+3} := by
    change step Q ω z=_;by_cases h : remaining=0 <;> simp [step,loc,site.branch,sign,h]
  dsimp only
  rw [last]
  refine ⟨rfl,zi,zo,zc,?_,?_,?_⟩
  · intro h;change (z.mem 56).toNat=_;rw [digit]
    have raw : a.mem 55=BitVec.ofNat w remaining:=by rw [←left];simp
    rw [raw,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · intro r h8 h56;change z.mem r=_;rw [mem];apply regEval_preserves
    simp [textResetTest,regCells,h8,h56]
  · change z.written⊆_;rw [show z.written=a.written∪regCells textResetTest from zu]
    exact Finset.union_subset_union_right (by decide)

theorem reset_stack_next {Q : Program} {w e σ m n base i nxt rem : ℕ} (site : ResetStackAt Q e)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e+183)
    (offset : (a.mem 50).toNat=nxt) (word : (a.mem 44).toNat=w) (heap : (a.mem 45).toNat=base)
    (idx : (a.mem 48).toNat=i) (more : (a.mem 56).toNat=rem)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m))
    (label : a.mem 53=BitVec.ofNat w (levelBits σ m 1))
    (slot : a.mem 37=BitVec.ofNat w (slotBits (kCnt σ m) n)) (fit : i+1<2^w) :
    let b:=run Q ω a 9
    b.pc=e ∧ TextResetScanRegs b σ m n (i+1) base nxt ∧ (b.mem 55).toNat=rem ∧
    b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
    (∀ r,56< r ∨ r=53 → b.mem r=a.mem r) ∧ b.written⊆a.written∪Finset.range 57 := by
  let d:=run Q ω a 8
  obtain ⟨pd,mem,di,dout,dc,useD⟩:=reg_circuit Q ω textResetNext a (pc.symm ▸ site.advance)
  have pd' : d.pc=e+191:=pd.trans (by rw [pc];rfl)
  have done : run Q ω a 9={d with pc:=e}:=by change step Q ω d=_;simp [step,pd',site.back]
  change d.mem=regEval textResetNext a.mem at mem
  have v : d.mem 1=a.mem 50 ∧ d.mem 2=a.mem 44 ∧ d.mem 3=a.mem 45 ∧ d.mem 14=a.mem 48+1 ∧
      d.mem 34=a.mem 34 ∧ d.mem 35=0 ∧ d.mem 36=a.mem 53 ∧ d.mem 37=a.mem 37 ∧ d.mem 55=a.mem 56:=by
    rw [mem];simp [textResetNext,regEval,Assignment.apply,RegOp.eval]
  obtain ⟨po,wo,he,ix,sc,rt,la,sl,le⟩:=v
  dsimp only
  rw [done]
  refine ⟨rfl,⟨(congrArg BitVec.toNat po).trans offset,(congrArg BitVec.toNat wo).trans word,
    (congrArg BitVec.toNat he).trans heap,?_,sc.trans scale,?_,?_,sl.trans slot⟩,(congrArg BitVec.toNat le).trans more,
    di,dout,dc,?_,?_⟩
  · change (d.mem 14).toNat=_
    have hw : 0< w:=by cases w with
                        | zero => simp at fit
                        | succ n => omega
    rw [ix,BitVec.toNat_add,idx,show (1:BitVec w).toNat=1 from BitVec.toNat_one hw,Nat.mod_eq_of_lt fit]
  · simpa using rt
  · simpa [levelBits] using la.trans label
  · intro r hr;change d.mem r=_;rw [mem];apply regEval_preserves
    simp [textResetNext,regCells];omega
  · change d.written⊆_;rw [show d.written=a.written∪regCells textResetNext from useD]
    exact Finset.union_subset_union_right (by decide)

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackReset -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

private theorem lemma92TextLaneStackReset_resetRowsNext (w σ m height i : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) (live : i< height) :
    resetRowsFrom w σ m height (i+1) counts
      (Function.update payload i (textResetPayload w σ m i (counts i) (payload i))) =
    resetRowsFrom w σ m height i counts payload := by
  funext j
  by_cases eq : j=i
  · subst j;simp [resetRowsFrom,live]
  · have test : i+1≤ j ↔ i≤ j:=by omega
    simp [resetRowsFrom,test,eq]

theorem reset_text_stack_from {Q : Program} {w e σ m n base height : ℕ}
    (site : ResetStackAt Q e) (ω : ℕ→BitVec w) (counts : ℕ→ℕ)
    (safe : 57≤ base) (big : 2<2^w) (heightFits : 2*height<2^w)
    (countFits : ∀ j< height, counts j<2^w)
    (room : ∀ j< height, 3*Nat.clog 2 (counts j+2)+1≤ w)
    (wordEnd : 2*startBit (countRecordBits σ m n counts) height<2^w)
    (addrEnd : base+startBit (countRecordBits σ m n counts) height/w+1<2^w)
    (remaining i : ℕ) (payload : ℕ→List Bool) (a : Config w) (partition : i+remaining=height)
    (pc : a.pc=e) (remainingAt : (a.mem 55).toNat=remaining)
    (op : TextResetScanRegs a σ m n i base (startBit (countRecordBits σ m n counts) i))
    (nextWidth : a.mem 53=BitVec.ofNat w (levelBits σ m 1))
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage a base 0 (countRecordHeap height counts payload)) :
    let limit:=startBit (countRecordBits σ m n counts) height
    let fresh:=resetRowsFrom w σ m height i counts payload
    ∃ t,let z:=run Q ω a t
      z.pc=e+192 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap height counts fresh) ∧
      (z.mem 1).toNat=limit ∧ (z.mem 14).toNat=height ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ r,57≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪(Finset.range 57∪guardedRecordArea base limit w) := by
  intro limit fresh
  let arena:=Finset.range 57∪guardedRecordArea base limit w
  have hw : 0< w:=by cases w with
                      | zero => norm_num at big
                      | succ n => omega
  have low : Finset.range 57⊆arena:=Finset.subset_union_left
  induction remaining generalizing i payload a with
  | zero =>
    have ih : i=height:=by omega
    obtain ⟨p,ii,oo,cc,_,keep,used⟩:=reset_stack_test site ω a pc remainingAt hw (by omega)
    let z:=run Q ω a 3
    have old (j : ℕ) : readBit z.mem base j=readBit a.mem base j:=by
      unfold readBit;have h:=safe.trans (Nat.le_add_right base (j/w));rw [keep _ (by omega) (by omega)]
    have rowsEq : fresh=payload:=by
      funext j;change (if i≤ j ∧ j< height then _ else _)=_
      rw [if_neg (by omega)]
    refine ⟨3,by simpa using p,ii,oo,cc,?_,?_,?_,fun j _=> old j,fun r hr _=> keep r (by omega) (by omega),?_⟩
    · rw [rowsEq];intro j hj;rw [old];exact image j hj
    · rw [keep 1 (by decide) (by decide),op.pointer,ih]
    · exact (congrArg BitVec.toNat (keep 14 (by decide) (by decide))).trans (op.index.trans ih)
    · intro s hs;exact (run_written_mono Q ω a hs).trans (used.trans (Finset.union_subset_union_right low))
  | succ k ih =>
    have live : i< height:=by omega
    let b:=run Q ω a 3
    obtain ⟨pB,bi,bo,bc,moreB,keepB,useB⟩:=reset_stack_test site ω a pc remainingAt hw (by omega)
    have atB : b.pc=e+3:=by simpa using pB
    have fb (r : ℕ) (hr : r≠8) (hr' : r≠56) : b.mem r=a.mem r:=keepB r hr hr'
    have firstBits (j : ℕ) : readBit b.mem base j=readBit a.mem base j:=by
      unfold readBit;have hi:=safe.trans (Nat.le_add_right base (j/w));rw [fb _ (by omega) (by omega)]
    have imageB : HeaderImage b base 0 (countRecordHeap height counts payload):=by
      intro j hj;rw [firstBits];exact image j hj
    have opB : TextResetScanRegs b σ m n i base (startBit (countRecordBits σ m n counts) i):=
      ⟨(congrArg BitVec.toNat (fb 1 (by decide) (by decide))).trans op.pointer,
       (congrArg BitVec.toNat (fb 2 (by decide) (by decide))).trans op.word,
       (congrArg BitVec.toNat (fb 3 (by decide) (by decide))).trans op.heap,
       (congrArg BitVec.toNat (fb 14 (by decide) (by decide))).trans op.index,
       (fb 34 (by decide) (by decide)).trans op.scale,(fb 35 (by decide) (by decide)).trans op.root,
       (fb 36 (by decide) (by decide)).trans op.label,(fb 37 (by decide) (by decide)).trans op.slot⟩
    obtain ⟨s,pd,di,dout,dc,imageD,sizeD,_,nxt,ww,hp,ix,keepD,bitsD,usedD⟩:=
      reset_text_record_from_header ω b atB site.row counts payload live sizes imageB opB (by omega)
        big (countFits i live) (room i live) wordEnd addrEnd
    let d:=run Q ω b s
    have fd (r : ℕ) (hr : 33≤ r ∧ r<38 ∨ 51≤ r) (hi : r< base) : d.mem r=b.mem r:=keepD r hr hi
    have rest : (d.mem 56).toNat=k:=by rw [fd 56 (by omega) (by omega)];simpa using moreB (by omega)
    obtain ⟨pz,opZ,numZ,zi,zo,zc,keepZ,useZ⟩:=reset_stack_next site ω d pd nxt ww hp ix rest
      ((fd 34 (by omega) (by omega)).trans opB.scale)
      ((fd 53 (by omega) (by omega)).trans ((fb 53 (by decide) (by decide)).trans nextWidth))
      ((fd 37 (by omega) (by omega)).trans opB.slot) (by omega)
    let z:=run Q ω d 9
    let rows:=Function.update payload i (textResetPayload w σ m i (counts i) (payload i))
    have nextWidth' : z.mem 53=BitVec.ofNat w (levelBits σ m 1):=
      (keepZ 53 (Or.inr rfl)).trans ((fd 53 (by omega) (by omega)).trans ((fb 53 (by decide) (by decide)).trans nextWidth))
    have lastBits (j : ℕ) : readBit z.mem base j=readBit d.mem base j:=by
      unfold readBit;have hi:=safe.trans (Nat.le_add_right base (j/w));rw [keepZ _ (Or.inl (by omega))]
    have im : HeaderImage z base 0 (countRecordHeap height counts rows):=by
      intro j hj;rw [lastBits];exact imageD j hj
    obtain ⟨t,pr,ri,ro,rc,ready,ptrR,idxR,tailR,callerR,usedR⟩:=
      ih (i+1) rows z (by omega) pz numZ opZ nextWidth' sizeD im
    have chain : run Q ω a ((3+s+9)+t)=run Q ω z t:=by rw [run_add,run_add,run_add]
    refine ⟨(3+s+9)+t,?_⟩
    dsimp only
    rw [chain]
    refine ⟨pr,ri.trans (zi.trans (di.trans bi)),ro.trans (zo.trans (dout.trans bo)),rc.trans (zc.trans (dc.trans bc)),
      ?_,ptrR,idxR,?_,?_,?_⟩
    · simpa only [rows,lemma92TextLaneStackReset_resetRowsNext _ _ _ _ _ _ _ live] using ready
    · intro j hj;exact (tailR j hj).trans ((lastBits j).trans ((bitsD j hj).trans (firstBits j)))
    · intro r hr hi;exact (callerR r hr hi).trans ((keepZ r (Or.inl (by omega))).trans
        ((fd r (Or.inr (by omega)) hi).trans (fb r (by omega) (by omega))))
    · intro v hv
      apply (run_written_mono Q ω a hv).trans
      rw [chain]
      have ub : b.written⊆a.written∪arena:=useB.trans (Finset.union_subset_union_right low)
      have small : Finset.range 51∪guardedRecordArea base limit w⊆arena :=
        Finset.union_subset ((Finset.range_mono (by decide : 51≤57)).trans low) Finset.subset_union_right
      have ud : d.written⊆a.written∪arena:=(usedD s le_rfl).trans
        (Finset.union_subset ub (small.trans Finset.subset_union_right))
      have uz : z.written⊆a.written∪arena:=useZ.trans (Finset.union_subset ud (low.trans Finset.subset_union_right))
      exact (usedR t le_rfl).trans (Finset.union_subset uz Finset.subset_union_right)

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackRate -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

private theorem lemma92TextLaneStackRate_height_le_record_end (σ m n : ℕ) (counts : ℕ→ℕ) (height : ℕ) :
    height≤ startBit (countRecordBits σ m n counts) height := by
  induction height with
  | zero => omega
  | succ j ih =>
    rw [startBit_succ]
    have pos : 0< countRecordBits σ m n counts j:=by simp only [countRecordBits,countPayloadBits];omega
    omega

theorem text_reset_word_bounds (k : ℕ) : ∃ W : ℕ, ∀ {σ w : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    W*ell T.length≤ w → ∀ h,h≤ topIndex (seededBuild P T seed) →
    let counts:=trainedCounts (seededBuild P T seed)
    let bits:=trainedHeapBits σ P.length T.length (seededBuild P T seed) h
    2<2^w ∧ 2*h<2^w ∧ (∀ i< h,counts i<2^w) ∧ (∀ i< h,3*Nat.clog 2 (counts i+2)+1≤ w) ∧
      2*bits<2^w ∧ promotionHeapBase w σ P.length+bits/w+1<2^w := by
  obtain ⟨A,offsets⟩:=count_records_offsets_fit k
  let M:=max A (2048*(k+1))
  refine ⟨M+2,?_⟩
  intro σ w P T seed hm mn hn alphabet wide h live counts bits
  let n:=T.length
  let u:=M*ell n
  have epos:=MainProof.ell_pos n
  have uWide : u+2≤ w:=by change (M+2)*ell n≤ w at wide;rw [Nat.add_mul] at wide;dsimp [u];omega
  have spare : 4*(2^u)≤2^w:=by
    have p:=Nat.pow_le_pow_right (by decide : 0<2) uWide
    rw [pow_add] at p;omega
  have whole : bits<2^u:=(offsets P T seed hn hm mn alphabet h live).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left ..)))
  have hp : h≤ bits:=lemma92TextLaneStackRate_height_le_record_end σ P.length n counts h
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have first:=(first_record_address_bounds (j:=0) hm mn hn σpos alphabet (Nat.zero_le _)
    (Nat.mul_le_mul_right (ell n) (le_max_right A (2048*(k+1))))).2.2.2.2.2.1
  change 512+68*bigL σ P.length+1<2^u at first
  have wide' : 2048*ell n≤ w:=
    (Nat.mul_le_mul_right _ (show 2048≤ M from (by omega : 2048≤2048*(k+1)).trans (le_max_right ..))).trans (by omega)
  have small (i : ℕ) (hi : i< h) : Nat.clog 2 (counts i+2)≤4*ell n:=
    trained_count_field_fits P T seed mn i (hi.trans_le live)
  refine ⟨by omega,by omega,?_,fun i hi=> by have q:=small i hi;omega,by omega,?_⟩
  · intro i hi
    have q:=small i hi
    have p:=(Nat.le_pow_clog (by decide : 1<2) (counts i+2)).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (counts i+2)≤ w by omega))
    omega
  · unfold promotionHeapBase recordsBaseAfterSeeds
    have a:=Nat.div_le_self (68*bigL σ P.length) (w/(2*hashQ (hashB σ P.length)))
    have b:=Nat.div_le_self bits w
    omega

theorem reset_trained_text_stack (k : ℕ) : ∃ W : ℕ, ∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    ∀ h,h≤ topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let counts:=trainedCounts B
    let w:=cw*ell n
    let base:=promotionHeapBase w σ m
    let limit:=trainedHeapBits σ m n B h
    let arena:=trainedParentArena w σ m n B h
    ∀ {Q : Program} {e : ℕ},ResetStackAt Q e → ∀ (ω : ℕ→BitVec w) (payload : ℕ→List Bool) (a : Config w),
    a.pc=e → (a.mem 55).toNat=h → TextResetScanRegs a σ m n 0 base 0 →
    a.mem 53=BitVec.ofNat w (levelBits σ m 1) →
    (∀ j< h,(payload j).length=countPayloadBits σ m n j (counts j)) →
    HeaderImage a base 0 (countRecordHeap h counts payload) → a.written⊆arena →
    ∃ t,let z:=run Q ω a t
      z.pc=e+192 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap h counts (resetRowsFrom w σ m h 0 counts payload)) ∧
      (z.mem 1).toNat=limit ∧ (z.mem 14).toNat=h ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ r,57≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆arena ∧
        (spaceBits w (run Q ω a s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨W,fit⟩:=text_reset_word_bounds k
  refine ⟨W,?_⟩
  intro cw hcw
  obtain ⟨K,cost⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ P T seed hm mn hn alphabet h live m n B counts w base limit arena Q e site ω payload a
    pc height op next sizes image old
  obtain ⟨big,heightFits,countFits,room,wordEnd,addrEnd⟩:=fit P T seed hm mn hn alphabet
    (Nat.mul_le_mul_right (ell n) hcw) h live
  have safe : 57≤ base:= (by decide : 57≤512).trans ((Nat.le_add_right 512 _).trans (Nat.le_add_right _ 1))
  obtain ⟨t,exitp,ii,oo,cc,newImage,ptr,idx,tail,caller,used⟩:=reset_text_stack_from site ω counts
    safe big heightFits countFits room wordEnd addrEnd h 0 payload a (by omega) pc height op next sizes image
  refine ⟨t,exitp,ii,oo,cc,newImage,ptr,idx,tail,caller,?_⟩
  have registers : Finset.range 57⊆arena:=(Finset.range_mono (by decide : 57≤512)).trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have within : Finset.range 57∪guardedRecordArea base limit w⊆arena:=
    Finset.union_subset registers Finset.subset_union_right
  intro s hs
  have inside:=(used s hs).trans (Finset.union_subset old within)
  exact ⟨inside,cost P T seed hm mn hn alphabet h live _ inside⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

theorem solution (k : ℕ) : ∃ W : ℕ, ∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    ∀ h,h≤ topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let counts:=trainedCounts B
    let w:=cw*ell n
    let base:=promotionHeapBase w σ m
    let limit:=trainedHeapBits σ m n B h
    let arena:=trainedParentArena w σ m n B h
    ∀ {Q : Program} {e : ℕ},ResetStackAt Q e → ∀ (ω : ℕ→BitVec w) (payload : ℕ→List Bool) (a : Config w),
    a.pc=e → (a.mem 55).toNat=h → TextResetScanRegs a σ m n 0 base 0 →
    a.mem 53=BitVec.ofNat w (levelBits σ m 1) →
    (∀ j< h,(payload j).length=countPayloadBits σ m n j (counts j)) →
    HeaderImage a base 0 (countRecordHeap h counts payload) → a.written⊆arena →
    ∃ t,let z:=run Q ω a t
      z.pc=e+192 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap h counts (resetRowsFrom w σ m h 0 counts payload)) ∧
      (z.mem 1).toNat=limit ∧ (z.mem 14).toNat=h ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ r,57≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆arena ∧
        (spaceBits w (run Q ω a s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) :=
  @ExactPatternStream.ImplementationProof.reset_trained_text_stack k
