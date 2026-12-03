-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.packed_promotion_for_widths
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:38:07.992856+00:00
-- url     : https://prove2.me/submissions/2c70e756-e122-4387-adeb-6a417defbc70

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
import Theorems.hex_89.hex_ae.Thm_ExactPatternStream_ImplementationProof_trained_positive_hash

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

/- Stage.Registers -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem step_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) :
    (step Q ω c).written ⊆ R := by
  cases hf : Q[c.pc]? with
  | none => simpa [step, hf] using hc
  | some I =>
    have hI := bound I (List.mem_of_getElem? hf)
    cases I <;> simp only [step, hf, WritesWithin, Config.assign] at hI ⊢
    all_goals first
      | exact hc
      | exact Finset.insert_subset hI hc
      | exact False.elim hI
      | split <;> exact hc
      | split <;> first | exact hc | exact Finset.insert_subset hI hc

theorem run_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) (t : ℕ) :
    (run Q ω c t).written ⊆ R := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [run_succ]; exact step_within ω bound _ ih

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

private theorem lemma92PackedBudget_log_level {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
  let g := (lvl B i).c+2
  let d := Nat.clog 2 g
  let b := hashB σ m
  let w := levelBits σ m i
  let L := bigL σ m
  have hg : 2 ≤ g := by dsimp [g]; omega
  have hd : 0 < d := Nat.clog_pos (by decide) (by omega)
  have hpow : g ≤ 2^d := Nat.le_pow_clog (by decide) _
  obtain ⟨hb,hw0,hwi⟩ := packed_widths hσ hm
  have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
  let z := if i=0 then L else 0
  have hw : (w:ℝ) ≤ 2*(b:ℝ)*(2:ℝ)^z := by
    by_cases hi : i=0
    · subst i
      have hL : L ≤ 2^L := (Nat.lt_pow_self (by decide : 1 < 2)).le
      have hl : (levelBits σ m 0:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hw0.trans hL
      simpa [z,w] using hl.trans (le_mul_of_one_le_left (by positivity) (by linarith : 1≤2*(b:ℝ)))
    · simpa [w,z,hi] using (show (levelBits σ m i:ℝ)≤2*(b:ℝ) by exact_mod_cast hwi i (by omega))
  have hdiv : (g:ℝ)*w/b ≤ 2*g*(2:ℝ)^z := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)< b)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ)≤ g by positivity)]
  have hgr : (g:ℝ)≤(2:ℝ)^d := by exact_mod_cast hpow
  have hz : (1:ℝ)≤(2:ℝ)^z := one_le_pow₀ (by norm_num)
  have hgr2 : (2:ℝ)≤ g := by exact_mod_cast hg
  have harg : 2+(g:ℝ)*w/b ≤ (2:ℝ)^(2+d+z) := by
    rw [pow_add,pow_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hgr (by positivity : (0:ℝ)≤(2:ℝ)^z),
      le_mul_of_one_le_right (show 0≤(g:ℝ) by positivity) hz]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<2+(g:ℝ)*w/b) harg
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  change Real.logb 2 (2 + ((g*w:ℕ):ℝ)/b) ≤ 3*(d:ℝ)+_
  rw [Nat.cast_mul]
  have hz' : (z:ℝ) = if i=0 then (bigL σ m:ℝ) else 0 := by split_ifs with h <;> simp [z,L,h]
  rw [← hz']
  push_cast at hlog
  have : (1:ℝ)≤ d := by exact_mod_cast hd
  linarith

theorem hash_budget_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,
      Real.logb 2 (2 + (hashInputWidth σ P.length (seededBuild P T ω) i : ℝ) /
        hashB σ P.length)) ≤ 4*(bigL σ P.length : ℝ) := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : (∑ i ∈ Finset.range j, (Nat.clog 2 ((lvl B i).c+2):ℝ)) ≤ (L:ℝ) := by
    exact_mod_cast (WeightProof.cost_bound P T ω hm hj)
  have hz : (∑ i ∈ Finset.range j, if i=0 then (L:ℝ) else 0) ≤ L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> first | exact le_rfl | positivity
  calc
    _ ≤ ∑ i ∈ Finset.range j, (3*(Nat.clog 2 ((lvl B i).c+2):ℝ)+(if i=0 then (L:ℝ) else 0)) :=
      Finset.sum_le_sum fun i _ => lemma92PackedBudget_log_level hσ hm B i
    _ ≤ _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; change _ ≤ 4*(L:ℝ); linarith

theorem packed_level_log {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) :=
  lemma92PackedBudget_log_level hσ hm B i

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

/- Stage.HashCodes -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem natBits_injective {q x y : ℕ} (hx : x<2^q) (hy : y<2^q)
    (he : natBits q x=natBits q y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j< q
  · exact List.map_inj_left.mp he j (by simpa using hj)
  · have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show q ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

end ExactPatternStream.HashProof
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

theorem inline_to_halt {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length=s+1) (atExit : Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (reach : Reach Q ω c d) (exitPC : d.pc=s) :
    ∃ k, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  obtain ⟨t,atT⟩:=reach
  obtain ⟨k,_,done,trace⟩:=inline_to_boundary contains length.le (.inr atExit) ω c d t atT exitPC
  exact ⟨k,done,trace⟩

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

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

theorem header_image_append_iff {w base off : ℕ} (c : Config w) (x y : List Bool) :
    HeaderImage c base off (x++y) ↔
      HeaderImage c base off x ∧ HeaderImage c base (off+x.length) y := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · rw [h j (by simp only [List.length_append]; omega),List.getElem?_append_left hj]
    · rw [Nat.add_assoc,h _ (by simp only [List.length_append]; omega),
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · rintro ⟨hx,hy⟩ j hj
    by_cases h : j < x.length
    · rw [List.getElem?_append_left h,hx _ h]
    · have q := Nat.le_of_not_gt h
      rw [List.getElem?_append_right q]
      have atBit := hy (j-x.length) (by simp only [List.length_append] at hj; omega)
      rwa [show off+x.length+(j-x.length)=off+j by omega] at atBit

end ExactPatternStream.CounterProof
end

/- Stage.CounterSeedCoordinates -/
section
namespace ExactPatternStream.CounterProof

theorem counter_seed_coordinate {D q : Nat} (row : Fin D → Nat × Nat)
    (r : Fin D) (second : Bool) {j : Nat} (hj : j< q) :
    counterSeedBit row q (q*(2*r.val+second.toNat)+j) =
      (if second then (row r).2 else (row r).1).testBit j := by
  have div : (q*(2*r.val+second.toNat)+j)/q = 2*r.val+second.toNat := by
    rw [Nat.mul_add_div (by omega : 0< q),Nat.div_eq_of_lt hj,Nat.add_zero]
  have md : (q*(2*r.val+second.toNat)+j)%q=j := by
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj]
  have hr := r.isLt
  have roundEq : (2*r.val+second.toNat)/2 = r.val := by cases second <;> simp [Bool.toNat] <;> omega
  have sideEq : (2*r.val+second.toNat)%2 = second.toNat := by cases second <;> simp [Bool.toNat] <;> omega
  simp only [counterSeedBit,div,md,roundEq,sideEq,dif_pos hr,if_neg (show q≠0 by omega)]
  cases second <;> rfl

theorem counter_seed_padding {D q pos : Nat} (row : Fin D → Nat × Nat)
    (out : q*(2*D) ≤ pos) : counterSeedBit row q pos=false := by
  by_cases z : q=0
  · simp [counterSeedBit,z]
  have hi : 2*D ≤ pos/q := (Nat.le_div_iff_mul_le (by omega : 0< q)).mpr
    (by simpa [Nat.mul_comm q] using out)
  have cut : ¬pos/q/2 < D := by omega
  simp [counterSeedBit,cut]

end ExactPatternStream.CounterProof
end

/- Stage.HashDimensions -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem hash_width (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    (hashEval L b s x).length=b := by
  classical
  unfold hashEval
  split_ifs with hab small
  · simp [hx]; omega
  · simp
  · have hd:=at_least_three_blocks (Nat.lt_of_not_ge hab) (show 4≤ b by omega)
    have hw : (applyRounds (List.ofFn s) (hashPhi L b x)).length=2 := by
      rw [rounds_len,List.length_ofFn]
      simpa [hashRounds,hab,small,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
    obtain ⟨a,c,he⟩:=List.length_eq_two.mp hw
    rw [he]; simp [hashPsi,natBits,hashQ]; omega

end ExactPatternStream.HashProof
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

/- Stage.LabelCode -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

theorem counter_fields {σ m : ℕ} {z : ℕ×ℕ} (h : IsCounter (kCnt σ m) z)
    (hv : val z≤2^bigL σ m) : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by
  refine ⟨h.1,?_⟩
  have hb : bigL σ m+1≤2^expBits σ m := Nat.le_pow_clog (by decide) _
  by_cases hz : z.1=0
  · have he:=h.2 (by rw [hz]; positivity); omega
  · have le : 2^z.2≤ val z := by unfold val; exact Nat.le_mul_of_pos_left _ (by omega)
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (le.trans hv)
    omega

private theorem lemma92LabelCode_cnt_inj {σ m : ℕ} {u v : ℕ×ℕ}
    (hu : u.1<2^(kCnt σ m+1)) (hv : v.1<2^(kCnt σ m+1))
    (hu' : u.2<2^expBits σ m) (hv' : v.2<2^expBits σ m) (h : codeCnt σ m u=codeCnt σ m v) : u=v := by
  let k:=kCnt σ m+1
  have len (a : ℕ) : (natBits k a).length=k := by simp [natBits]
  have left:=congrArg (List.take k) h
  change (natBits k u.1++_).take k=(natBits k v.1++_).take k at left
  rw [List.take_left' (len _),List.take_left' (len _)] at left
  have fst:=HashProof.natBits_injective hu hv left
  apply Prod.ext fst
  unfold codeCnt at h; rw [fst] at h
  exact HashProof.natBits_injective hu' hv' (List.append_cancel_left h)

theorem code_injective {σ m i : ℕ} {a b : Label} (ha : Coded σ m i a) (hb : Coded σ m i b)
    (h : codeLabel σ m i a=codeLabel σ m i b) : a=b := by
  have cap : σ+2≤2^levelBits σ m 0 := Nat.le_pow_clog (by decide) _
  cases i with
  | zero =>
    cases ha <;> cases hb <;> simp only [codeLabel,if_pos rfl] at h <;>
      first | rfl | (have e:=HashProof.natBits_injective (by omega) (by omega) h; first | omega | exact congrArg Label.raw e)
  | succ i =>
    cases ha with
    | marker => cases hb <;> simp_all [codeLabel]
    | @node _ y z α hy hm he =>
      cases hb with
      | marker => simp [codeLabel] at h
      | @node _ y' z' α' hy' hm' he' =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,List.cons.injEq,true_and] at h
        have ha : α=α' := by
          have hh:=congrArg List.getLast? h; simpa using hh
        subst α'
        have hmid:=List.append_cancel_right h
        have hyz:=congrArg (List.take (hashB σ m)) hmid
        rw [List.take_left' hy,List.take_left' hy'] at hyz
        subst y'
        have hz:=lemma92LabelCode_cnt_inj hm hm' he he' (List.append_cancel_left hmid)
        subst z'; rfl

end ExactPatternStream.SoundProof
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

/- Stage.LabelWordBits -/
section
namespace ExactPatternStream.MachineProof

theorem label_word_read_bit {w : Nat} (bits : List Bool) (fit : bits.length ≤ w)
    (j : Nat) (index : j < bits.length) :
    (((BitVec.ofBoolListBE bits).setWidth w >>> (bits.length-1-j)) &&& 1).toNat =
      (bits.getD j false).toNat := by
  let v := (BitVec.ofBoolListBE bits).setWidth w
  have shift : bits.length-1-j < bits.length := by omega
  have back : bits.length-1-(bits.length-1-j) = j := by omega
  have hw : 0 < w := by omega
  have hwShift : bits.length-1-j < w := Nat.lt_of_lt_of_le shift fit
  have low : v.getLsbD (bits.length-1-j) = bits.getD j false := by
    simp only [v,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
      decide_eq_true hwShift,decide_eq_true shift,back,Bool.true_and]
  change ((v >>> (bits.length-1-j)) &&& (1#w)).toNat = _
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD,BitVec.toNat_setWidth_of_le hw,
    BitVec.toNat_ofBool,BitVec.getLsbD_ushiftRight]
  simpa only [Nat.add_zero] using congrArg Bool.toNat low

end ExactPatternStream.MachineProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem packed_label_bit {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (packedLabelWord w σ m i x).getLsbD (levelBits σ m i-1-j) =
      (codeLabel σ m i x).getD j false := by
  have pos : levelBits σ m i-1-j < levelBits σ m i := by omega
  have twice : levelBits σ m i-1-(levelBits σ m i-1-j) = j := by omega
  simp only [packedLabelWord,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
    code_width legal,decide_eq_true (pos.trans_le fit),decide_eq_true pos,twice,Bool.true_and]

theorem packed_label_shift_mask {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (((packedLabelWord w σ m i x) >>> (levelBits σ m i-1-j)) &&& 1).toNat =
      ((codeLabel σ m i x).getD j false).toNat := by
  simpa only [packedLabelWord,code_width legal] using
    label_word_read_bit (codeLabel σ m i x) ((code_width legal).trans_le fit) j
      (hj.trans_eq (code_width legal).symm)

theorem packed_label_eq_iff {w σ m i : ℕ} {x y : Label}
    (left : Coded σ m i x) (right : Coded σ m i y) (fit : levelBits σ m i ≤ w) :
    packedLabelWord w σ m i x = packedLabelWord w σ m i y ↔ x = y := by
  constructor
  · intro equality
    apply code_injective left right
    apply List.ext_getElem ((code_width left).trans (code_width right).symm)
    intro j hx hy
    have hj : j < levelBits σ m i := hx.trans_eq (code_width left)
    have bit := congrArg (fun word : BitVec w => word.getLsbD (levelBits σ m i-1-j)) equality
    rw [packed_label_bit left fit j hj,packed_label_bit right fit j hj] at bit
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] using bit
  · rintro rfl
    rfl

theorem seeded_label_word_fits (k n m σ i : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n)
    (small : n ≤ 2*m) (nonempty : 1 ≤ σ) (alphabet : σ ≤ n^k) :
    levelBits σ m i ≤ (2*(64*(k+1)+33))*ell n := by
  let A := Nat.clog 2 (m+σ)
  let L := bigL σ m
  let w := (2*(64*(k+1)+33))*ell n
  let p : ℕ := residualPrime n m σ
  have A2 : 2 ≤ A := by
    by_contra! insufficient
    have b : m+σ ≤ 2^A := Nat.le_pow_clog (by decide) _
    have h : 2^A ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have qBound : Nat.clog 2 L ≤ 2*A := by
    apply Nat.clog_le_of_le_pow
    change 8*A ≤ 2^(2*A)
    rcases Nat.eq_or_lt_of_le A2 with h | h
    · rw [← h]
      decide
    · calc
        8*A ≤ 8*2^A := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2^(3+A) := by rw [pow_add]; rfl
        _ ≤ 2^(2*A) := Nat.pow_le_pow_right (by decide) (by omega)
  have pAbove : 2^(4*L) < p := (residualPrime_bounds k n m σ hmn hn alphabet).1
  have pSquare : p*p ≤ 2^w := residual_square_fits k n m σ hmn hn alphabet
  have squareBelow : 2^(8*L) < p*p := by
    rw [show 8*L=4*L+4*L by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt pAbove pAbove
  have wLarge : 8*L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (squareBelow.trans_le pSquare)
  have LA : L=8*A := rfl
  obtain ⟨_,root,rest⟩ := packed_widths nonempty (by omega : 1 ≤ m)
  cases i with
  | zero =>
    apply root.trans
    change L ≤ w
    omega
  | succ j =>
    apply (rest (j+1) (by omega)).trans
    change 2*(16*Nat.clog 2 L) ≤ w
    omega

end ExactPatternStream.MachineProof
end

/- Stage.FirstLearnedRecordImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof

theorem learned_callback_image_eq {σ m i w b L cap : ℕ} (seed : HSeed L b) (c tail : ℕ) (u v : Label) :
    countedCallbackFields (h:=cap) counterRecordSeed tail (learnedCallbackState (σ:=σ) (m:=m) (i:=i) (w:=w) seed c u v) =
    counterRecordPrefix cap (levelBits σ m i) c (counterRecordSeed (cap:=cap) seed) (fun _=> false)
      (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val)
      (0,alphaOf v) 0 ⟨c+1,by omega⟩ ++ List.replicate (tail+2) false := by
  have zero (a n : ℕ) : counterReaderSlice (fun _ : Fin 0=> false) a n=(fun _=> false) := by
    funext j
    unfold counterReaderSlice
    split <;> rfl
  simp only [countedCallbackFields,learnedCallbackState,zero]
  rw [List.ofFn_const,List.replicate_add]
  rfl

theorem trained_heap_callback_image {w σ m n i base : ℕ} (a : Config w) (counts : ℕ→ℕ)
    (payload : ℕ→List Bool) (u v : Label) :
    let width:=levelBits σ m i
    let c:=counts i
    let L:=(c+2)*width
    let h:=countHashBits σ m i c
    let tail:=(Nat.clog 2 (c+2)+1)*slotBits (kCnt σ m) n+3
    ∀ seed : HSeed L (hashB σ m),
    let st:=learnedCallbackState (σ:=σ) (m:=m) (i:=i) (w:=w) seed c u v
    let row:=counterRecordPrefix h width c (counterRecordSeed (cap:=h) seed) (fun _=> false)
      (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val)
      (0,alphaOf v) 0 ⟨c+1,by omega⟩ ++ List.replicate (tail+2) false
    let data:=Function.update payload i row
    (∀ j < i+1,(data j).length=countPayloadBits σ m n j (counts j)) →
    HeaderImage a base 0 (countRecordHeap (i+1) counts data) →
    HeaderImage a base (startBit (countRecordBits σ m n counts) i+(countHeader c).length)
      (countedCallbackFields (h:=h) counterRecordSeed tail st) := by
  intro width c L h tail seed st row data sizes image
  have selected := (count_record_heap_slices a base σ m n (i+1) counts data sizes image i (by omega)).2
  have actual : data i=row := Function.update_self ..
  rw [actual] at selected
  rw [show countedCallbackFields (h:=h) counterRecordSeed tail st=row from learned_callback_image_eq seed c tail u v]
  exact selected

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedHeapBudget -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open HashProof

private theorem lemma92SeedHeapBudget_rounds_le_log (b L : ℕ) :
    (hashRounds L b:ℝ)≤17*Real.logb 2 (2+(L:ℝ)/b) := by
  have ratio : 0≤(L:ℝ)/b := by positivity
  have logpos : 0≤ Real.logb 2 (2+(L:ℝ)/b) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  by_cases small : L≤ b ∨ b≤3
  · simp [hashRounds,small] <;> positivity
  · have hb : 4≤ b := by omega
    have hL : b< L := by omega
    have hh:=projection_bits_le hL hb
    push_cast at hh
    have bp : 0<(b:ℝ) := by exact_mod_cast (by omega : 0< b)
    have h : (b:ℝ)*hashRounds L b≤ b*(17*Real.logb 2 (2+(L:ℝ)/b)) := by nlinarith
    exact (mul_le_mul_iff_right₀ bp).mp h

theorem retained_rounds_le {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T s)) :
    let b:=hashB σ P.length
    let W:=hashInputWidth σ P.length (seededBuild P T s)
    (∑ i ∈ Finset.range j, hashRounds (W i) b) ≤ 68*bigL σ P.length := by
  intro b W
  have bound : (∑ i ∈ Finset.range j,(hashRounds (W i) b:ℝ))≤68*(bigL σ P.length:ℝ) := calc
    _ ≤ ∑ i ∈ Finset.range j,17*Real.logb 2 (2+(W i:ℝ)/b) :=
      Finset.sum_le_sum fun i _ => lemma92SeedHeapBudget_rounds_le_log b (W i)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have logs:=hash_budget_sum P T s hm hj
      change (∑ i ∈ Finset.range j,Real.logb 2 (2+(W i:ℝ)/b))≤4*(bigL σ P.length:ℝ) at logs
      linarith
  exact_mod_cast bound

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MainProof

theorem seed_moduli_fit (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n) (hσ : σ ≤ n^k) :
    let w := (64*(k+2)+2)*ell n
    hashPrime (hashB σ m) < 2^w ∧ (residualPrime n m σ : ℕ) < 2^w := by
  dsimp only
  let e := ell n
  have ep : 1≤ e := ell_pos n
  have nle : n≤2^e := (lt_pow_ell n).le
  have pos : 1≤ n := by omega
  have mle : m≤ n^(k+1) := hmn.trans (Nat.le_self_pow (by omega) n)
  have sle : σ≤ n^(k+1) := hσ.trans (Nat.pow_le_pow_right pos (by omega))
  have clog : Nat.clog 2 (m+σ) ≤ 1+e*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      m+σ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^e)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
      _ = _ := by rw [pow_add 2 1 (e*(k+1)),pow_one,pow_mul]
  have large : bigL σ m ≤ 8*(1+e*(k+1)) := Nat.mul_le_mul_left _ clog
  have logSelf : Nat.clog 2 (bigL σ m) ≤ bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have qle : hashQ (hashB σ m) ≤ 8*bigL σ m := by unfold hashQ hashB; omega
  let X := 2^(hashQ (hashB σ m)-1)
  obtain ⟨r,hr,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul X (by dsimp [X]; positivity)
  have hash : hashPrime (hashB σ m) ≤ 2^(hashQ (hashB σ m)+1) := calc
    _ ≤ r := Nat.find_min' _ ⟨hlo.le,hr⟩
    _ ≤ 2*X := hhi
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have res : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ'] using (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.2
  have cap : 8*bigL σ m+1 < (64*(k+2)+2)*e := by nlinarith
  dsimp [e] at cap
  exact ⟨hash.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    res.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem digit_lt {p : ℕ} [NeZero p] (xy : ZMod p × ZMod p) : digit xy< p*p := by
  have a:=ZMod.val_lt xy.1
  have b:= Nat.mul_le_mul_right p (show xy.2.val+1≤ p from ZMod.val_lt _)
  dsimp [digit]; nlinarith

theorem digit_decodes {p : ℕ} [NeZero p] (xy : ZMod p × ZMod p) :
    digit xy % p=xy.1.val ∧ digit xy / p=xy.2.val := by
  have hp:=NeZero.pos p
  have hx:=ZMod.val_lt xy.1
  dsimp [digit]
  rw [Nat.add_comm]
  simp [Nat.add_mul_div_right,hp,Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx]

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

theorem Packed.push_value (s : Packed) {g R d : ℕ} (hu : s.used< g)
    (hv : s.value< R^s.used) (hd : d< R) :
    s.value*R+d< R^(s.used+1) ∧ (s.push g R d).used< g ∧
      (s.push g R d).value< R^(s.push g R d).used := by
  have bound:=Nat.mul_le_mul_right R (show s.value+1≤ R^s.used from hv)
  have size : s.value*R+d< R^(s.used+1) := by rw [pow_succ]; nlinarith
  refine ⟨size,?_⟩
  by_cases full : s.used+1=g
  · simp [Packed.push,full]; omega
  · simp only [Packed.push,if_neg full]; exact ⟨by omega,size⟩

theorem Packed.push_pos (s : Packed) {g R d : ℕ} (hu : s.used< g) :
    g*(s.push g R d).addr+(s.push g R d).used=g*s.addr+s.used+1 ∧
      s.addr≤(s.push g R d).addr := by
  by_cases full : s.used+1=g <;> simp [Packed.push,full,Nat.mul_add] <;> omega

theorem Packed.push_mem (s : Packed) (g R d a : ℕ) :
    (s.push g R d).mem a=if a=s.addr then s.value*R+d else s.mem a := by
  unfold Packed.push; split <;> simp [Function.update_apply]

theorem Packed.one_word (s : Packed) (g R : ℕ) (xs : List ℕ) (hn : xs≠[])
    (fits : s.used+xs.length≤ g) :
    (xs.foldl (fun z d => z.push g R d) s).mem s.addr =
      xs.foldl (fun v d => v*R+d) s.value := by
  induction xs generalizing s with
  | nil => contradiction
  | cons d ds ih =>
    cases ds with
    | nil => simp [Packed.push_mem]
    | cons e es =>
      have more : s.used+1≠g := by simp only [List.length_cons] at fits; omega
      have addr : (s.push g R d).addr=s.addr := by simp [Packed.push,more]
      simp only [List.foldl_cons]
      rw [←addr]
      have eqn:=ih (s.push g R d) (by simp) (by simp only [Packed.push,if_neg more,List.length_cons]; simp only [List.length_cons] at fits; omega)
      simpa [Packed.push,more] using eqn

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem signed_zero {w : ℕ} (v : BitVec w) (hw : 0< w) (cap : 2*v.toNat<2^w) :
    (v-1#w).msb=decide (v.toNat=0) := by
  by_cases h : v.toNat=0
  · have ez : v=0 := BitVec.eq_of_toNat_eq (by simpa using h)
    simp [ez,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero h
    have ev : v=BitVec.ofNat w (k+1) := calc
      v = BitVec.ofNat w v.toNat := by rw [BitVec.ofNat_toNat]; simp
      _ = _ := congrArg (BitVec.ofNat w) ek
    have sub : v-1=BitVec.ofNat w k := by rw [ev,BitVec.ofNat_add]; simp
    change (v-1).msb=_
    rw [sub,decide_eq_false h]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^w)]
    omega

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow

theorem Packed.fold_position (s : Packed) (g R : ℕ) (xs : List ℕ)
    (hu : s.used< g) (hv : s.value< R^s.used) (bounds : ∀ x∈xs, x< R) :
    let t:=xs.foldl (fun st d => st.push g R d) s
    g*t.addr+t.used=g*s.addr+s.used+xs.length ∧ s.addr≤ t.addr ∧
      t.used< g ∧ t.value< R^t.used := by
  induction xs generalizing s with
  | nil => exact ⟨by simp,le_rfl,hu,hv⟩
  | cons x xs ih =>
    have v:=s.push_value hu hv (bounds x (by simp))
    have pos:=s.push_pos (R:=R) (d:=x) hu
    obtain ⟨e,l,u,val⟩:=ih (s.push g R x) v.2.1 v.2.2
      (fun a ha => bounds a (by simp [ha]))
    refine ⟨?_,pos.2.trans l,u,val⟩
    simp only [List.foldl_cons,List.length_cons]
    omega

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

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

theorem trained_scan_payload_initial {σ m : ℕ} (seed : Seeds σ m) (w j count tail : ℕ) (u v : Label) :
    let h:=countHashBits σ m j count
    let width:=levelBits σ m j
    let row:=levelSeed seed j ((count+2)*width)
    trainedScanPayload seed w j count tail u v=counterRecordPrefix h width count
      (counterRecordSeed (cap:=h) row) (fun _=> false) (fun k=>(packedLabelWord w σ m j u).toNat.testBit k.val)
      (fun k=>(packedLabelWord w σ m j v).toNat.testBit k.val) (0,alphaOf v) 0 ⟨count+1,by omega⟩
      ++ List.replicate (tail+2) false := by
  exact learned_callback_image_eq _ _ _ _ _

theorem trained_parent_area_cover (σ m n : ℕ) (B : List Level) (j : ℕ) :
    trainedPayloadStart σ m n B j+2*countHashBits σ m j (lvl B j).c≤ trainedHeapBits σ m n B (j+1) := by
  simp only [trainedPayloadStart,trainedHeapBits,startBit,Finset.sum_range_succ,countRecordBits,trainedCounts,countPayloadBits]
  omega

end ExactPatternStream.ImplementationProof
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

theorem count_record_heap_snoc (height : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) :
    countRecordHeap (height+1) counts payload =
      countRecordHeap height counts payload++(countHeader (counts height)++payload height) := by
  unfold countRecordHeap
  rw [List.range_succ,List.map_append,record_heap_append]
  simp [recordHeap]

theorem count_record_heap_promote {w : ℕ} (c d : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i))
    (old : HeaderImage c base 0 (countRecordHeap height counts payload))
    (appended : HeaderImage d base (startBit (countRecordBits σ m n counts) height)
      (countHeader (counts height)++payload height))
    (frame : ∀ i< startBit (countRecordBits σ m n counts) height,
      readBit d.mem base i=readBit c.mem base i) :
    HeaderImage d base 0 (countRecordHeap (height+1) counts payload) := by
  rw [count_record_heap_snoc]
  let pre := countRecordHeap height counts payload
  let extra := countHeader (counts height)++payload height
  have length : pre.length=startBit (countRecordBits σ m n counts) height :=
    count_record_heap_length σ m n height counts payload sizes
  intro i hi
  change i<(pre++extra).length at hi
  change readBit d.mem base (0+i)=(pre++extra)[i]?.getD false
  by_cases early : i< pre.length
  · rw [Nat.zero_add,frame i (length ▸ early),List.getElem?_append_left early]
    simpa only [Nat.zero_add] using old i early
  · have after : pre.length ≤ i := by omega
    have valid : i-pre.length< extra.length := by simp only [List.length_append] at hi; omega
    have h := appended (i-pre.length) valid
    rw [←length,Nat.add_sub_of_le after] at h
    rw [Nat.zero_add,List.getElem?_append_right after]
    exact h

end ExactPatternStream.PackedRAM
end

/- Stage.PromotionHeapImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM CounterProof HashProof

namespace PromotionHeapImage
variable {σ w : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {j : ℕ}
    {z d : Config w} {payload : ℕ → List Bool}

theorem initial
    (sizes : ∀ a< j+1,
      ((Function.update payload j (promotionInitialRow (w:=w) P T seed j)) a).length =
        countPayloadBits σ P.length T.length a (trainedCounts (seededBuild P T seed) a))
    (image : HeaderImage z (promotionHeapBase w σ P.length) 0
      (countRecordHeap (j+1) (trainedCounts (seededBuild P T seed))
        (Function.update payload j (promotionInitialRow (w:=w) P T seed j))))
    (zero : ∀ a, trainedHeapBits σ P.length T.length (seededBuild P T seed) (j+1)≤ a →
      readBit z.mem (promotionHeapBase w σ P.length) a = false) :
    PromotionHeapImage P T seed j z payload :=
  ⟨_,sizes,image,zero,fun _ _ _ => rfl⟩

theorem transport (h : PromotionHeapImage P T seed j z payload)
    (outside : ∀ a,
      (let B := seededBuild P T seed
       let off := trainedPayloadStart σ P.length T.length B j
       let cap := countHashBits σ P.length j (trainedCounts B j)
       a < off+cap ∨ off+2*cap ≤ a) →
        readBit d.mem (promotionHeapBase w σ P.length) a =
          readBit z.mem (promotionHeapBase w σ P.length) a) :
    PromotionHeapImage P T seed j d payload := by
  classical
  let m := P.length
  let n := T.length
  let B := seededBuild P T seed
  let counts := trainedCounts B
  let off := trainedPayloadStart σ m n B j
  let cap := countHashBits σ m j (counts j)
  let base := promotionHeapBase w σ m
  obtain ⟨row,sizes,image,zero,matchBits⟩ := h
  let old := Function.update payload j row
  have here : old j = row := Function.update_self ..
  have length : row.length = countPayloadBits σ m n j (counts j) := by
    simpa only [Function.update_self] using sizes j (Nat.lt_succ_self _)
  have room : 2*cap ≤ row.length := by
    rw [length]
    simp only [countPayloadBits]
    change 2*cap ≤ 2*cap + _ + _ + _ + _ + _
    omega
  let fresh := List.ofFn (fun k : Fin row.length => readBit d.mem base (off+k.val))
  have len : fresh.length = row.length := by simp [fresh]
  have freshImage : HeaderImage d base off fresh := by
    intro k hk
    have lt : k< row.length := len ▸ hk
    simp [fresh, List.getElem?_ofFn, lt]
  have data : Function.update old j fresh = Function.update payload j fresh := by
    funext a
    by_cases eq : a=j
    · subst a; simp
    · simp [old,Function.update_of_ne eq]
  have oldImage : HeaderImage z base off row := by
    have r := (count_record_heap_slices z base σ m n (j+1) counts old sizes image j (Nat.lt_succ_self _)).2
    rw [here] at r
    exact r
  have full := count_record_heap_writeback z d base σ m n (j+1) counts old sizes image j
    (Nat.lt_succ_self _) fresh (by rw [here,len]) freshImage (by
      intro a start ha
      change a < off ∨ off+fresh.length ≤ a at ha
      apply outside a
      rw [len] at ha
      change a < off+cap ∨ off+2*cap ≤ a
      omega)
  rw [data] at full
  refine ⟨fresh,?_,full,?_,?_⟩
  · intro a ha
    by_cases eq : a=j
    · subst a; simpa only [Function.update_self] using len.trans length
    · simpa only [Function.update_of_ne eq] using sizes a ha
  · intro a ha
    have bound : off+2*cap ≤ trainedHeapBits σ m n B (j+1) := trained_parent_area_cover σ m n B j
    exact (outside a (Or.inr (bound.trans ha))).trans (zero a ha)
  · intro k hk away
    have lt : k < row.length := len ▸ hk
    have frame := outside (off+k) (by
      change off+k < off+cap ∨ off+2*cap ≤ off+k
      change k< cap ∨ 2*cap≤ k at away
      omega)
    exact (freshImage k hk).symm.trans (frame.trans ((oldImage k lt).trans (matchBits k lt away)))

theorem frame (h : PromotionHeapImage P T seed j z payload)
    (same : ∀ a, promotionHeapBase w σ P.length ≤ a → d.mem a = z.mem a) :
    PromotionHeapImage P T seed j d payload := by
  apply h.transport
  intro a _
  unfold readBit
  rw [same _ (Nat.le_add_right ..)]

theorem frame512 (h : PromotionHeapImage P T seed j z payload)
    (same : ∀ a, 512 ≤ a → d.mem a = z.mem a) :
    PromotionHeapImage P T seed j d payload := by
  apply h.frame
  intro a ha
  have lower : 512 ≤ promotionHeapBase w σ P.length := (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  exact same a (lower.trans ha)

end PromotionHeapImage
end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

theorem projection_bank_budget (b q d : Nat) (hb : 4≤ b) (hq : 2*q≤ b) :
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤10*b*(d+1) := by
  have frame : 4*q+2≤3*b := by omega
  have pad : 4*q≤2*b := by omega
  calc
    _ ≤ d*(3*b)+2*b+(d+1)*(3*b) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left d frame) pad)
        (Nat.mul_le_mul_left (d+1) frame)
    _ ≤ _ := by
      rw [Nat.succ_mul d (3*b),Nat.mul_left_comm d 3 b,Nat.mul_add  (10*b) d 1,
        Nat.mul_one,Nat.mul_assoc 10 b d,Nat.mul_comm d b]
      omega

end ExactPatternStream.HashProof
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

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem eqWord_correct {w : ℕ} (x y : BitVec w) : eqWord x y=bitWord w (decide (x=y)) := by
  by_cases e : x=y
  · subst y; simp [eqWord,bitWord]
  · have nz : x ^^^ y ≠ 0#w := mt BitVec.xor_eq_zero_iff.mp e
    simp [eqWord,bitWord,BitVec.udiv_self,nz,e]

end ExactPatternStream.MachineProof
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

/- Stage.GridOrigin -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92GridOrigin_count_lt (c d : ℕ) : padCount c d < c+2 := by
  have h:=Int.emod_lt_of_pos (1-(d:ℤ)) (show (0:ℤ)< c+2 by omega)
  unfold padCount; omega

private theorem lemma92GridOrigin_increment (c j p : ℕ) (xs : List ℕ) (hs : xs.Pairwise (·<·)) :
    let s:=padShift c j p xs
    let t:=padShift c (j+1) p xs
    t ≤ s+(c+1) ∧ (s< t → ∃ a∈xs, a+c+1=j+1) := by
  dsimp only
  induction xs generalizing p with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hf,ho⟩:=List.pairwise_cons.mp hs
    by_cases h : x+c+1≤ j
    · simp only [padShift,if_pos h,if_pos (show x+c+1≤ j+1 by omega)]
      obtain ⟨hb,he⟩:=ih (x+c+1) ho
      constructor
      · omega
      · intro ht
        obtain ⟨a,ha,hj⟩:=he (by omega)
        exact ⟨a,List.mem_cons_of_mem x ha,hj⟩
    · by_cases e : x+c+1=j+1
      · have hz : padShift c (j+1) (x+c+1) xs=0 := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hxy := hf y (by simp)
            rw [padShift,if_neg (by omega)]
        simp only [padShift,if_neg h,if_pos e.le,hz,Nat.add_zero,Nat.zero_add]
        exact ⟨by have := lemma92GridOrigin_count_lt c (x-p); omega, fun _ => ⟨x,by simp,e⟩⟩
      · simp only [padShift,if_neg h,if_neg (show ¬x+c+1≤ j+1 by omega)]; simp

theorem rho_gap {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c k : ℕ) (hne : u≠v) :
    let r:=padRho S C u c v
    r (k+1)≤ r k+(c+2) ∧ (r k+1< r (k+1) → c+2∣r (k+1)) := by
  let U:=trigOcc S C u c v
  have hs : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  obtain ⟨hb,he⟩:=lemma92GridOrigin_increment c k 0 U hs
  constructor
  · change k+1+padShift c (k+1) 0 U≤(k+padShift c k 0 U)+(c+2)
    omega
  · intro hg
    change k+padShift c k 0 U+1< k+1+padShift c (k+1) 0 U at hg
    obtain ⟨a,ha,he'⟩:=he (by omega)
    have hdiv := (trigger_boundary S C u v z c a hne ha).1
    rwa [he'] at hdiv

theorem grid_origin (r : ℕ→ℕ) (g n b : ℕ) (hr : StrictMono r) (hz : r 0=0) (hg : 0< g)
    (hgap : ∀ k, r (k+1)≤ r k+g ∧ (r k+1< r (k+1) → g∣r (k+1)))
    (hd : g∣b) (hb : b< r n) : ∃ k< n, r k=b := by
  have hex : ∃ j, b< r j := ⟨n,hb⟩
  let j:=Nat.find hex
  have hj : b< r j := Nat.find_spec hex
  have hjn : j≤ n := Nat.find_min' hex hb
  have hjp : j≠0 := by rintro he; rw [he,hz] at hj; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hjp
  have hlo : r k≤ b := le_of_not_gt (Nat.find_min hex (show k< j by omega))
  refine ⟨k,by omega,?_⟩
  by_contra! hne
  have hlt : r k< b := by omega
  rw [hk] at hj
  change b< r (k+1) at hj
  obtain ⟨hwidth,hdiv⟩:=hgap k
  obtain ⟨v,hv⟩:=hdiv (by omega)
  obtain ⟨q,hq⟩:=hd
  have hprod : g*q< g*v := by omega
  have hqv : q< v := Nat.lt_of_mul_lt_mul_left hprod
  have hh:=Nat.mul_le_mul_left g (show q+1≤ v by omega)
  rw [Nat.mul_succ] at hh
  omega

theorem tree_at_boundary (S : List ParseTree) (C : List Bool) (u v : Label) (c i w b : ℕ)
    (hne : u≠v) (hd : c+2∣b) (hb : b<(paddedNodes S C i w u c v).length) :
    ∃ k< S.length, padRho (labels S) C u c v k=b ∧
      (paddedNodes S C i w u c v).getD b default=S.getD k default := by
  let r:=padRho (labels S) C u c v
  have hz : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  obtain ⟨k,hk,he⟩:=grid_origin r (c+2) S.length b (rho_strict ..) hz (by omega)
    (fun k => rho_gap (labels S) C u v (.marker i) c k hne) hd (by simpa [paddedNodes,expand,r] using hb)
  refine ⟨k,hk,he,?_⟩
  have ex:=expand_eq S r (.padding i w) (rho_strict ..) hk
  rw [he] at ex
  simpa [paddedNodes,r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (show b<(expand S r (.padding i w)).length from hb)] using ex

end ExactPatternStream.SoundProof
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

/- Stage.RawHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92RawHeads_head_forest {S : List ParseTree} {h : 0< S.length} (hh : RawHead S[0].leaves) :
    RawHead (leavesOf S) := by
  cases S with
  | nil => simp at h
  | cons t ts =>
    obtain ⟨a,ha⟩:=hh
    refine ⟨a,?_⟩
    change (t.leaves++leavesOf ts).head?=_
    simp [List.head?_append,show t.leaves.head?=some (.sym a) from ha]

private theorem lemma92RawHeads_head_slice (S : List ParseTree) {b e : ℕ} (hb : b< S.length) (he : b< e)
    (h : RawHead S[b].leaves) : RawHead (leavesOf (slice S b e)) := by
  have hpos : 0<(slice S b e).length := by simp [slice]; omega
  apply lemma92RawHeads_head_forest (h:=hpos)
  simpa only [slice,List.getElem_take,List.getElem_drop,Nat.add_zero] using h

private theorem lemma92RawHeads_good_grid (S : List ParseTree) (C : List Bool) (u v : Label) (c i w skip j : ℕ)
    (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) (hb : skip≤ j)
    (hj : j*(c+2)<(paddedNodes S C i w u c v).length) :
    RawHead ((paddedNodes S C i w u c v)[j*(c+2)]).leaves := by
  obtain ⟨k,hk,he,ht⟩:=tree_at_boundary S C u v c i w (j*(c+2)) hne (dvd_mul_left ..) hj
  have hsame : (paddedNodes S C i w u c v)[j*(c+2)]=S[k] := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using ht
  rw [hsame]
  apply hs k hk
  by_contra! hlt
  have hzero : k=0 := by omega
  subst k
  have h0 : padRho (labels S) C u c v 0=0 := by
    unfold padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  rw [h0] at he
  have hjp : 0< j := by omega
  have hz:=Nat.mul_pos hjp (show 0< c+2 by omega)
  omega

theorem raw_group (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w skip : ℕ) (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) :
    let G:=padGroup F i w u c v S C
    RawNodes skip G.2.2.2.2.1 ∧
      (skip≤ G.2.2.2.2.1.length → G.2.2.2.2.2.2≠[] → RawHead (leavesOf G.2.2.2.2.2.2)) := by
  let g:=c+2
  let H:=paddedNodes S C i w u c v
  let Z:=payload S C i w u c v
  let f:=parentNode F i u v c
  let q:=Z.length/g
  have hg : 0< g := by dsimp [g]; omega
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  have hlen : Z.length=H.length := (payload_spec S C i w u c v hne).2.1
  have maps (a b : ℕ) : (slice Z a b).map Prod.snd=slice H a b := by simp [←hz,slice]
  constructor
  · intro j hj hsj
    change j<(chunks f Z g).length at hj
    have hjq : j< q := by simpa [chunks,q] using hj
    have hbound := (Nat.mul_le_mul_right g (show j+1≤ q by omega)).trans (Nat.div_mul_le_self Z.length g)
    have hjh : j*g< H.length := by rw [Nat.add_mul,one_mul] at hbound; omega
    have hhead:=lemma92RawHeads_good_grid S C u v c i w skip j hne hs hskip hsj hjh
    have hcur:=lemma92RawHeads_head_slice H hjh (show j*g<(j+1)*g by rw [Nat.add_mul,one_mul]; omega) hhead
    change RawHead ((chunks f Z g)[j]).leaves
    simpa [chunks,f,parent_leaves,maps] using hcur
  · intro hsq hR
    change skip≤(chunks f Z g).length at hsq
    have hskipq : skip≤ q := by simpa [chunks,q] using hsq
    change (slice Z (q*g) Z.length).map Prod.snd≠[] at hR
    have hbound : q*g< Z.length := by
      by_contra! bad
      simp [slice,List.drop_eq_nil_of_le bad] at hR
    have hjh : q*g< H.length := hbound.trans_eq hlen
    have hhead := lemma92RawHeads_good_grid S C u v c i w skip q hne hs hskip hskipq hjh
    change RawHead (leavesOf ((slice Z (q*g) Z.length).map Prod.snd))
    rw [maps]
    exact lemma92RawHeads_head_slice H hjh hbound hhead

end ExactPatternStream.SoundProof
end

/- Stage.ReachableHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92ReachableHeads_all_heads (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hp : RawNodes 1 P) (ht : RawNodes 0 T) (hs : leavesOf sP≠[] → RawHead (leavesOf sP)) :
    ∀ L∈buildFrom F fuel i w P A T C RP RT sP sT, HeadInvariant L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hstop
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h
      rcases List.mem_cons.mp h with rfl|hnext
      · exact ⟨hp,ht,hs⟩
      · let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let G:=padGroup F i w u c v P A
        let R:=G.2.2.2.2.2.2
        obtain ⟨hne,hg,hstart,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hstop
        obtain ⟨hpa,hra⟩:=raw_group F P A u v c i w 1 hne hp le_rfl
        have hta := (raw_group F T C u v c i w 0 hne ht (by decide)).1
        have hq : 1≤ G.2.2.2.2.1.length := by
          let Z:=payload P A i w u c v
          change 1≤(chunks (parentNode F i u v c) Z (c+2)).length
          simp only [chunks,List.length_map,List.length_range]
          have hlen : Z.length=padRho (labels P) A u c v P.length := by
            simpa [Z,paddedNodes,expand] using (payload_spec P A i w u c v hne).2.1
          have hval := (rho_strict (labels P) A u c v).monotone hg
          change padRho (labels P) A u c v (c+2)=c+2 at hstart
          rw [hstart,←hlen] at hval
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hval)
        have htail : leavesOf (R++sP)≠[] → RawHead (leavesOf (R++sP)) := by
          rw [leaves_append]
          by_cases hnil : R=[]
          · simpa [hnil,leavesOf] using hs
          · obtain ⟨a,ha⟩:=hra hq hnil
            exact fun _ => ⟨a,by simp only [List.head?_append]; change ((leavesOf R).head?.or _)=_; rw [ha]; rfl⟩
        exact ih _ _ _ _ _ _ _ _ _ _ hzero hone hpa hta htail L hnext

theorem reachable_heads (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    HeadInvariant (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j∈B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  apply lemma92ReachableHeads_all_heads F _ _ _ _ _ _ _ _ _ _ _ rfl (by simp [List.getD]) _ _ _ _ hmem
  · intro z hz hpos
    cases z with
    | zero => omega
    | succ z => exact ⟨P[z]'(by simpa using hz), by simp [ParseTree.leaves]⟩
  · intro z hz _; exact ⟨T[z]'(by simpa using hz),by simp [ParseTree.leaves]⟩
  · simp [leavesOf]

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

/- Stage.CounterMergeRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92CounterMergeRAM_merge_start {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (u v : ℕ×ℕ) (k : ℕ) (h1 : (c.mem 1).toNat=u.1) (h2 : (c.mem 2).toNat=u.2)
    (h3 : (c.mem 3).toNat=v.1) (h4 : (c.mem 4).toNat=v.2) (hk : (c.mem 5).toNat=k)
    (hkcap : k+1<2^w) (hcap : val u + val v<2^w) :
    lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c 6) k (val u+val v) 0 := by
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1<2^w by omega)
  have hu : val u<2^w := by omega
  have hv : val v<2^w := by omega
  have hvalue : ((c.mem 1 <<< (c.mem 2).toNat)+(c.mem 3 <<< (c.mem 4).toNat)).toNat =
      val u+val v := by
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,h1,h2,h3,h4,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    change ((val u % 2^w) + (val v % 2^w)) % 2^w = _
    rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hcap]
  constructor <;> simp [run,Function.iterate_succ_apply',step,mergeCounterCode,pc,Config.assign,
    Function.update,BitVec.toNat_add,hk,Nat.mod_eq_of_lt hkcap,hvalue]

private theorem lemma92CounterMergeRAM_half_test {w : ℕ} (x : BitVec w) (r : ℕ) (hr : 0< r) (hw : 0< w) :
    ((x >>> r)-1).msb = decide (x.toNat/2^r=0) := by
  let q := x.toNat/2^r
  have hq : q<2^w := (Nat.div_le_self _ _).trans_lt x.isLt
  have eq : x>>> r=BitVec.ofNat w q := by
    apply BitVec.eq_of_toNat_eq
    simp [q,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hq]
  rw [eq]
  change _=decide (q=0)
  by_cases hz : q=0
  · simp [hz,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · rw [decide_eq_false hz]
    have hone : 1<2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
    change (BitVec.ofNat w q-BitVec.ofNat w 1).msb=false
    rw [BitVec.ofNat_sub_ofNat_of_le q 1 hone (Nat.pos_of_ne_zero hz)]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have two : 2≤2^r := by simpa using Nat.pow_le_pow_right (by decide : 1≤2) hr
    have lim : 2*q≤ x.toNat :=
      (Nat.mul_le_mul_right q two).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q-1<2^w by omega)]
    have := x.isLt; omega

private theorem lemma92CounterMergeRAM_merge_test {w : ℕ} {k x a : ℕ} {c : Config w}
    (s : lemma92CounterMergeRAM_MergeLoop c k x a) (hw : 0< w) :
    ((c.mem 8 >>> (c.mem 7).toNat)-c.mem 6).msb = decide (x/2^(a+(k+1))=0) := by
  rw [s.unit,s.threshold,lemma92CounterMergeRAM_half_test _ _ (by omega) hw,s.mantissa,Nat.div_div_eq_div_mul,← pow_add]

private theorem lemma92CounterMergeRAM_merge_more {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) {k x a : ℕ}
    (h : lemma92CounterMergeRAM_MergeLoop c k x a) (ht : x/2^(a+(k+1))≠0) (hi : a+1<2^w) :
    lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c 6) k x (a+1) := by
  have hw : 0< w := by cases w <;> simp_all
  have test := lemma92CounterMergeRAM_merge_test h hw
  rw [decide_eq_false ht] at test
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1<2^w by omega)
  have half : (c.mem 8 >>> (c.mem 6).toNat).toNat=x/2^(a+1) := by
    rw [h.unit,one,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h.mantissa,
      Nat.div_div_eq_div_mul,← pow_add]
  have inc : (c.mem 9+c.mem 6).toNat=a+1 := by
    rw [BitVec.toNat_add,h.exponent,h.unit,one,Nat.mod_eq_of_lt hi]
  let d := run mergeCounterCode ω c 3
  have at9 : d.pc=9 := by
    simp [d,run,Function.iterate_succ_apply',step,mergeCounterCode,h.pc,Config.assign,Function.update,test]
  have cell (i : ℕ) (hn : i≠10) : d.mem i=c.mem i := by
    simp [d,run,Function.iterate_succ_apply',step,mergeCounterCode,h.pc,Config.assign,Function.update,test,hn]
  change lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c (3+3)) _ _ _
  rw [run_add]
  change lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω d 3) _ _ _
  constructor <;> simp [run,Function.iterate_succ_apply',step,mergeCounterCode,at9,
    Config.assign,Function.update,cell 6 (by decide),cell 7 (by decide),cell 8 (by decide),cell 9 (by decide)]
  all_goals first | exact h.unit | exact h.threshold | exact half | exact inc

private theorem lemma92CounterMergeRAM_merge_done {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) {k x a : ℕ}
    (h : lemma92CounterMergeRAM_MergeLoop c k x a) (hw : 0< w) (ht : x/2^(a+(k+1))=0) :
    let d:=run mergeCounterCode ω c 3
    d.pc=12 ∧ (d.mem 8).toNat=x/2^a ∧ (d.mem 9).toNat=a := by
  have test := lemma92CounterMergeRAM_merge_test h hw
  rw [decide_eq_true ht] at test
  simp [run,Function.iterate_succ_apply',step,mergeCounterCode,h.pc,Config.assign,
    Function.update,test,h.mantissa,h.exponent]

theorem merge_counter_result {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (u v : ℕ×ℕ) (k n : ℕ) (h1 : (c.mem 1).toNat=u.1) (h2 : (c.mem 2).toNat=u.2)
    (h3 : (c.mem 3).toNat=v.1) (h4 : (c.mem 4).toNat=v.2) (hk : (c.mem 5).toNat=k)
    (hkcap : k+1<2^w) (hncap : n<2^w) (hsum : val u+val v≤ n) :
    let x := val u+val v
    let t := 9+6*(Nat.log 2 x-k)
    let d := run mergeCounterCode ω c t
    d.pc=12 ∧ ((d.mem 8).toNat,(d.mem 9).toNat)=roundK k x := by
  let x := val u+val v
  let r := Nat.log 2 x-k
  have cap : x<2^w := hsum.trans_lt hncap
  have hw : 0< w := by cases w <;> simp_all
  have lo : r≤ x := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have invariant (a : ℕ) (ha : a≤ r) : lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c (6+6*a)) k x a := by
    induction a with
    | zero => simpa using lemma92CounterMergeRAM_merge_start ω c pc u v k h1 h2 h3 h4 hk hkcap cap
    | succ a ih =>
      have hlog : a+(k+1)≤ Nat.log 2 x := by dsimp [r] at ha; omega
      have hn0 : x≠0 := by intro he; simp [he] at hlog
      have power := (Nat.le_log_iff_pow_le (by decide : 1<2) hn0).mp hlog
      have nz : x/2^(a+(k+1))≠0 := Nat.ne_of_gt (Nat.div_pos power (by positivity))
      rw [show 6+6*(a+1)=6+6*a+6 by omega,run_add]
      exact lemma92CounterMergeRAM_merge_more ω _ (ih (by omega)) nz (by omega)
  have endPow : x<2^(r+(k+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) x).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega))
  have endState := lemma92CounterMergeRAM_merge_done ω _ (invariant r le_rfl) hw (Nat.div_eq_of_lt endPow)
  change (run mergeCounterCode ω c (9+6*r)).pc=12 ∧ _
  rw [show 9+6*r=(6+6*r)+3 by omega, run_add]
  refine ⟨endState.1,?_⟩
  have rounded : roundK k x=(x/2^r,r) := by by_cases hz:x=0 <;> simp [roundK,hz,r]
  change _=roundK k x
  rw [rounded,endState.2.1,endState.2.2]

theorem merge_counter_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run mergeCounterCode ω c t).written ⊆ c.written∪{6,7,8,9,10} := by
  apply run_within
  · intro I hi
    simp only [mergeCounterCode,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
  · exact Finset.subset_union_left

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterMergeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem merge_counter_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run mergeCounterCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉({6,7,8,9,10} : Finset ℕ),d.mem a=c.mem a) ∧
    (c.mem 6=1 → d.mem 6=1) := by
  have once (z : Config w) :
      let d := step mergeCounterCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ a∉({6,7,8,9,10} : Finset ℕ),d.mem a=z.mem a) ∧
      (z.mem 6=1 → d.mem 6=1) := by
    cases f : mergeCounterCode[z.pc]? with
    | none => simp [step,f]
    | some I =>
      have found := List.mem_of_getElem? f
      simp only [mergeCounterCode,List.mem_cons,List.not_mem_nil,or_false] at found
      have apart (a : ℕ) (out : a∉({6,7,8,9,10} : Finset ℕ)) :
          a≠6 ∧ a≠7 ∧ a≠8 ∧ a≠9 ∧ a≠10 := by simpa using out
      rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
        | refine ⟨by simp [step,f,Config.assign],by simp [step,f,Config.assign],
            by simp [step,f,Config.assign],?_,?_⟩
          · intro a ha
            obtain ⟨h6,h7,h8,h9,h10⟩ := apart a ha
            simp [step,f,Config.assign,Function.update_of_ne,h6,h7,h8,h9,h10]
          · intro one
            simp [step,f,Config.assign,one]
        | simp only [step,f]
          split <;> exact ⟨rfl,rfl,rfl,fun _ _=> rfl,id⟩
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl,id⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,keep,one⟩ := once (run mergeCounterCode ω c t)
    exact ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(keep a ha).trans (ih.2.2.2.1 a ha),
      fun initial=> one (ih.2.2.2.2 initial)⟩

theorem merge_counter_unit {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0) (t : ℕ) :
    (run mergeCounterCode ω c (t+1)).mem 6=1 := by
  rw [run_succ_first]
  apply (merge_counter_frame ω (step mergeCounterCode ω c) t).2.2.2.2
  simp [step,mergeCounterCode,pc,Config.assign]

end ExactPatternStream.ImplementationProof
end

/- Stage.InlineCounterMergeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem inline_counter_merge_framed {Q : Program} {w entry : ℕ}
    (code : AtBoundary Q mergeCounterCode entry 12)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (u v : ℕ×ℕ) (k n : ℕ)
    (u1 : (c.mem 1).toNat=u.1) (u2 : (c.mem 2).toNat=u.2)
    (v1 : (c.mem 3).toNat=v.1) (v2 : (c.mem 4).toNat=v.2)
    (precision : (c.mem 5).toNat=k) (kFit : k+1<2^w) (nFit : n<2^w)
    (sum : val u+val v≤ n) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+12 ∧ ((d.mem 8).toNat,(d.mem 9).toNat)=roundK k (val u+val v) ∧
      d.mem 6=1 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉({6,7,8,9,10} : Finset ℕ),d.mem a=c.mem a) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪{6,7,8,9,10} := by
  let start : Config w := {c with pc:=0}
  let steps := 9+6*(Nat.log 2 (val u+val v)-k)
  let z := run mergeCounterCode ω start steps
  obtain ⟨exit,result⟩ := merge_counter_result ω start rfl u v k n
    u1 u2 v1 v2 precision kFit nFit sum
  have lift : atBase entry start=c := by cases c; simp_all [atBase,start]
  obtain ⟨t,_,same,prefixEq⟩ := inline_to_end
    (show AtBoundary Q mergeCounterCode entry mergeCounterCode.length from code)
    ω start z steps rfl exit
  rw [lift] at same prefixEq
  obtain ⟨input,output,coin,frame,_⟩ := merge_counter_frame ω start steps
  have unit : z.mem 6=1 := by
    change (run mergeCounterCode ω start steps).mem 6=1
    rw [show steps=(steps-1)+1 by dsimp [steps]; omega]
    exact merge_counter_unit ω start rfl _
  refine ⟨t,?_⟩
  dsimp only
  rw [same]
  refine ⟨congrArg (entry+·) exit,result,unit,input,output,coin,frame,?_⟩
  intro s hs
  rw [prefixEq s hs]
  exact merge_counter_space ω start s

end ExactPatternStream.ImplementationProof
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

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

private theorem lemma92ClogRAM_pow_clog_cap {x : ℕ} (hx : 0< x) : 2^Nat.clog 2 x≤2*x := by
  cases e : Nat.clog 2 x with
  | zero => simp; omega
  | succ j =>
    have h : j< Nat.clog 2 x := by omega
    have hh:=Nat.pow_lt_of_lt_clog h
    rw [pow_succ]; omega

private theorem lemma92ClogRAM_clog_loop {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) (j : ℕ) (hj : j≤ Nat.clog 2 x) :
    lemma92ClogRAM_ClogLoop (run clogCode ω c (3+5*j)) x j := by
  induction j with
  | zero => simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc,input]
  | succ j ih =>
    let q:=run clogCode ω c (3+5*j)
    obtain ⟨pc',num,unit,pow,cnt⟩ := ih (by omega)
    change q.pc=3 at pc'
    change (q.mem 0).toNat=x at num
    change q.mem 1=1 at unit
    change q.mem 2=BitVec.ofNat w (2^j) at pow
    change q.mem 3=BitVec.ofNat w j at cnt
    have small : 2^j< x := Nat.pow_lt_of_lt_clog (by omega : j< Nat.clog 2 x)
    have value : (q.mem 2).toNat=2^j := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sign : (q.mem 2-q.mem 0).msb=true := by
      rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_true small]
    have plus : q.mem 2+q.mem 2=BitVec.ofNat w (2^(j+1)) := by
      rw [pow,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have next : q.mem 3+q.mem 1=BitVec.ofNat w (j+1) := by
      rw [cnt,unit,BitVec.ofNat_add]; rfl
    rw [unit] at next
    rw [show 3+5*(j+1)=(3+5*j)+5 by omega,run_add]
    change lemma92ClogRAM_ClogLoop (run clogCode ω q 5) x (j+1)
    simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign,num,plus,unit]
    exact next

theorem clog_machine {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) :
    let k:=Nat.clog 2 x
    let d:=run clogCode ω c (3+5*k+3)
    d.pc=9 ∧ d.mem 2=BitVec.ofNat w (2^k) ∧ d.mem 3=BitVec.ofNat w k := by
  let k:=Nat.clog 2 x
  let q:=run clogCode ω c (3+5*k)
  obtain ⟨pc',num,unit,pow,cnt⟩:=lemma92ClogRAM_clog_loop ω c pc input hx cap k le_rfl
  change q.pc=3 at pc'
  change (q.mem 0).toNat=x at num
  change q.mem 2=BitVec.ofNat w (2^k) at pow
  change q.mem 3=BitVec.ofNat w k at cnt
  have lim : 2^k≤2*x := lemma92ClogRAM_pow_clog_cap hx
  have reached : x≤2^k := Nat.le_pow_clog (by decide) x
  have value : (q.mem 2).toNat=2^k := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sign : (q.mem 2-q.mem 0).msb=false := by
    rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_false reached.not_gt]
  dsimp only
  rw [run_add]
  change (run clogCode ω q 3).pc=9 ∧ (run clogCode ω q 3).mem 2=_ ∧ (run clogCode ω q 3).mem 3=_
  simp [run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign]
  exact ⟨by simpa [k] using pow,cnt⟩

theorem clog_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run clogCode ω c t).written⊆c.written∪Finset.range 5 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

end ExactPatternStream.MachineProof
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

/- Stage.WriteFootprintFrame -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

private theorem lemma92WriteFootprintFrame_step_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) :
    step Q ω (withPriorWrites cells c) = withPriorWrites cells (step Q ω c) := by
  cases f : Q[c.pc]? with
  | none => simp [withPriorWrites,step,f]
  | some i =>
    cases i with
    | bltz i l =>
      by_cases test : (c.mem i).msb=true <;> simp [step,withPriorWrites,f,test]
    | read i =>
      cases h : c.input <;> simp [step,withPriorWrites,f,h,Config.assign,Finset.insert_union]
    | _ => simp [withPriorWrites,step,f,Config.assign,Finset.insert_union]

theorem run_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) (t : ℕ) :
    run Q ω (withPriorWrites cells c) t = withPriorWrites cells (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,run_succ,ih,lemma92WriteFootprintFrame_step_prior]

private theorem lemma92WriteFootprintFrame_step_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (i : ℕ) (away : i ∉ (step Q ω c).written) :
    (step Q ω c).mem i = c.mem i := by
  cases f : Q[c.pc]? with
  | none => simp [step,f]
  | some instr =>
    cases instr with
    | bltz k l => by_cases test : (c.mem k).msb=true <;> simp [step,f,test]
    | read k =>
      cases inp : c.input <;> simp [step,f,Config.assign,inp] at away ⊢
      exact Function.update_of_ne away.1 _ _
    | _ =>
      simp [step,f,Config.assign] at away ⊢
      all_goals exact Function.update_of_ne away.1 _ _

theorem run_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (t i : ℕ) (away : i ∉ (run Q ω c t).written) :
    (run Q ω c t).mem i = c.mem i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at away ⊢
    exact (lemma92WriteFootprintFrame_step_mem_of_unwritten Q ω _ _ away).trans
      (ih (fun h => away (step_written_mono Q ω _ h)))

end ExactPatternStream.PackedRAM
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

/- Stage.StackLabelDecode -/
section
namespace ExactPatternStream.MachineProof
open SoundProof DynBrooks

theorem label_append_value (xs ys : List Bool) :
    (BitVec.ofBoolListBE (xs++ys)).toNat =
      (BitVec.ofBoolListBE xs).toNat * 2^ys.length + (BitVec.ofBoolListBE ys).toNat := by
  induction xs with
  | nil => simp [BitVec.ofBoolListBE]
  | cons x xs ih =>
    simp only [List.cons_append,BitVec.ofBoolListBE,BitVec.toNat_cons',Nat.shiftLeft_eq,
      List.length_append,Nat.pow_add,Nat.add_mul,ih,Nat.mul_assoc,Nat.add_assoc]

theorem label_zero_suffix (d : ℕ) :
    (BitVec.ofBoolListBE (List.replicate d false)).toNat=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,BitVec.ofBoolListBE,BitVec.toNat_cons',ih]

private theorem lemma92StackLabelDecode_two_counter_fields {high M E m e flag : ℕ}
    (hm : m< M) (he : e< E) (hf : flag<2) :
    ((((high*M+m)*E+e)*2+flag)/2/E)%M=m ∧
    ((((high*M+m)*E+e)*2+flag)/2)%E=e := by
  have drop : (((high*M+m)*E+e)*2+flag)/2=(high*M+m)*E+e := by omega
  rw [drop,Nat.add_comm ((high*M+m)*E) e,Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt he,Nat.zero_add,Nat.add_comm (high*M) m,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt he]
  trivial

theorem positive_label_value {σ m : ℕ} (i : ℕ) (y : List Bool) (z : ℕ×ℕ) (a : Bool)
    (hm : z.1<2^(kCnt σ m+1)) (he : z.2<2^expBits σ m) :
    (BitVec.ofBoolListBE (codeLabel σ m (i+1) (.node y z a))).toNat =
      (((BitVec.ofBoolListBE y).toNat*2^(kCnt σ m+1)+z.1)*2^expBits σ m+z.2)*2+a.toNat := by
  have mv : (BitVec.ofBoolListBE (natBits (kCnt σ m+1) z.1)).toNat=z.1 :=
    PackedRAM.decode_reversed_test_bits hm
  have ev : (BitVec.ofBoolListBE (natBits (expBits σ m) z.2)).toNat=z.2 :=
    PackedRAM.decode_reversed_test_bits he
  have spec : codeLabel σ m (i+1) (.node y z a) =
      false :: (((y++natBits (kCnt σ m+1) z.1)++natBits (expBits σ m) z.2)++[a]) := by
    simp [codeLabel,codeCnt,List.append_assoc]
  rw [spec]
  simp only [BitVec.ofBoolListBE,BitVec.toNat_cons',Bool.toNat_false,Nat.zero_shiftLeft,Nat.zero_add]
  rw [label_append_value,label_append_value,label_append_value,mv,ev]
  simp [natBits,BitVec.ofBoolListBE]

theorem packed_positive_counter {w σ m i : ℕ} {x : Label}
    (legal : Coded σ m (i+1) x) (fit : levelBits σ m (i+1) ≤ w) :
    let v := (packedLabelWord w σ m (i+1) x).toNat
    let E := 2^expBits σ m
    let M := 2^(kCnt σ m+1)
    (v/2/E)%M=(cntOf σ m x).1 ∧ (v/2)%E=(cntOf σ m x).2 := by
  dsimp only
  rw [packedLabelWord,BitVec.toNat_setWidth_of_le ((code_width legal).trans_le fit)]
  cases legal with
  | @node _ y z a hy hm he =>
    rw [positive_label_value i y z a hm he]
    exact lemma92StackLabelDecode_two_counter_fields hm he (by cases a <;> decide)
  | marker =>
    let h := hashB σ m
    let M := 2^(kCnt σ m+1)
    let E := 2^expBits σ m
    have value : (BitVec.ofBoolListBE (codeLabel σ m (i+1) (.marker (i+1)))).toNat =
        ((2^h*M+0)*E+0)*2+0 := by
      simp [codeLabel,bCnt,BitVec.ofBoolListBE,BitVec.toNat_cons',Nat.shiftLeft_eq,label_zero_suffix,
        Nat.pow_add,h,M,E,Nat.mul_assoc]
    rw [value]
    exact lemma92StackLabelDecode_two_counter_fields (high:=2^h) (M:=M) (E:=E) (m:=0) (e:=0) (flag:=0)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by decide)

end ExactPatternStream.MachineProof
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

/- Stage.TriggerWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem wt_add (L R : List Leaf) : wt (L++R)=wt L+wt R := by simp [wt]

theorem forest_append (S T : List ParseTree) : forestWeight (S++T)=forestWeight S+forestWeight T := by
  rw [forestWeight,leaves_append,wt_add]; rfl

end ExactPatternStream.SoundProof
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

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem erase_group (F : GroupHash) (S RP : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) :
    let G:=padGroup F i w u c v S C
    erase (leavesOf (G.2.2.2.2.1 ++ (G.2.2.2.2.2.2++RP))) .hash=erase (leavesOf (S++RP)) .hash := by
  let Z:=payload S C i w u c v
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  have he:=erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
  have hh : (expand S r (.padding i w)).length=r S.length := by simp [expand]
  rw [←hh,List.take_length,List.take_length] at he
  have hc:=covered_leaves F i u v c Z
  rw [hz] at hc
  dsimp only
  rw [leaves_append,leaves_append,←List.append_assoc]
  change erase ((leavesOf (chunks _ Z _)++leavesOf (tailNodes Z _))++leavesOf RP) .hash=_
  change leavesOf (chunks (parentNode F i u v c) Z (c+2))++leavesOf (tailNodes Z (c+2))=leavesOf H at hc
  rw [hc,leaves_append]
  change erase ((leavesOf (expand S r (.padding i w)))++leavesOf RP) .hash=_
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (leavesOf RP) .hash) he

private theorem lemma92FirstAndErasure_fixed_before (r : ℕ→ℕ) (hr : StrictMono r) {k g : ℕ} (hf : r g=g) (hk : k≤ g) :
    r k=k := by
  have h:=hr.add_le_nat (g-k) k
  rw [Nat.sub_add_cancel hk,hf] at h
  have hlow : k≤ r k := hr.le_apply
  omega

theorem first_payload (F : GroupHash) (S : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) (hg : c+2≤ S.length) (hf : padRho (labels S) C u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S C
    G.2.2.2.2.1.head?.map ParseTree.leaves=some (leavesOf (S.take (c+2))) := by
  let g:=c+2
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let r:=padRho (labels S) C u c v
  change g≤ S.length at hg
  have hr : StrictMono r := rho_strict ..
  have hH : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hf
  have hmax := hr.monotone hg
  rw [hf,←hH] at hmax
  have hzg : g≤ Z.length := by simpa [←hz] using hmax
  have qpos : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hzg)
  have inherit : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hmax,Nat.min_eq_left hg])
    intro k hk _
    have hkg : k< g := (List.length_take_le ..).trans_lt' hk
    have hks : k< S.length := hkg.trans_le hg
    have hkh : k< H.length := hkg.trans_le hmax
    have e:=expand_eq S r (.padding i w) hr hks
    rw [lemma92FirstAndErasure_fixed_before r hr hf hkg.le] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hks,List.getElem?_eq_getElem hkh] using e
  have hmap : (Z.take g).map Prod.snd=S.take g := by rw [List.map_take,hz,inherit]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.leaves)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using qpos),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero,parent_leaves,hmap]
  rfl

private theorem lemma92FirstAndErasure_prior_cons (L : Level) (B : List Level) (j : ℕ) :
    priorTriggers (L::B) (j+1)=L.V'++priorTriggers B j := by
  simp [priorTriggers,List.range_succ_eq_map,List.flatMap_map,Function.comp_def,lvl,List.getD]

private theorem lemma92FirstAndErasure_now {S V RP RT : List ParseTree} {A : List Bool} (L : Level) (B : List Level)
    (hp : L.P=S) (ht : L.T=V) (ha : L.AP=A) (hrp : L.stackP=RP) (hrt : L.stackT=RT)
    {guard : List Leaf} (hguard : S.head?.map ParseTree.leaves=some guard) (hactive : A.getD 1 false=true) :
    History (L::B) 0 guard (erase (leavesOf (S++RP)) .hash) (erase (leavesOf (V++RT)) .hash) := by
  constructor
  · simpa [priorTriggers,lvl,List.getD,hp] using hguard
  · change erase (leavesOf (L.P++L.stackP)) .hash=_; rw [hp,hrp]
  · change erase (leavesOf (L.T++L.stackT)) .hash=_; rw [ht,hrt]
  · exact ha ▸ hactive

private theorem lemma92FirstAndErasure_all_history (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (guard : List Leaf) (hguard : P.head?.map ParseTree.leaves=some guard)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< B.length, History B j guard (erase (leavesOf (P++sP)) .hash) (erase (leavesOf (T++sT)) .hash) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT guard with
  | zero =>
    intro j hj; have : j=0 := by simpa [buildFrom] using hj
    subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · obtain ⟨hne,hg,hfirst,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero => exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
      | succ j =>
        let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let g:=c+2
        have e:=first_payload F P A i w c u v hne hg hfirst
        have head : leavesOf (P.take g)=guard++leavesOf (slice P 1 g) := by
          rw [prefix_split P 1 g (by dsimp [g]; omega),leaves_append]
          congr 1
          cases P with
          | nil => simp at hguard
          | cons p ps => simpa [leavesOf] using hguard
        rw [head] at e
        obtain ⟨hb,hp,ht,ha⟩:=ih _ _ _ _ _ _ _ _ _ _ _ e hzero hone j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨?_,?_,?_,ha⟩
        · rw [lemma92FirstAndErasure_prior_cons,←List.append_assoc]; exact hb
        · exact hp.trans (erase_group F P sP A i w c u v hne)
        · exact ht.trans (erase_group F T sT C i w c u v hne)

theorem hierarchy_structure (F : GroupHash) (P T : List ℕ) (_hm : 1≤ P.length)
    (_hmn : P.length≤ T.length) (_hn : T.length≤2*P.length) :
    let B := build F P T
    ∀ i≤ topIndex B,
      let L := lvl B i
      L.P.head?.map ParseTree.leaves = some (Leaf.guard :: (List.range i).flatMap fun j => (lvl B j).V') ∧
        (erase L.Pbar Leaf.hash = (lvl B 0).Pbar ∧ erase L.Tbar Leaf.hash = (lvl B 0).Tbar) ∧
        (1< L.P.length → L.AP.getD 1 false=true) ∧
        ((∀ t∈L.P.drop 1, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
          ∀ t∈L.T, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
        (leavesOf L.stackP).length< L.w ∧ (leavesOf L.stackT).length< L.w := by
  dsimp only
  intro j hj
  let B:=build F P T
  let L:=lvl B j
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have baseTxt (S : List ℕ) : leavesOf (S.map (fun a => ParseTree.base (.sym a) true))=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,ParseTree.leaves] using ih
  have clear (S : List ℕ) : erase (S.map Leaf.sym) .hash=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [erase] using ih
  have hbase : (lvl B 0).Pbar=Leaf.guard :: P.map Leaf.sym ∧ (lvl B 0).Tbar=T.map Leaf.sym := by
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> constructor <;>
      change leavesOf (_++[])=_ <;> simp only [List.append_nil] <;>
      first | apply baseTxt | exact congrArg (Leaf.guard :: ·) (baseTxt P)
  have hs:=lemma92FirstAndErasure_all_history F (P.length+2) 0 1 _ _ _ _ [] [] [] [] [Leaf.guard] rfl rfl (by simp [List.getD]) j hj'
  obtain ⟨hp,hpe,hte,ha⟩:=hs
  obtain ⟨headsP,headsT,_⟩:=reachable_heads F P T j hj
  obtain ⟨widthP,widthT⟩:=reachable_shape F P T j hj
  refine ⟨hp,⟨?_,?_⟩,(fun _ => ha),⟨?_,?_⟩,widthP.remainder,widthT.remainder⟩
  · refine hpe.trans (Eq.trans ?_ hbase.1.symm)
    simp only [List.append_nil]
    change erase (Leaf.guard::leavesOf (P.map (fun a => ParseTree.base (.sym a) true))) .hash=Leaf.guard :: P.map Leaf.sym
    rw [baseTxt]; simp [erase,show (P.map Leaf.sym).filter (·≠Leaf.hash)=P.map Leaf.sym from clear P]
  · refine hte.trans (Eq.trans ?_ hbase.2.symm)
    simp only [List.append_nil,baseTxt,clear]
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    simp only [List.getElem_drop] at eqn
    exact eqn ▸ headsP (1+k) (by simp only [List.length_drop] at hk; omega) (by omega)
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    exact eqn ▸ headsT k hk (Nat.zero_le _)

end ExactPatternStream.SoundProof
end

/- Stage.HeavyCover -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem raw_text_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    wt (lvl (build F P T) j).Tbar=T.length := by
  let B:=build F P T
  obtain ⟨_,⟨_,ht⟩,_,_,_,_⟩:=hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h:=congrArg wt ht
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf (List.map _ T++[]))=_ <;> rw [List.append_nil] <;> exact raw T

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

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

/- Stage.CounterPackedAlphaFacts -/
section
namespace ExactPatternStream.MachineProof
open SoundProof

private theorem lemma92CounterPackedAlphaFacts_zero_tail_value (n : ℕ) :
    (BitVec.ofBoolListBE (List.replicate n false)).toNat=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,BitVec.ofBoolListBE,BitVec.toNat_cons',ih]

private theorem lemma92CounterPackedAlphaFacts_last_digit (pre : List Bool) (a : Bool) :
    (pre++[a]).getD ((pre++[a]).length-1) false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem packed_marker_word (w σ m i : ℕ) (fit : levelBits σ m i ≤ w) :
    packedLabelWord w σ m i (.marker i) =
      if i=0 then BitVec.ofNat w (σ+1) else (1:BitVec w) <<< (levelBits σ m i-1) := by
  have bound := (code_width (Coded.marker (σ:=σ) (m:=m) i)).trans_le fit
  apply BitVec.eq_of_toNat_eq
  cases i with
  | zero =>
    have small : σ+1 < 2^(levelBits σ m 0) := (Nat.lt_succ_self (σ+1)).trans_le (Nat.le_pow_clog (by decide) _)
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le bound]
    change (BitVec.ofBoolListBE (natBits (levelBits σ m 0) (σ+1))).toNat = (σ+1)%2^w
    unfold natBits
    rw [PackedRAM.decode_reversed_test_bits small,Nat.mod_eq_of_lt
      (small.trans_le (Nat.pow_le_pow_right (by decide) fit))]
  | succ i =>
    let tail := hashB σ m+bCnt σ m+1
    have size : levelBits σ m (i+1)=tail+1 := by simp [levelBits,tail]; omega
    have hw : 0 < w := by omega
    have power : 2^tail < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le bound]
    change (BitVec.ofBoolListBE (true::List.replicate tail false)).toNat =
      ((1:BitVec w) <<< (levelBits σ m (i+1)-1)).toNat
    have unit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    simp only [BitVec.ofBoolListBE,BitVec.toNat_cons',List.length_replicate,Bool.toNat_true,
      lemma92CounterPackedAlphaFacts_zero_tail_value,Nat.add_zero,size,Nat.add_sub_cancel,BitVec.toNat_shiftLeft,unit,
      Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt power]

theorem packed_alpha_source {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) :
    (if i=0 then bitWord w (!(decide (x=.marker i))) else packedLabelWord w σ m i x &&& 1) =
      bitWord w (alphaOf x) := by
  cases i with
  | zero => cases legal <;> simp [alphaOf]
  | succ i =>
    let size := levelBits σ m (i+1)
    have pos : 0 < size := by simp [size,levelBits] <;> omega
    have bit := packed_label_shift_mask legal fit (size-1) (by omega)
    change (((packedLabelWord w σ m (i+1) x) >>> (size-1-(size-1))) &&& 1).toNat = _ at bit
    rw [Nat.sub_self,BitVec.ushiftRight_zero] at bit
    have hlast : (codeLabel σ m (i+1) x).getD (size-1) false = alphaOf x := by
      rw [show size = (codeLabel σ m (i+1) x).length from (code_width legal).symm]
      cases legal with
      | marker =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,alphaOf,List.replicate_succ']
        exact lemma92CounterPackedAlphaFacts_last_digit (true::List.replicate (hashB σ m+bCnt σ m) false) false
      | @node _ y z a hw hm he =>
        have eqn : codeLabel σ m (i+1) (.node y z a)=(false::(y++codeCnt σ m z))++[a] := by
          simp [codeLabel,List.append_assoc]
        rw [eqn]
        exact lemma92CounterPackedAlphaFacts_last_digit _ _
    rw [hlast] at bit
    simp only [Nat.succ_ne_zero,if_false]
    apply BitVec.eq_of_toNat_eq
    rw [bit]
    have hw : 0 < w := pos.trans_le fit
    cases alphaOf x <;> simp [bitWord,BitVec.toNat_one hw]

end ExactPatternStream.MachineProof
end

/- Stage.FirstParentCounter -/
section
namespace ExactPatternStream.CounterProof

private theorem lemma92FirstParentCounter_pairs_replicate_prefix (k : ℕ) (v : ℕ×ℕ) (n : ℕ) (tail : List (ℕ×ℕ)) :
    mergePairs k (List.replicate (2*n) v++tail) =
      List.replicate n (parentMerge k v v)++mergePairs k tail := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [List.replicate_succ,List.cons_append,mergePairs,ih,parentMerge]

private theorem lemma92FirstParentCounter_zero_pairs (k n : ℕ) : mergePairs k (List.replicate (2*n) (0,0))=List.replicate n (0,0) := by
  have zero : parentMerge k (0,0) (0,0)=(0,0) := by simp [parentMerge,roundK,val]
  simpa only [List.append_nil,mergePairs,zero] using lemma92FirstParentCounter_pairs_replicate_prefix k (0,0) n []

theorem merge_counter_run_row (k c z : ℕ) (a b d : ℕ×ℕ) (positive : 0< c) (even : (c+z)%2=0) :
    mergePairs k (counterRunRow c z a b d) =
      counterRunRow ((c-1)/2) (z/2) (parentMerge k a b) (parentMerge k b b)
        (if c%2=0 then parentMerge k b d else parentMerge k d (0,0)) := by
  let n:=(c-1)/2
  let s:=z/2
  change _=counterRunRow n s _ _ _
  by_cases h : c%2=0
  · have cc : c=2*n+2 := by dsimp only [n];omega
    have zz : z=2*s := by dsimp only [s];omega
    have runs : List.replicate c b=b::(List.replicate (2*n) b++[b]) := by
      rw [cc,List.replicate_succ,List.replicate_succ']
    simp only [counterRunRow,runs,zz,h,if_true,List.cons_append,List.append_assoc,List.nil_append,
      mergePairs,lemma92FirstParentCounter_pairs_replicate_prefix,lemma92FirstParentCounter_zero_pairs,parentMerge]
  · have cc : c=2*n+1 := by dsimp only [n];omega
    have zz : z=2*s+1 := by dsimp only [s];omega
    have runs : List.replicate c b=b::List.replicate (2*n) b := by rw [cc,List.replicate_succ]
    simp only [counterRunRow,runs,zz,h,if_false,List.replicate_succ,List.cons_append,mergePairs,
      lemma92FirstParentCounter_pairs_replicate_prefix,lemma92FirstParentCounter_zero_pairs,parentMerge]

theorem iterate_counter_run (k t c : ℕ) (a b d : ℕ×ℕ) (lo : 2^t< c+2) (hi : c+2≤2^(t+1)) :
    (mergePairs k)^[t+1] (counterRunRow c (2^(t+1)-(c+2)) a b d)=[evalParentCounter k t c a b d] := by
  induction t generalizing c a b d with
  | zero =>
    have eqn : c=0 := by norm_num at hi;omega
    subst c
    simp [counterRunRow,evalParentCounter,mergePairs,parentMerge]
  | succ t ih =>
    let c':=(c-1)/2
    let z:=2^(t+2)-(c+2)
    have low : 2^t< c'+2 := by dsimp only [c'];rw [pow_succ] at lo;omega
    have high : c'+2≤2^(t+1) := by dsimp only [c'];rw [pow_succ _ (t+1)] at hi;omega
    have pos : 0< c := by have two:=Nat.two_pow_pos t;rw [pow_succ] at lo;omega
    have parity : (c+z)%2=0 := by
      dsimp only [z];rw [pow_succ _ (t+1)] at hi ⊢;omega
    have padding : z/2=2^(t+1)-(c'+2) := by
      dsimp only [z,c'];rw [pow_succ _ (t+1)] at hi ⊢;omega
    rw [Function.iterate_succ_apply]
    change (mergePairs k)^[t+1] (mergePairs k (counterRunRow c z a b d))=_
    rw [merge_counter_run_row k c z a b d pos parity,padding]
    exact ih c' _ _ _ low high

theorem sumK_counter_run (k c : ℕ) (a b d : ℕ×ℕ) :
    sumK k (a::(List.replicate c b++[d]))=
      evalParentCounter k (Nat.clog 2 (c+2)-1) c a b d := by
  let h:=Nat.clog 2 (c+2)
  have pos : 0< h := Nat.clog_pos (by decide) (by omega)
  have lower : 2^(h-1)< c+2 := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp (by omega : h-1< h)
  have plus : h-1+1=h := by omega
  have upper : c+2≤2^(h-1+1) := plus.symm ▸ Nat.le_pow_clog (by decide : 1<2) (c+2)
  have fold:=iterate_counter_run k (h-1) c a b d lower upper
  rw [plus] at fold
  have len : (a::(List.replicate c b++[d])).length=c+2 := by simp
  unfold sumK
  rw [len]
  have root:=congrArg (fun xs : List (ℕ×ℕ)=> xs.headD (0,0)) fold
  simpa only [h,counterRunRow,List.cons_append,List.append_assoc,List.nil_append,List.headD_cons] using root

end ExactPatternStream.CounterProof
end

/- Stage.FirstCounterMergeValue -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem ParentSegment.trans {w : ℕ} {Q : Program} {ω : ℕ→BitVec w} {a b c : Config w}
    (ab : ParentSegment Q ω a b) (bc : ParentSegment Q ω b c) : ParentSegment Q ω a c :=
  ⟨ab.reach.trans bc.reach,bc.input.trans ab.input,bc.output.trans ab.output,bc.coins.trans ab.coins,
    fun i hi=>(bc.frame i hi).trans (ab.frame i hi),
    bc.writes.trans (Finset.union_subset ab.writes Finset.subset_union_right)⟩

theorem parent_register_ops {w e : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=e) (ops : List Assignment) (site : ∀ i< ops.length,Q[e+i]?=ops[i]?.map Assignment.instr)
    (small : regCells ops⊆firstCounterScratch) :
    let d:=run Q ω c ops.length
    ParentSegment Q ω c d ∧ d.pc=e+ops.length ∧ d.mem=regEval ops c.mem := by
  intro d
  obtain ⟨loc,mem,ins,outs,coins,wr⟩:=reg_circuit Q ω ops c (pc.symm ▸ site)
  refine ⟨⟨⟨ops.length,rfl⟩,ins,outs,coins,?_,?_⟩,loc.trans (congrArg (·+ops.length) pc),mem⟩
  · intro i hi
    rw [show d.mem=_ from mem]
    exact regEval_preserves ops c.mem i (fun h=> hi (small h))
  · rw [show d.written=_ from wr];exact Finset.union_subset_union_right small

theorem parent_value_layout {Q : Program} {e x y dst : ℕ}
    (site : ∀ i<17,Q[e+i]?=(parentValueCode e x y dst)[i]?) : ParentValueAt Q e x y dst := by
  constructor
  · intro i hi;rw [site _ (by omega)];interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,site (4+i) (by omega)]
    interval_cases i <;> rfl
  · rw [site 16 (by decide)];rfl

theorem parent_value_merge {w e x y dst k : ℕ} {Q : Program} (site : ParentValueAt Q e x y dst)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e) (A B : ℕ)
    (u : (c.mem x).toNat=A) (v : (c.mem y).toNat=B) (far : 10< y)
    (dk : 80≤ dst) (dd : dst≤84) (precision : (c.mem 5).toNat=k)
    (kfit : k+1<2^w) (cap : A+B<2^w) :
    ∃ d,ParentSegment Q ω c d ∧ d.pc=e+17 ∧
      ((d.mem 8).toNat,(d.mem 9).toNat)=roundK k (A+B) ∧
      (d.mem dst).toNat=val (roundK k (A+B)) ∧
      (d.mem 5).toNat=k ∧ ∀ i : ℕ, 10 < i → i ≠ dst → d.mem i=c.mem i := by
  let ops:=parentMergePrep x y
  let p:=run Q ω c 4
  have small : regCells ops⊆firstCounterScratch := by change regCells (parentMergePrep 0 0) ⊆ firstCounterScratch;decide
  obtain ⟨s₁,pp,mp⟩:=parent_register_ops ω c pc ops site.load small
  change p.mem=regEval ops c.mem at mp
  have p1 : (p.mem 1).toNat=A := by rw [mp];simpa [ops,parentMergePrep,regEval,Assignment.apply,RegOp.eval] using u
  have p3 : (p.mem 3).toNat=B := by
    rw [mp];simpa [ops,parentMergePrep,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne (show y≠1 by omega)] using v
  have zeros : (p.mem 2).toNat=0 ∧ (p.mem 4).toNat=0 := by
    rw [mp];simp [ops,parentMergePrep,regEval,Assignment.apply,RegOp.eval]
  have p5 : (p.mem 5).toNat=k := by rw [mp];exact precision
  obtain ⟨t,ret,pair,_,ins,outs,coins,keep,writes⟩:=
    inline_counter_merge_framed site.merge ω p pp (A,0) (B,0) k (A+B) p1 zeros.1 p3 zeros.2 p5 kfit cap
      (by simp [val])
  let z:=run Q ω p t
  change ((z.mem 8).toNat,(z.mem 9).toNat)=roundK k (val (A,0)+val (B,0)) at pair
  simp only [val,pow_zero,Nat.mul_one] at pair
  have zpc : z.pc=e+16 := ret
  have low : ({6,7,8,9,10}:Finset ℕ)⊆firstCounterScratch := by decide
  have s₂ : ParentSegment Q ω p z :=
    ⟨⟨t,rfl⟩,ins,outs,coins,fun i hi=> keep i (fun h=> hi (low h)),
      (writes t le_rfl).trans (Finset.union_subset_union_right low)⟩
  let d:=z.assign dst (z.mem 8 <<< (z.mem 9).toNat)
  have stepD : step Q ω z=d := by rw [step,zpc,site.save]
  have inS : dst∈firstCounterScratch := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨dk,dd⟩))
  have s₃ : ParentSegment Q ω z d := by
    refine ⟨⟨1,stepD⟩,rfl,rfl,rfl,?_,Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ inS,Finset.subset_union_left⟩⟩
    intro i hi
    have ne : i≠dst := by rintro rfl;exact hi inS
    exact Function.update_of_ne ne ..
  have pairD : ((d.mem 8).toNat,(d.mem 9).toNat)=roundK k (A+B) := by
    simpa only [d,Config.assign,Function.update_of_ne (show 8≠dst by omega),Function.update_of_ne (show 9≠dst by omega)] using pair
  have result : (d.mem dst).toNat=val (roundK k (A+B)) := by
    have bound:=(round_spec k (A+B)).2.1.trans_lt cap
    rw [←pair] at bound ⊢
    simp [d,Config.assign,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,val,Nat.mod_eq_of_lt (show (z.mem 8).toNat*2^(z.mem 9).toNat<2^w from bound)]
  have high (i : ℕ) (hi : 10 < i) (ne : i≠dst) : d.mem i=c.mem i := by
    have h₁ : i∉regCells ops := by simp [ops,parentMergePrep,regCells];omega
    have h₂ : i∉({6,7,8,9,10}:Finset ℕ) := by simp;omega
    change Function.update z.mem dst _ i=_
    rw [Function.update_of_ne ne,show z.mem i=p.mem i from keep i h₂,mp]
    exact regEval_preserves _ _ i h₁
  have five : (d.mem 5).toNat=k := by
    change (Function.update z.mem dst _ 5).toNat=_
    rw [Function.update_of_ne (show 5≠dst by omega),show z.mem 5=p.mem 5 from keep 5 (by decide)]
    exact p5
  exact ⟨d,(s₁.trans s₂).trans s₃,congrArg (·+1) zpc,pairD,result,five,high⟩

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

theorem parent_pc_step {w : ℕ} {Q : Program} {ω : ℕ→BitVec w} {c : Config w} {e : ℕ}
    (h : step Q ω c={c with pc:=e}) : ParentSegment Q ω c {c with pc:=e} :=
  ⟨⟨1,h⟩,rfl,rfl,rfl,fun _ _=> rfl,Finset.subset_union_left⟩

theorem parent_loop_test {w e count : ℕ} {Q : Program} (site : ParentLoopAt Q e)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e) (size : (c.mem 80).toNat=count)
    (hw : 0 < w) (cap : 2*count<2^w) :
    ∃ d,ParentSegment Q ω c d ∧ d.pc=(if count=0 then e+61 else e+3) ∧ d.mem 6=1 ∧
      ∀ i : ℕ, i ≠ 6 → i ≠ 7 → d.mem i=c.mem i := by
  let p:=run Q ω c 2
  obtain ⟨s,loc,mem⟩:=parent_register_ops ω c pc parentTestOps site.test (by decide)
  change p.pc=e+2 at loc
  change p.mem=regEval parentTestOps c.mem at mem
  have cmp : (p.mem 7).msb=decide (count=0) := by
    rw [mem];change (c.mem 80-1).msb=_
    rw [header_zero_test hw _ (size.symm ▸ cap),size]
  let addr:=if count=0 then e+61 else e+3
  have branch : step Q ω p={p with pc:=addr} := by
    by_cases h : count=0 <;> simp [step,loc,site.branch,cmp,h,addr]
  refine ⟨{p with pc:=addr},s.trans (parent_pc_step branch),rfl,?_,?_⟩
  · change p.mem 6=1;rw [mem];rfl
  · intro i h6 h7
    change p.mem i=c.mem i
    rw [mem]
    exact regEval_preserves _ _ i (by simp [parentTestOps,regCells,h6,h7])

theorem parent_loop_select {w e count B : ℕ} {Q : Program} (site : ParentLoopAt Q e)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e+3) (unit : c.mem 6=1)
    (size : (c.mem 80).toNat=count) (middle : (c.mem 82).toNat=B)
    (pos : 0< count) (cap : 2*count<2^w) :
    ∃ d,ParentSegment Q ω c d ∧ d.pc=e+9 ∧ (d.mem 80).toNat=(count-1)/2 ∧
      (d.mem 84).toNat=(if count%2=0 then B else 0) ∧
      ∀ i : ℕ, i ≠ 10 → i ≠ 80 → i ≠ 84 → d.mem i=c.mem i := by
  let d:=run Q ω c 6
  obtain ⟨s,loc,mem⟩:=parent_register_ops ω c pc parentSelectOps site.select (by decide)
  change d.mem=regEval parentSelectOps c.mem at mem
  have one : (1 : BitVec w).toNat=1 := Nat.mod_eq_of_lt (by omega : 1 < 2^w)
  have two : ((1+1 : BitVec w)).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have countWord : c.mem 80=BitVec.ofNat w count := by rw [←size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have shrunk : (d.mem 80).toNat=(count-1)/2 := by
    rw [mem];change ((c.mem 80-c.mem 6) >>> (c.mem 6).toNat).toNat=_
    rw [unit,one,countWord,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,
      BitVec.ofNat_sub_ofNat_of_le count 1 (by omega) pos,BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : count-1<2^w),Nat.shiftRight_eq_div_pow]
  have remWord : c.mem 80%(c.mem 6+c.mem 6)=BitVec.ofNat w (count%2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod,unit,two,size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : count%2 < 2^w)]
  have right : (d.mem 84).toNat=(if count%2=0 then B else 0) := by
    rw [mem];change ((c.mem 6-c.mem 80%(c.mem 6+c.mem 6))*c.mem 82).toNat=_
    rw [remWord,unit]
    by_cases h : count%2=0
    · simp [h,middle]
    · have o : count%2=1 := by omega
      simp [h,o]
  refine ⟨d,s,loc,shrunk,right,?_⟩
  intro i h1 h2 h3
  rw [mem]
  exact regEval_preserves _ _ i (by simp [parentSelectOps,regCells,h1,h2,h3])

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterLoop -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_counter_loop {w e k : ℕ} {Q : Program} (site : ParentLoopAt Q e) (ω : ℕ→BitVec w)
    (kfit : k+1<2^w) (t count H : ℕ) (a b d : ℕ×ℕ) (c : Config w) (pc : c.pc=e)
    (row : ParentRow c k count a b d) (lower : 2^t< count+2) (upper : count+2≤2^(t+1))
    (signed : 2*count<2^w) (bound : 2^(t+1)*H<2^w)
    (ha : val a≤ H) (hb : val b≤ H) (hd : val d≤ H) :
    ∃ z,ParentSegment Q ω c z ∧ z.pc=e+78 ∧
      ((z.mem 8).toNat,(z.mem 9).toNat)=evalParentCounter k t count a b d ∧ (z.mem 5).toNat=k := by
  have hw : 0 < w := by
    by_contra h
    have eq : w=0 := by omega
    rw [eq] at kfit
    norm_num at kfit
  induction t generalizing count H a b d c with
  | zero =>
    have cz : count=0 := by norm_num at upper;omega
    obtain ⟨p,cp,atP,_,same⟩:=parent_loop_test site ω c pc row.size hw signed
    rw [if_pos cz] at atP
    have cap : val a+val d<2^w := by norm_num at bound;omega
    obtain ⟨z,pz,atZ,pair,_,prec,_⟩:=parent_value_merge site.last ω p atP (val a) (val d)
      ((congrArg BitVec.toNat (same 81 (by decide) (by decide))).trans row.left)
      ((congrArg BitVec.toNat (same 83 (by decide) (by decide))).trans row.right)
      (by decide) (by decide) (by decide)
      ((congrArg BitVec.toNat (same 5 (by decide) (by decide))).trans row.precision) kfit cap
    exact ⟨z,cp.trans pz,atZ,pair,prec⟩
  | succ t ih =>
    let C:=(count-1)/2
    let V:=if count%2=0 then val b else 0
    let D:=if count%2=0 then parentMerge k b d else parentMerge k d (0,0)
    have pos : 0 < count := by have m:=Nat.two_pow_pos t;rw [pow_succ] at lower;omega
    have pow : 2^(t+1+1)*H=2^(t+1)*(H+H) := by rw [pow_succ _ (t+1)];ring
    have nextBound : 2^(t+1)*(H+H)<2^w := pow ▸ bound
    have can : H+H<2^w := (Nat.le_mul_of_pos_left (H+H) (Nat.two_pow_pos _)).trans_lt nextBound
    obtain ⟨p,cp,atP,unit,testFrame⟩:=parent_loop_test site ω c pc row.size hw signed
    rw [if_neg (Nat.ne_of_gt pos)] at atP
    have old (i : ℕ) (h : 10 < i) : p.mem i=c.mem i := testFrame i (by omega) (by omega)
    have kp : (p.mem 5).toNat=k := (congrArg BitVec.toNat (testFrame 5 (by decide) (by decide))).trans row.precision
    obtain ⟨s,ps,atS,len,selected,selectFrame⟩:=parent_loop_select site ω p atP unit
      ((congrArg BitVec.toNat (old 80 (by decide))).trans row.size)
      ((congrArg BitVec.toNat (old 82 (by decide))).trans row.middle) pos signed
    have ks : (s.mem 5).toNat=k := (congrArg BitVec.toNat (selectFrame 5 (by decide) (by decide) (by decide))).trans kp
    have cls (i : ℕ) (h : 80 < i) (h' : i < 84) : s.mem i=c.mem i :=
      (selectFrame i (by omega) (by omega) (by omega)).trans (old i (by omega))
    have lim : V≤ H := by dsimp only [V];split <;> omega
    have eqD : roundK k (val d+V)=D := by
      by_cases par : count%2=0
      · simp [V,D,parentMerge,par,Nat.add_comm]
      · simp [V,D,parentMerge,par,val]
    obtain ⟨r,sr,atR,_,right,kr,rFrame⟩:=parent_value_merge site.right ω s atS (val d) V
      ((congrArg BitVec.toNat (cls 83 (by decide) (by decide))).trans row.right) selected
      (by decide) (by decide) (by decide) ks kfit (by omega)
    rw [eqD] at right
    have rOld (i : ℕ) (hi : 80 < i) (he : i < 83) : r.mem i=c.mem i :=
      (rFrame i (by omega) (by omega)).trans (cls i hi (by omega))
    obtain ⟨l,rl,atL,_,left,kl,lFrame⟩:=parent_value_merge site.left ω r atR (val a) (val b)
      ((congrArg BitVec.toNat (rOld 81 (by decide) (by decide))).trans row.left)
      ((congrArg BitVec.toNat (rOld 82 (by decide) (by decide))).trans row.middle)
      (by decide) (by decide) (by decide) kr kfit (by omega)
    have before : (l.mem 82).toNat=val b := (congrArg BitVec.toNat
      ((lFrame 82 (by decide) (by decide)).trans (rOld 82 (by decide) (by decide)))).trans row.middle
    obtain ⟨m,lm,atM,_,middle,km,mFrame⟩:=parent_value_merge site.middle ω l atL (val b) (val b)
      before before (by decide) (by decide) (by decide) kl kfit (by omega)
    let f:={m with pc:=e}
    have jump : step Q ω m=f := by rw [step,atM,site.back]
    have cf : ParentSegment Q ω c f := (((((cp.trans ps).trans sr).trans rl).trans lm).trans (parent_pc_step jump))
    have next : ParentRow f k C (parentMerge k a b) (parentMerge k b b) D := by
      refine ⟨km,?_,?_,middle,?_⟩
      · change (m.mem 80).toNat=_
        rw [mFrame 80 (by decide) (by decide),lFrame 80 (by decide) (by decide),rFrame 80 (by decide) (by decide)]
        exact len
      · change (m.mem 81).toNat=_
        rw [mFrame 81 (by decide) (by decide)];exact left
      · change (m.mem 83).toNat=_
        rw [mFrame 83 (by decide) (by decide),lFrame 83 (by decide) (by decide)];exact right
    have low' : 2^t< C+2 := by dsimp only [C];rw [pow_succ] at lower;omega
    have up' : C+2≤2^(t+1) := by dsimp only [C];rw [pow_succ _ (t+1)] at upper;omega
    have bdD : val D≤ H+H := by rw [←eqD];exact (round_spec k _).2.1.trans (by omega)
    obtain ⟨z,fz,atZ,pair,prec⟩:=ih C (H+H) _ _ D f rfl next low' up' (by dsimp only [C];omega)
      nextBound ((round_spec k _).2.1.trans (by omega)) ((round_spec k _).2.1.trans (by omega)) bdD
    exact ⟨z,cf.trans fz,atZ,pair,prec⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterRun -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_precision_of_width (σ m : ℕ) (pos : 0 < bigL σ m) :
    hashB σ m/16+2=kCnt σ m := by
  have twice (a : ℕ) (ha : 0 < a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*a),show (2*a+2-1)/2=a by omega]
  unfold hashB kCnt
  rw [Nat.mul_div_cancel_left _ (by decide : 0<16),show 4*bigL σ m=2*(2*bigL σ m) by omega,
    twice _ (by omega),twice _ pos]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedCounterFields -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem counter_exponent_width (n : ℕ) :
    Nat.clog 2 (n+1)=Nat.clog 2 n+n/2^Nat.clog 2 n := by
  let h:=Nat.clog 2 n
  have cover : n≤2^h:=Nat.le_pow_clog (by decide) _
  by_cases exactPower : 2^h=n
  · have pos:=Nat.two_pow_pos h
    have quotient : n/2^h=1:=by rw [←exactPower];exact Nat.div_self pos
    have grows : h< Nat.clog 2 (n+1):=(Nat.clog_lt_clog_succ_iff (by decide : 1<2)).2 exactPower
    have upper : Nat.clog 2 (n+1)≤ h+1:=Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
    change Nat.clog 2 (n+1)=h+n/2^h
    omega
  · have quotient : n/2^h=0:=Nat.div_eq_of_lt (by omega)
    have same : h=Nat.clog 2 (n+1):=(Nat.clog_eq_clog_succ_iff (by decide : 1<2)).2 exactPower
    change Nat.clog 2 (n+1)=h+n/2^h
    omega

theorem trained_counter_fields {w σ m e : ℕ} {Q : Program} (coins : ℕ→BitVec w)
    (c : Config w) (pc : c.pc=e) (site : ∀ j<17,Q[e+j]?=trainedCounterFieldOps[j]?.map Assignment.instr)
    (positive : 0< bigL σ m) (fit : levelBits σ m 1≤ w)
    (hash : (c.mem 141).toNat=hashB σ m) (size : (c.mem 75).toNat=Nat.clog 2 (m+σ)) :
    let d:=run Q coins c 17
    ParentSegment Q coins c d ∧ d.pc=e+17 ∧ PackedCounterFields σ m d ∧
      d.mem 81=c.mem 6 ∧ d.mem 82=c.mem 1 ∧ d.mem 83=c.mem 0 ∧ d.mem 80=c.mem 2 := by
  intro d
  obtain ⟨seg,loc,mem⟩:=parent_register_ops coins c pc trainedCounterFieldOps site (by decide)
  change d.mem=regEval trainedCounterFieldOps c.mem at mem
  let L:=bigL σ m
  let h:=Nat.clog 2 L
  let H:=(c.mem 141 >>> (1+1+(1+1) : BitVec w).toNat)
  let A:=c.mem 75 <<< (1+1+1 : BitVec w).toNat
  let D:=(1 : BitVec w) <<< H.toNat
  let E:=H + A/D
  let K:=H+(1+1)
  have krel : kCnt σ m=h+2 := by
    rw [←parent_precision_of_width σ m positive,hashB,Nat.mul_div_cancel_left _ (by decide : 0<16)]
  have budget : 2+hashB σ m+(kCnt σ m+1+expBits σ m)≤ w:=by simpa [levelBits,bCnt] using fit
  have hcap : 2^h<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  have lcap : L<2^w:=(Nat.le_pow_clog (by decide : 1<2) L).trans_lt hcap
  have wn : w<2^w:=Nat.lt_two_pow_self
  have hp : 0< w:=by omega
  have one : (1 : BitVec w).toNat=1:=BitVec.toNat_one hp
  have two : (1+1 : BitVec w).toNat=2:=by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have three : (1+1+1 : BitVec w).toNat=3:=by rw [BitVec.toNat_add,two,one,Nat.mod_eq_of_lt (by omega)]
  have four : (1+1+(1+1) : BitVec w).toNat=4:=by rw [BitVec.toNat_add,two,Nat.mod_eq_of_lt (by omega)]
  have hr : H.toNat=h:=by
    rw [show H=c.mem 141 >>> (1+1+(1+1) : BitVec w).toNat from rfl,
      BitVec.toNat_ushiftRight,four,Nat.shiftRight_eq_div_pow,hash]
    change (16*h)/16=h
    exact Nat.mul_div_cancel_left _ (by decide)
  have lr : A.toNat=L:=by
    rw [show A=c.mem 75 <<< (1+1+1 : BitVec w).toNat from rfl,BitVec.toNat_shiftLeft,
      size,three,Nat.shiftLeft_eq,show Nat.clog 2 (m+σ)*2^3=L by dsimp [L,bigL];omega,
      Nat.mod_eq_of_lt lcap]
  have dr : D.toNat=2^h:=by simp [D,BitVec.toNat_shiftLeft,one,hr,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hcap]
  have ew : expBits σ m=h+L/2^h:=counter_exponent_width L
  have er : E.toNat=expBits σ m:=by
    rw [show E=H+A/D from rfl,BitVec.toNat_add,hr,BitVec.toNat_udiv,lr,dr,←ew,Nat.mod_eq_of_lt (by omega)]
  have kr : K.toNat=kCnt σ m:=by
    rw [show K=H+(1+1) from rfl,BitVec.toNat_add,hr,two,←krel,Nat.mod_eq_of_lt (by omega)]
  have kw : (K+1).toNat=kCnt σ m+1:=by rw [BitVec.toNat_add,kr,one,Nat.mod_eq_of_lt (by omega)]
  have ecap : 2^expBits σ m<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  have mcap : 2^(kCnt σ m+1)<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨seg,loc,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · rfl
  · exact kr
  · exact er
  · change ((1 : BitVec w) <<< E.toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,one,er,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt ecap]
  · change ((1 : BitVec w) <<< (K+1).toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,one,kw,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt mcap]
  all_goals simp [trainedCounterFieldOps,regEval,Assignment.apply,RegOp.eval]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedCounterDecode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem trained_decode_value {w σ m i e : ℕ} {Q : Program} (coins : ℕ→BitVec w)
    (c : Config w) (pc : c.pc=e) (dst : ℕ) (left : 81≤ dst) (right : dst≤83) (x : Label)
    (site : ∀ j<5,Q[e+j]?=(trainedValueOps dst)[j]?.map Assignment.instr)
    (fields : PackedCounterFields σ m c) (legal : Coded σ m (i+1) x)
    (fit : levelBits σ m (i+1)≤ w) (cap : val (cntOf σ m x)<2^w)
    (label : c.mem dst=packedLabelWord w σ m (i+1) x) :
    let d:=run Q coins c 5
    ParentSegment Q coins c d ∧ d.pc=e+5 ∧ PackedCounterFields σ m d ∧
      (d.mem dst).toNat=val (cntOf σ m x) ∧
      ∀ j,j≠0 → j≠7 → j≠dst → d.mem j=c.mem j := by
  intro d
  obtain ⟨seg,loc,mem⟩:=parent_register_ops coins c pc (trainedValueOps dst) site (by interval_cases dst <;> decide)
  change d.mem=regEval (trainedValueOps dst) c.mem at mem
  have unchanged (j : ℕ) (a : j≠0) (b : j≠7) (v : j≠dst) : d.mem j=c.mem j:=by
    rw [mem]
    simp [trainedValueOps,regEval,Assignment.apply,Function.update_of_ne,a,b,v]
  let body:=c.mem dst >>> (c.mem 6).toNat
  have result : d.mem dst=((body >>> (c.mem 10).toNat)%c.mem 84) <<< (body%c.mem 3).toNat := by
    rw [mem]
    dsimp only [body]
    interval_cases dst <;> rfl
  have keeps : PackedCounterFields σ m d:=by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [unchanged 6 (by decide) (by decide) (by omega)];exact fields.one
    · rw [unchanged 5 (by decide) (by decide) (by omega)];exact fields.precision
    · rw [unchanged 10 (by decide) (by decide) (by omega)];exact fields.exponent
    · rw [unchanged 3 (by decide) (by decide) (by omega)];exact fields.expRadix
    · rw [unchanged 84 (by decide) (by decide) (by omega)];exact fields.mantRadix
  have hw : 0< w:=by simp [levelBits,bCnt] at fit;omega
  have one : (1 : BitVec w).toNat=1:=BitVec.toNat_one hw
  obtain ⟨mant,expo⟩:=packed_positive_counter legal fit
  refine ⟨seg,loc,keeps,?_,unchanged⟩
  rw [result]
  dsimp only [body]
  rw [fields.one,one,BitVec.toNat_shiftLeft,BitVec.toNat_umod,BitVec.toNat_umod,
    BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,fields.exponent,fields.mantRadix,fields.expRadix,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,label]
  simp only [pow_one] at *
  rw [mant,expo,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt cap

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportPattern -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

private theorem lemma92OnlineReportPattern_fixed_stays (g u v : Label) (c : ℕ) (tail : List Label) :
    tail.foldl probeRead (.fixed g u c v)=.fixed g u c v := by
  induction tail with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportPattern_count_copies (g u : Label) (n c : ℕ) :
    (List.replicate n u).foldl probeRead (.counting g u c)=.counting g u (c+n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,probeRead,ih,Nat.add_comm,Nat.add_left_comm]

theorem probe_run (g u : Label) (c : ℕ) (pos : 0< c) :
    ([g]++List.replicate c u).foldl probeRead .first=.counting g u c := by
  cases c with
  | zero => omega
  | succ n =>
    simp [List.replicate_succ,probeRead,lemma92OnlineReportPattern_count_copies,Nat.add_comm]

theorem probe_group (g u v : Label) (c : ℕ) (pos : 0< c) (diff : u≠v) (tail : List Label) :
    (([g]++List.replicate c u)++v::tail).foldl probeRead .first=.fixed g u c v := by
  rw [List.foldl_append,probe_run _ _ _ pos]
  simp [probeRead,Ne.symm diff,lemma92OnlineReportPattern_fixed_stays]

theorem probe_nonfinal (s : List Label) (h₁ : s.length≠1)
    (h₂ : runLength s (s.getD 1 default)≠s.length-1) :
    let g:=s.getD 0 default; let u:=s.getD 1 default; let c:=runLength s u
    let v:=s.getD (c+1) default
    s.take (c+2)=([g]++List.replicate c u)++[v] ∧
    s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v) := by
  let g:=s.getD 0 default
  let u:=s.getD 1 default
  let c:=runLength s u
  let v:=s.getD (c+1) default
  obtain ⟨pos,span,diff⟩ := ResidualProof.trigger_parameters s h₁ h₂
  change 1≤ c at pos
  change c+2 ≤ s.length at span
  change u≠v at diff
  have word := run_word s u c rfl span
  have head : s.take 1=[g] := by
    cases s with
    | nil => simp at span
    | cons x xs => rfl
  have pre : s.take (c+2)=([g]++List.replicate c u)++[v] := by
    calc
      _ = s.take 1 ++ slice s 1 (c+2) := by
        simpa [slice,show c+2-1=c+1 by omega,show 1+(c+1)=c+2 by omega] using
          (List.take_add (l:=s) (i:=1) (j:=c+1))
      _ = _ := by rw [head,word]; simp [v]
  change _ ∧ s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v)
  refine ⟨pre,?_,?_⟩
  · conv_lhs => rw [←List.take_append_drop (c+2) s,pre]
    simpa only [List.append_assoc,List.singleton_append] using probe_group g u v c pos diff (s.drop (c+2))
  · rw [pre,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,triggerRead,if_neg (Ne.symm diff)]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportFirst -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof SoundProof ResidualProof

theorem first_parent_hash (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (i w c : ℕ) (hne : u≠v) (fit : c+2≤ S.length)
    (fix : padRho (labels S) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S A
    let r:=F i u v c ((labels S).take (c+2))
    G.2.2.2.2.1.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) := by
  let g:=c+2
  let Z:=payload S A i w u c v
  let H:=paddedNodes S A i w u c v
  let r:=padRho (labels S) A u c v
  change g≤ S.length at fit
  have strict : StrictMono r := rho_strict ..
  have size : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have nodes : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
  change r g=g at fix
  have wide := strict.monotone fit
  rw [fix,←size] at wide
  have zlen : g≤ Z.length := by simpa [←nodes] using wide
  have full : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using zlen)
  have inherited : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left wide,Nat.min_eq_left fit])
    intro k bound _
    have kg : k< g := (List.length_take_le ..).trans_lt' bound
    have ks := kg.trans_le fit
    have kh := kg.trans_le wide
    have e:=expand_eq S r (.padding i w) strict ks
    have gap:=strict.add_le_nat (g-k) k
    rw [Nat.sub_add_cancel kg.le,fix] at gap
    have lower : k≤ r k := strict.le_apply
    rw [show r k=k by omega] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ks,List.getElem?_eq_getElem kh] using e
  have labels_eq : (Z.take g).map (fun z => z.2.label)=(labels S).take g := by
    calc
      _ = ((Z.map Prod.snd).take g).map ParseTree.label := by simp [List.map_map,Function.comp_def]
      _ = _ := by rw [nodes,inherited]; simp [labels]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.label)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using full),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero]
  exact congrArg (fun xs => let z:=F i u v c xs; some (Label.node z.1 z.2.1 z.2.2)) labels_eq

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTraining -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportTraining_probes_from (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sp st : List ParseTree) :
    let B:=buildFrom F fuel i w P A T C RP RT sp st
    ∀ j< topIndex B, Discovered (lvl B j) := by
  dsimp only
  induction fuel generalizing i w P A T C RP RT sp st with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      let v:=s.getD (c+1) default; let g:=s.getD 0 default
      obtain ⟨pos,_,diff⟩:=trigger_parameters (labels P) hl hs
      obtain ⟨pre,fixed,reg⟩:=probe_nonfinal (labels P) hl hs
      intro j h; cases j with
      | zero =>
        change 0< c ∧ s.take (c+2)=_ ∧ (s.take (c+2)).foldl probeRead .first=_ ∧ _ ∧ _
        refine ⟨pos,pre,?_,fixed,reg⟩
        rw [pre]
        exact probe_group g u v c pos diff []
      | succ j =>
        apply ih
        simp [topIndex] at h ⊢
        omega

theorem discovered_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Discovered (lvl (build F P T) j) := lemma92OnlineReportTraining_probes_from F _ _ _ _ _ _ _ _ _ _ _ j hj

theorem promotion_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
    let g:=(labels L.P).getD 0 default
    let z:=F L.i L.u L.v L.c (([g]++List.replicate L.c L.u)++[L.v])
    Discovered L ∧ D.P.head?.map ParseTree.label=some (.node z.1 z.2.1 z.2.2) ∧
      D.P.head?.map ParseTree.leaves=some (leavesOf (L.P.take L.g)) := by
  let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
  have h : Adjacent F L D := adjacent F P T j hj
  have probe : Discovered L := discovered_at_level F P T j hj
  have hash:=first_parent_hash F L.P L.AP L.u L.v L.i L.w L.c h.distinct h.span h.first
  have leaves:=first_payload F L.P L.AP L.i L.w L.c L.u L.v h.distinct h.span h.first
  refine ⟨probe,?_,?_⟩
  · rw [h.next.pat]
    let mk (xs : List Label) := let z:=F L.i L.u L.v L.c xs; some (Label.node z.1 z.2.1 z.2.2)
    exact hash.trans (congrArg mk probe.2.1)
  · rw [h.next.pat]; exact leaves

end ExactPatternStream.OnlineReport
end

/- Stage.TrainedHeadCounter -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem trained_parent_head {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (i : ℕ)
    (active : i< topIndex (seededBuild P T seed)) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let D:=lvl B (i+1)
    let r:=seededF seed L.i L.u L.v L.c (firstPromotionGroup L)
    patternHead D=.node r.1 r.2.1 r.2.2 := by
  intro B L D r
  have first:=(promotion_at_level (seededF seed) (rawStr P) (rawStr T) i active).2.1
  change D.P.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) at first
  cases eqn : D.P with
  | nil => simp [eqn] at first
  | cons t ts =>
    have label : t.label=.node r.1 r.2.1 r.2.2 := by simpa only [eqn,List.head?_cons,Option.map_some,Option.some.injEq] using first
    simpa [patternHead,labels,eqn] using label

theorem every_pattern_head_active {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (i : ℕ)
    (found : i≤ topIndex (seededBuild P T seed)) : alphaOf (patternHead (lvl (seededBuild P T seed) i))=true := by
  let B:=seededBuild P T seed
  induction i with
  | zero =>
    dsimp only [patternHead,seededBuild,build]
    rw [buildFrom];dsimp only;split_ifs <;> rfl
  | succ i ih =>
    have inside : i< topIndex (seededBuild P T seed) := by omega
    have h:=ih inside.le
    rw [trained_parent_head P T seed i inside]
    change alphaGroup (lvl B i).i (lvl B i).u (lvl B i).v (lvl B i).c (firstPromotionGroup (lvl B i))=true
    change alphaOf (patternHead (lvl B i))=true at h
    simp [firstPromotionGroup,alphaGroup,h]

theorem trained_parent_counter {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (i : ℕ)
    (active : i< topIndex (seededBuild P T seed)) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let D:=lvl B (i+1)
    let k:=kCnt σ P.length
    let y:=(seededF seed L.i L.u L.v L.c (firstPromotionGroup L)).1
    patternHead D=.node y (evalParentCounter k (Nat.clog 2 (L.c+2)-1) L.c
      (cntOf σ P.length (patternHead L)) (cntOf σ P.length L.u) (cntOf σ P.length L.v)) true := by
  intro B L D k y
  let r:=seededF seed L.i L.u L.v L.c (firstPromotionGroup L)
  have headEq : patternHead D=.node r.1 r.2.1 r.2.2:=trained_parent_head P T seed i active
  have flag:=every_pattern_head_active P T seed (i+1) active
  change alphaOf (patternHead D)=true at flag
  rw [headEq] at flag
  change r.2.2=true at flag
  have count : r.2.1=evalParentCounter k (Nat.clog 2 (L.c+2)-1) L.c
      (cntOf σ P.length (patternHead L)) (cntOf σ P.length L.u) (cntOf σ P.length L.v) := by
    change sumK k ((firstPromotionGroup L).map (cntOf σ P.length))=_
    simpa only [firstPromotionGroup,List.map_cons,List.map_append,List.map_replicate,List.map_nil] using
      sumK_counter_run k L.c (cntOf σ P.length (patternHead L)) (cntOf σ P.length L.u) (cntOf σ P.length L.v)
  rw [headEq,flag,count]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetGroups -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

private theorem lemma92PackedBudgetGroups_erase_weight (S : List Leaf) : wt (erase S .hash)=wt S := by
  induction S with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [wt,erase,List.filter_cons] using ih

private theorem lemma92PackedBudgetGroups_forest_sum (S : List ParseTree) :
    (S.map (fun t => wt t.leaves)).sum = forestWeight S := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    change wt t.leaves + _ = wt (t.leaves ++ leavesOf ts)
    rw [wt_add]
    exact congrArg (wt t.leaves + ·) ih

private theorem lemma92PackedBudgetGroups_expanded_counter {σ m d : ℕ} (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (ha : ∀ t∈S, Accurate σ m d t) {t : ParseTree} (ht : t∈expand S r (.padding i w)) :
    IsCounter (kCnt σ m) (cntOf σ m t.label) ∧ val (cntOf σ m t.label) ≤ wt t.leaves := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have hl := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at hl
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
    exact ⟨(ha _ (List.getElem_mem hl)).1,by exact_mod_cast (ha _ (List.getElem_mem hl)).2.1⟩
  · simp [ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

theorem payload_counter_domain {σ m d : ℕ} (S : List ParseTree) (A : List Bool)
    (i w c : ℕ) (u v : Label) (hne : u≠v) (ha : ∀ t∈S, Accurate σ m d t) (q : ℕ) :
    let Z := payload S A i w u c v
    let g := c+2
    let G := slice Z (q*g) ((q+1)*g)
    let zs := G.map (fun a => cntOf σ m a.2.label)
    (∀ z∈zs, IsCounter (kCnt σ m) z) ∧ (zs.map val).sum ≤ forestWeight S := by
  let Z := payload S A i w u c v
  let g := c+2
  let G := slice Z (q*g) ((q+1)*g)
  let H := paddedNodes S A i w u c v
  let r := padRho (labels S) A u c v
  have hmem {a : Bool×ParseTree} (ha' : a∈G) : a.2∈H :=
    (List.of_mem_zip (List.mem_of_mem_drop (List.mem_of_mem_take ha') : a∈Z)).2
  have hgood {a : Bool×ParseTree} (ha' : a∈G) := lemma92PackedBudgetGroups_expanded_counter S r i w ha (hmem ha')
  constructor
  · intro z hz
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hz
    exact (hgood ha').1
  · have hh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
    have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) A u c v <;> simp [padShift]
    have he := erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
    have hmass : forestWeight H=forestWeight S := by
      have e := congrArg wt he
      change wt (erase (leavesOf (H.take (r S.length))) .hash) =
        wt (erase (leavesOf (S.take S.length)) .hash) at e
      simpa [← hh,forestWeight,lemma92PackedBudgetGroups_erase_weight] using e
    have hz : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
    have hslice : G.map Prod.snd= slice H (q*g) ((q+1)*g) := by
      simp [G,slice,← hz]
    have hle : forestWeight (G.map Prod.snd) ≤ forestWeight H := by
      rw [hslice,slice]
      let U := H.drop (q*g)
      have hsplit (X : List ParseTree) (b : ℕ) :
          forestWeight (X.take b)+forestWeight (X.drop b)=forestWeight X := by
        rw [←forest_append,List.take_append_drop]
      have h1 := hsplit H (q*g)
      have h2 := hsplit U ((q+1)*g-q*g)
      dsimp [U] at h2
      omega
    have compare (X : List (Bool×ParseTree))
        (bound : ∀ a∈X, val (cntOf σ m a.2.label) ≤ wt a.2.leaves) :
        (X.map (fun a => val (cntOf σ m a.2.label))).sum ≤
          (X.map (fun a => wt a.2.leaves)).sum := by
      induction X with
      | nil => rfl
      | cons a xs ih =>
        exact Nat.add_le_add (bound a (by simp)) (ih fun z hz => bound z (by simp [hz]))
    calc
      _ = (G.map (fun a => val (cntOf σ m a.2.label))).sum := by simp only [List.map_map,Function.comp_def] <;> rfl
      _ ≤ (G.map (fun a => wt a.2.leaves)).sum := compare G fun _ ha' => (hgood ha').2
      _ = forestWeight (G.map Prod.snd) := by simpa [List.map_map,Function.comp_def] using lemma92PackedBudgetGroups_forest_sum (G.map Prod.snd)
      _ ≤ _ := hle.trans hmass.le

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetReachable -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

private theorem lemma92PackedBudgetReachable_pattern_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤ P.length)
    (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    wt (lvl (build F P T) j).Pbar=P.length := by
  obtain ⟨_,⟨hp,_⟩,_,_,_,_⟩ := hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h := congrArg wt hp
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf ((ParseTree.base .guard false :: _)++[]))=_ <;>
    rw [List.append_nil] <;> simpa [leavesOf,ParseTree.leaves,wt] using raw P

theorem reachable_payload_domain {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) (q : ℕ) :
    let L := lvl (seededBuild P T ω) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let zs := payloadCounterInputs σ P.length L S A q
      (∀ z∈zs, IsCounter (kCnt σ P.length) z) ∧ (zs.map val).sum≤ T.length := by
  let m := P.length
  let n := T.length
  let B := seededBuild P T ω
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  let L := lvl B j
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have := List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩ := initial_ok σ m (rawStr P) (rawStr T)
  have ha := levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _
    (false :: List.replicate ((rawStr P).length+1) true) _
    (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht j (hj.trans hlast)
  have hne : L.u≠L.v := (adjacent (seededF ω) (rawStr P) (rawStr T) j hj).distinct
  have hmn' : (rawStr P).length≤(rawStr T).length := by simpa [rawStr] using hmn
  have hm' : 1≤(rawStr P).length := by simpa [rawStr] using hm
  have hn' : (rawStr T).length≤2*(rawStr P).length := by simpa [rawStr] using hn
  have hmassP : forestWeight (L.P++L.stackP)=m := by
    simpa [L,B,m,seededBuild,rawStr,forestWeight,Level.Pbar] using
      lemma92PackedBudgetReachable_pattern_weight (seededF ω) (rawStr P) (rawStr T) hm' hmn' hn' j hj.le
  have hmassT : forestWeight (L.T++L.stackT)=n := by
    simpa [L,B,n,seededBuild,rawStr,forestWeight,Level.Tbar] using
      raw_text_weight (seededF ω) (rawStr P) (rawStr T) hm' hmn' hn' j hj.le
  rw [forest_append] at hmassP hmassT
  dsimp only
  intro S A hSA
  rcases hSA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hz,hw⟩ := payload_counter_domain L.P L.AP L.i L.w L.c L.u L.v hne ha.1 q
    refine ⟨hz,hw.trans ?_⟩
    dsimp [m] at hmassP; omega
  · obtain ⟨hz,hw⟩ := payload_counter_domain L.T L.AT L.i L.w L.c L.u L.v hne ha.2 q
    refine ⟨hz,hw.trans ?_⟩
    change _ ≤ n; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedCounterBounds -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport CompletenessProof ResidualProof

theorem trained_first_counter_inputs {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (i : ℕ) (active : i< topIndex (seededBuild P T seed)) :
    let L:=lvl (seededBuild P T seed) i
    payloadCounterInputs σ P.length L L.P L.AP 0=(firstPromotionGroup L).map (cntOf σ P.length) := by
  intro L
  have adj:=adjacent (seededF seed) (rawStr P) (rawStr T) i active
  have probe:=discovered_at_level (seededF seed) (rawStr P) (rawStr T) i active
  let r:=padRho (labels L.P) L.AP L.u L.c L.v
  let H:=paddedNodes L.P L.AP L.i L.w L.u L.c L.v
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  have strict : StrictMono r:=rho_strict ..
  have fixed : r L.g=L.g:=adj.first
  have fits : L.g≤ L.P.length:=adj.span
  have size : H.length=r L.P.length:=by simp [H,paddedNodes,expand,r]
  have wide : L.g≤ H.length:=by rw [size,←fixed];exact strict.monotone fits
  have nodes : Z.map Prod.snd=H:=(payload_spec L.P L.AP L.i L.w L.u L.c L.v adj.distinct).2.2
  have inherited : H.take L.g=L.P.take L.g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left wide,Nat.min_eq_left fits])
    intro j bound _
    have jg : j< L.g:=(List.length_take_le ..).trans_lt' bound
    have jp:=jg.trans_le fits
    have jh:=jg.trans_le wide
    have eqj:=expand_eq L.P r (.padding L.i L.w) strict jp
    have gap:=strict.add_le_nat (L.g-j) j
    rw [Nat.sub_add_cancel jg.le,fixed] at gap
    have low : j≤ r j:=strict.le_apply
    rw [show r j=j by omega] at eqj
    change H.getD j (.padding L.i L.w)=L.P.getD j (.padding L.i L.w) at eqj
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jp,List.getElem?_eq_getElem jh] using eqj
  have group : (Z.take L.g).map (fun z=> z.2.label)=firstPromotionGroup L := calc
    _ = ((Z.map Prod.snd).take L.g).map ParseTree.label := by simp [List.map_map,Function.comp_def]
    _ = (labels L.P).take L.g := by rw [nodes,inherited];simp [labels]
    _ = firstPromotionGroup L := probe.2.1
  simpa [payloadCounterInputs,slice,Z,Level.g,List.map_map,Function.comp_def] using
    congrArg (List.map (cntOf σ P.length)) group

theorem trained_counter_input_bounds {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (i : ℕ) (active : i< topIndex (seededBuild P T seed)) :
    let L:=lvl (seededBuild P T seed) i
    let v:=fun a=> val (cntOf σ P.length a)
    v (patternHead L)≤ T.length ∧ v L.u≤ T.length ∧ v L.v≤ T.length := by
  intro L v
  have dom:=(reachable_payload_domain P T seed hm mn hn i active 0 L.P L.AP (Or.inl ⟨rfl,rfl⟩)).2
  rw [trained_first_counter_inputs P T seed i active] at dom
  have mass : ((firstPromotionGroup L).map v).sum≤ T.length:=by simpa [List.map_map,Function.comp_def,v,L] using dom
  have bound (x : Label) (mem : x∈firstPromotionGroup L) : v x≤ T.length:=
    (List.single_le_sum (fun b _ => Nat.zero_le b) (v x) (List.mem_map.mpr ⟨x,mem,rfl⟩)).trans mass
  have pos : 0< L.c:=(discovered_at_level (seededF seed) (rawStr P) (rawStr T) i active).1
  constructor
  · apply bound;simp [firstPromotionGroup]
  constructor
  · apply bound;simp [firstPromotionGroup,Nat.ne_of_gt pos]
  · apply bound;simp [firstPromotionGroup]

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedLookupOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

private theorem lemma92SeedLookupOperands_select_word_tail {w : ℕ} (a b : BitVec w) (bpos : 0 < b.toNat)
    (safe : a.toNat+1 < 2^w) :
    let takeA := (1:BitVec w)/(a/b+1)
    (a*takeA+(b-1)*(1-takeA)).toNat=min a.toNat (b.toNat-1) := by
  have hw : 0 < w := by by_contra! z; have h:=Nat.eq_zero_of_le_zero z; subst w; simp at safe
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have quot : (a/b).toNat=a.toNat/b.toNat := BitVec.toNat_udiv
  have fit : a.toNat/b.toNat+1 < 2^w := (Nat.succ_le_succ (Nat.div_le_self ..)).trans_lt safe
  have den : (a/b+1).toNat=a.toNat/b.toNat+1 := by rw [BitVec.toNat_add,one,quot,Nat.mod_eq_of_lt fit]
  have diff : (b-1).toNat=b.toNat-1 := by
    have h : (1:BitVec w) ≤ b := by rw [BitVec.le_def,one]; omega
    rw [BitVec.toNat_sub_of_le h,one]
  dsimp only
  by_cases lt : a.toNat < b.toNat
  · have yes : (1:BitVec w)/(a/b+1)=1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv,one,den,Nat.div_eq_of_lt lt]
    rw [yes]
    simp only [mul_one,sub_self,mul_zero,add_zero,Nat.min_eq_left (show a.toNat ≤ b.toNat-1 by omega)]
  · have pos : 1 ≤ a.toNat/b.toNat := (Nat.le_div_iff_mul_le bpos).mpr (by omega)
    have no : (1:BitVec w)/(a/b+1)=0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv,one,den,Nat.div_eq_of_lt (by omega)]; rfl
    rw [no]
    simp only [mul_zero,sub_zero,mul_one,zero_add,diff,Nat.min_eq_right (show b.toNat-1 ≤ a.toNat by omega)]

theorem prepare_seed_lookup {Q : Program} {w index total g base : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < lookupOperands.length,Q[c.pc+j]?=lookupOperands[j]?.map Assignment.instr)
    (unit : c.mem 2=1) (idx : (c.mem 5).toNat=index) (count : (c.mem 6).toNat=total)
    (group : (c.mem 9).toNat=g) (ptr : (c.mem 7).toNat=base) (live : index < total)
    (positive : 0 < g) (space : 2*g < 2^w) (addrFit : base+index/g < 2^w) :
    let d := run Q ω c 14
    d.pc=c.pc+14 ∧ (d.mem 7).toNat=base+index/g ∧
      (d.mem 5).toNat=min (g-index%g-1) (total-index-1) ∧
      (∀ a, a∉({5,7,12,13,14,15,17} : Finset ℕ) → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ j ≤ 14,(run Q ω c j).written ⊆ c.written∪{5,7,12,13,14,15,17} := by
  let a := c.mem 9 - (c.mem 5 % c.mem 9) - 1
  let b := c.mem 6 - c.mem 5
  have hw : 0 < w := by by_contra! z; have h:=Nat.eq_zero_of_le_zero z; subst w; simp at space; omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have rem : (c.mem 5%c.mem 9).toNat=index%g := by rw [BitVec.toNat_umod,idx,group]
  have lt := Nat.mod_lt index positive
  have le₁ : c.mem 5%c.mem 9 ≤ c.mem 9 := by rw [BitVec.le_def,rem,group]; omega
  have left : (c.mem 9-(c.mem 5%c.mem 9)).toNat=g-index%g := by
    rw [BitVec.toNat_sub_of_le le₁,group,rem]
  have le₂ : (1:BitVec w) ≤ c.mem 9-(c.mem 5%c.mem 9) := by rw [BitVec.le_def,one,left]; omega
  have av : a.toNat=g-index%g-1 := by
    change (c.mem 9-(c.mem 5%c.mem 9)-1).toNat=_
    rw [BitVec.toNat_sub_of_le le₂,left,one]
  have le₃ : c.mem 5 ≤ c.mem 6 := by rw [BitVec.le_def,idx,count]; omega
  have bv : b.toNat=total-index := by
    change (c.mem 6-c.mem 5).toNat=_
    rw [BitVec.toNat_sub_of_le le₃,count,idx]
  have tail := lemma92SeedLookupOperands_select_word_tail a b (by omega) (by omega)
  rw [av,bv] at tail
  obtain ⟨pc,mem,inp,out,coin,writes⟩:=reg_circuit Q ω lookupOperands c site
  let d:=run Q ω c 14
  change d.mem=regEval lookupOperands c.mem at mem
  dsimp only
  refine ⟨pc,?_,?_,?_,inp,out,coin,?_⟩
  · change (d.mem 7).toNat=_
    rw [mem]
    simp [lookupOperands,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,BitVec.toNat_udiv,
      ptr,idx,group,Nat.mod_eq_of_lt addrFit]
  · let flag := (1:BitVec w)/(a/b+1)
    have calcMem : d.mem 5=a*flag+(b-1)*(1-flag) := by
      rw [mem]
      simp [regEval,lookupOperands,Assignment.apply,RegOp.eval,a,b,flag,unit]
    change (d.mem 5).toNat=_
    rw [calcMem]
    exact tail
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    change d.mem i=_
    rw [mem]
    simp [lookupOperands,regEval,Assignment.apply,Function.update_of_ne,hi.1,hi.2.1,hi.2.2.1,
      hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2]
  · intro j hj
    apply (PackedRAM.run_written_mono Q ω c hj).trans
    change d.written ⊆ _
    rw [show d.written=c.written∪regCells lookupOperands from writes]
    apply Finset.union_subset_union_right
    decide

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowDecode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

private theorem lemma92SeedRowDecode_horner_split (R : ℕ) (xs : List ℕ) (a b : ℕ) :
    xs.foldl (appendDigit R) (a+b) = xs.foldl (appendDigit R) a + b*R^xs.length := by
  induction xs generalizing a b with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons,List.length_cons]
    have step : appendDigit R (a+b) d=appendDigit R a d + b*R := by unfold appendDigit; ring
    rw [step,ih,pow_succ]; ring

private theorem lemma92SeedRowDecode_horner_lt (R : ℕ) (xs : List ℕ) (v u : ℕ) (hv : v< R^u)
    (bounds : ∀ d∈xs,d< R) : xs.foldl (appendDigit R) v< R^(u+xs.length) := by
  induction xs generalizing v u with
  | nil => simpa using hv
  | cons d ds ih =>
    have hd:=bounds d (by simp)
    have smaller : appendDigit R v d< R^(u+1) := by
      unfold appendDigit; rw [pow_succ]
      have:=Nat.mul_le_mul_right R (show v+1≤ R^u from hv)
      nlinarith
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ih (appendDigit R v d) (u+1) smaller (fun x hx => bounds x (by simp [hx]))

theorem extract_digit (R v d : ℕ) (after : List ℕ) (hd : d< R)
    (bounds : ∀ x∈after,x< R) :
    (after.foldl (appendDigit R) (v*R+d)/R^after.length)%R=d := by
  have positive : 0< R := by omega
  have divisor : 0< R^after.length := Nat.pow_pos positive
  have size : after.foldl (appendDigit R) 0< R^after.length := by
    simpa using lemma92SeedRowDecode_horner_lt R after 0 0 (by simp) bounds
  have e:=lemma92SeedRowDecode_horner_split R after 0 (v*R+d)
  rw [Nat.zero_add] at e
  rw [e,Nat.add_mul_div_right _ _ divisor,Nat.div_eq_of_lt size]
  simp [Nat.mod_eq_of_lt hd]

theorem Packed.fold_lower (s : Packed) (g R a : ℕ) (xs : List ℕ) (earlier : a< s.addr) :
    (xs.foldl (fun st d => st.push g R d) s).mem a=s.mem a := by
  induction xs generalizing s with
  | nil => rfl
  | cons d ds ih =>
    have mono : s.addr≤(s.push g R d).addr := by unfold Packed.push; split <;> simp
    rw [List.foldl_cons,ih _ (earlier.trans_le mono),Packed.push_mem,if_neg earlier.ne]

theorem Packed.decode_word (s : Packed) (g R d : ℕ) (before after rest : List ℕ)
    (hu : s.used< g) (hv : s.value< R^s.used)
    (bounds : ∀ x∈before++d::after,x< R)
    (fits : s.used+(before++d::after).length≤ g)
    (later : rest=[] ∨ s.used+(before++d::after).length=g) :
    let xs:=before++d::after
    let last:=(xs++rest).foldl (fun st x => st.push g R x) s
    (last.mem s.addr/R^after.length)%R=d := by
  let xs:=before++d::after
  let t:=xs.foldl (fun st x => st.push g R x) s
  have word : t.mem s.addr=xs.foldl (appendDigit R) s.value :=
    s.one_word g R xs (by simp [xs]) fits
  have stable : (rest.foldl (fun st x => st.push g R x) t).mem s.addr=t.mem s.addr := by
    rcases later with rfl|complete
    · rfl
    · obtain ⟨pos,low,used,_⟩:=s.fold_position g R xs hu hv bounds
      change g*t.addr+t.used=g*s.addr+s.used+xs.length at pos
      change s.addr≤ t.addr at low
      change t.used< g at used
      have diff : s.addr< t.addr := by
        by_contra! rev
        rw [le_antisymm rev low] at pos
        change s.used+xs.length=g at complete
        omega
      exact t.fold_lower g R s.addr rest diff
  dsimp only
  rw [List.foldl_append,stable,word]
  simp only [xs,List.foldl_append,List.foldl_cons]
  exact extract_digit R _ d after (bounds d (by simp)) (fun x hx => bounds x (by simp [hx]))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedDigitAddress -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem Packed.decode_at_index (s : Packed) (g R d : ℕ) (before after : List ℕ)
    (used : s.used < g) (value : s.value < R^s.used)
    (small : ∀ x ∈ before++d::after,x < R) :
    let index := s.used+before.length
    let address := s.addr+index/g
    let tail := min (g-index%g-1) after.length
    let last := (before++d::after).foldl (fun st x => st.push g R x) s
    (last.mem address/R^tail)%R=d := by
  intro index address tail last
  let st := before.foldl (fun a x => a.push g R x) s
  obtain ⟨offset,_,u,v⟩ := s.fold_position g R before used value (by
    intro x hx; exact small x (List.mem_append_left _ hx))
  change g*st.addr+st.used=g*s.addr+s.used+before.length at offset
  change st.used < g at u
  change st.value < R^st.used at v
  rw [Nat.add_assoc] at offset
  have aligned : g*st.addr+st.used=g*s.addr+index := offset
  have gp : 0 < g := by omega
  have loc : st.addr=address := by
    have div := congrArg (·/g) aligned
    simpa only [address,Nat.mul_add_div gp,Nat.div_eq_of_lt u,Nat.add_zero] using div
  have usedAt : st.used=index%g := by
    have md := congrArg (·%g) aligned
    simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt u] using md
  let free := g-st.used-1
  let ending := after.take free
  let later := after.drop free
  have size : ending.length=min free after.length := List.length_take
  have enough : st.used+([]++d::ending).length ≤ g := by
    simp only [List.nil_append,List.length_cons,size]; dsimp [free]; omega
  have stopped : later=[] ∨ st.used+([]++d::ending).length=g := by
    by_cases short : after.length ≤ free
    · exact Or.inl (List.drop_eq_nil_iff.mpr short)
    · right
      simp only [List.nil_append,List.length_cons,size,Nat.min_eq_left (Nat.le_of_not_le short)]
      dsimp [free]; omega
  have fields : ∀ x∈[]++d::ending,x < R := by
    intro x hx
    simp only [List.nil_append,List.mem_cons] at hx
    apply small x
    apply List.mem_append_right
    exact List.mem_cons.mpr (hx.imp_right (fun h => List.mem_of_mem_take h))
  have decoded := st.decode_word g R d [] ending later u v fields enough stopped
  have form : ([]++d::ending)++later=d::after := by
    simp [ending,later,List.take_append_drop]
  change ((([]++d::ending)++later).foldl _ st).mem st.addr/R^ending.length%R=d at decoded
  rw [form,loc,size] at decoded
  change ((before++d::after).foldl _ s).mem address/R^tail%R=d
  rw [List.foldl_append]
  simpa only [st,tail,free,usedAt] using decoded

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowAccess -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

private theorem lemma92SeedRowAccess_shift_loop {w : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=1)
    (hw : 0< w) (one : c.mem 2=1) (n : ℕ) (cnt : (c.mem 5).toNat=n) (cap : 2*n<2^w) :
    let d:=run getCode ω c (5*n+2)
    d.pc=6 ∧ (d.mem 3).toNat=(c.mem 3).toNat/(c.mem 16).toNat^n ∧
      d.mem 1=c.mem 1 ∧ d.mem 16=c.mem 16 := by
  induction n generalizing c with
  | zero =>
    have neg:=signed_zero (c.mem 5) hw (cnt ▸ cap)
    simp [run,Function.iterate_succ_apply',step,Config.assign,getCode,pc,one,neg,cnt]
  | succ n ih =>
    have flag:=signed_zero (c.mem 5) hw (cnt ▸ cap)
    let f:=c.assign 17 (c.mem 5-1)
    let d:={ (f.assign 3 (c.mem 3/c.mem 16)).assign 5 (c.mem 5-1) with pc:=1 }
    have advance : run getCode ω c 5=d := by
      simp [run,Function.iterate_succ_apply',step,Config.assign,getCode,pc,one,flag,cnt,f,d]
    have count : (d.mem 5).toNat=n := by
      change (c.mem 5-1).toNat=n
      have oneN : (1:BitVec w).toNat=1 := by simp [BitVec.toNat_one hw]
      have h : (1:BitVec w)≤ c.mem 5 := by rw [BitVec.le_def,oneN,cnt]; omega
      rw [BitVec.toNat_sub_of_le h,oneN,cnt]; omega
    have dd:=ih d rfl (by simp [d,f,Config.assign,one]) count (by omega)
    rw [show 5*(n+1)+2=5+(5*n+2) by omega,run_add,advance]
    obtain ⟨ep,num,p,r⟩:=dd
    have val : (d.mem 3).toNat=(c.mem 3).toNat/(c.mem 16).toNat := by
      simp [d,f,Config.assign,BitVec.toNat_udiv]
    have keepP : d.mem 1=c.mem 1 := by simp [d,f,Config.assign]
    have keepR : d.mem 16=c.mem 16 := by simp [d,f,Config.assign]
    refine ⟨ep,?_,p.trans keepP,r.trans keepR⟩
    rw [num,val,keepR,Nat.div_div_eq_div_mul,pow_succ']

theorem get_pair {w p : ℕ} [NeZero p] (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (hw : 0< w) (unit : c.mem 2=1) (prime : (c.mem 1).toNat=p) (radix : (c.mem 16).toNat=p*p)
    (n : ℕ) (cnt : (c.mem 5).toNat=n) (cap : 2*n<2^w) (xy : ZMod p×ZMod p)
    (encoded : ((c.mem (c.mem 7).toNat).toNat/(p*p)^n)%(p*p)=digit xy) :
    let d:=run getCode ω c (1+(5*n+2)+3)
    d.pc=9 ∧ (d.mem 3).toNat=xy.1.val ∧ (d.mem 4).toNat=xy.2.val := by
  let f:=c.assign 3 (c.mem (c.mem 7).toNat)
  have load : run getCode ω c 1=f := by simp [f,run,step,getCode,pc]
  let z:=run getCode ω f (5*n+2)
  obtain ⟨at6,value,pval,rval⟩:=lemma92SeedRowAccess_shift_loop ω f (by simp [f,Config.assign,pc]) hw
    (by simpa [f,Config.assign] using unit) n (by simpa [f,Config.assign] using cnt) cap
  have znum : (z.mem 3).toNat=((c.mem (c.mem 7).toNat).toNat/(p*p)^n) := by
    simpa [z,f,Config.assign,radix] using value
  change z.pc=6 at at6
  change z.mem 1=f.mem 1 at pval
  change z.mem 16=f.mem 16 at rval
  have zp : (z.mem 1).toNat=p := by rw [pval]; simpa [f,Config.assign] using prime
  have zr : (z.mem 16).toNat=p*p := by rw [rval]; simpa [f,Config.assign] using radix
  obtain ⟨dx,dy⟩:=digit_decodes xy
  rw [run_add,run_add,load]
  change (run getCode ω z 3).pc=9 ∧ ((run getCode ω z 3).mem 3).toNat=xy.1.val ∧
    ((run getCode ω z 3).mem 4).toNat=xy.2.val
  simp [run,Function.iterate_succ_apply',step,Config.assign,getCode,at6,znum,zp,zr,encoded,dx,dy,
    BitVec.toNat_umod,BitVec.toNat_udiv]

theorem get_charge {w : ℕ} (ω : Tape w) (c : Config w) (t : ℕ) :
    (run getCode ω c t).written⊆c.written∪{3,4,5,17} := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I h; simp only [getCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedPairLookup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem read_pair_from_history {Q : Program} {entry w p : ℕ} [NeZero p] (ω : Tape w)
    (c : Config w) (codeAt : AtBoundary Q getCode entry 9) (pc : c.pc=entry)
    (s : Packed) (g : ℕ) (before after : List (ZMod p×ZMod p)) (xy : ZMod p×ZMod p)
    (used : s.used < g) (value : s.value < (p*p)^s.used) (group : 2*g < 2^w)
    (unit : c.mem 2=1) (prime : (c.mem 1).toNat=p) (radix : (c.mem 16).toNat=p*p) :
    let index := s.used+before.length
    let address := s.addr+index/g
    let tail := min (g-index%g-1) after.length
    let total := (before++xy::after).foldl (fun st z => st.push g (p*p) (digit z)) s
    (c.mem 7).toNat=address → (c.mem 5).toNat=tail → (c.mem address).toNat=total.mem address →
    ∃ t, let d := run Q ω c t
      d.pc=entry+9 ∧ (d.mem 3).toNat=xy.1.val ∧ (d.mem 4).toNat=xy.2.val ∧
        ∀ j ≤ t,(run Q ω c j).written ⊆ c.written∪{3,4,5,17} := by
  intro index address tail total pointer skip heap
  have encoded := s.decode_at_index g (p*p) (digit xy) (before.map digit) (after.map digit) used value (by
    intro d hd
    simp only [List.mem_append,List.mem_map,List.mem_cons] at hd
    rcases hd with ⟨z,_,rfl⟩|rfl|⟨z,_,rfl⟩ <;> exact digit_lt _)
  have stored : (total.mem address/(p*p)^tail)%(p*p)=digit xy := by
    simpa only [total,address,index,tail,List.length_map,←List.map_cons,←List.map_append,List.foldl_map] using encoded
  have gp : 0 < g := by omega
  have hw : 0 < w := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst w; simp at group; omega
  have shift : 2*tail < 2^w := by dsimp [tail]; omega
  let z := {c with pc:=0}
  let n := 1+(5*tail+2)+3
  obtain ⟨endPc,a,b⟩ := get_pair ω z rfl hw unit prime radix tail skip shift xy (by
    simpa only [z,pointer,heap] using stored)
  let last := run getCode ω z n
  have done : Reach getCode ω z last := ⟨n,rfl⟩
  obtain ⟨t,lastAt,stepEq⟩ := inline_to_halt codeAt (by decide) (by decide) ω z last done endPc
  have start : atBase entry z=c := by cases c; subst entry; rfl
  rw [start] at lastAt stepEq
  refine ⟨t,?_⟩
  dsimp only
  rw [lastAt]
  refine ⟨congrArg (entry+·) endPc,a,b,?_⟩
  intro j hj
  rw [stepEq j hj]
  exact get_charge ω z j

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedIndexedLookup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem read_indexed_pair_at_word {w p : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (c : Config w) (pc : c.pc=pre.length) (s : Packed) (g : ℕ)
    (before after : List (ZMod p×ZMod p)) (xy : ZMod p×ZMod p)
    (start : s.used=0) (value : s.value=0) (high : 18 ≤ s.addr)
    (positive : 0 < g) (room : 2*g < 2^w) (endFit : s.addr+before.length/g < 2^w)
    (unit : c.mem 2=1) (prime : (c.mem 1).toNat=p) (radix : (c.mem 16).toNat=p*p)
    (idx : (c.mem 5).toNat=before.length) (count : (c.mem 6).toNat=before.length+1+after.length)
    (ptr : (c.mem 7).toNat=s.addr) (factor : (c.mem 9).toNat=g) :
    let Q := pre++indexedLookupCode pre.length++post
    let final := (before++xy::after).foldl (fun st z => st.push g (p*p) (digit z)) s
    ((c.mem (s.addr+before.length/g)).toNat=final.mem (s.addr+before.length/g)) →
    ∃ t, let d := run Q ω c t
      d.pc=pre.length+23 ∧ (d.mem 3).toNat=xy.1.val ∧ (d.mem 4).toNat=xy.2.val ∧
      ∀ h ≤ t,(run Q ω c h).written ⊆ c.written∪Finset.range 18 := by
  intro Q final heap
  let front := lookupOperands.map Assignment.instr
  let body := (getCode.take 9).map (offsetInstr (pre.length+14))
  have split : Q=pre++front++body++post := by simp only [Q,indexedLookupCode,front,body,List.append_assoc]
  have prep : ∀ j < lookupOperands.length,Q[c.pc+j]?=lookupOperands[j]?.map Assignment.instr := by
    intro j hj
    rw [pc,split]
    simpa only [List.append_assoc,front,List.getElem?_map] using inline_append pre front (body++post) j (by simpa [front] using hj)
  have scan : AtBoundary Q getCode (pre.length+14) 9 := by
    have pLen : (pre++front).length=pre.length+14 := by rw [List.length_append]; rfl
    have h := atBoundary_append (pre++front) getCode post 9 (by decide)
    rw [pLen] at h
    simpa only [split,body,List.append_assoc] using h
  let a := run Q ω c 14
  obtain ⟨loc,addr,tail,preserved,_,_,_,footA⟩ := prepare_seed_lookup ω c prep unit idx count factor ptr
    (by omega) positive room endFit
  have active : s.used < g := by omega
  have represent : s.value < (p*p)^s.used := by simp [start,value]
  have address : s.addr ≤ s.addr+before.length/g := Nat.le_add_right .. 
  have intact (j : ℕ) (hj : 18 ≤ j) : a.mem j=c.mem j := by
    apply preserved
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have lastAt : (a.mem (s.addr+before.length/g)).toNat=final.mem (s.addr+before.length/g) :=
    (congrArg BitVec.toNat (intact _ (high.trans address))).trans heap
  obtain ⟨t,exit,vx,vy,footB⟩ := read_pair_from_history ω a scan (loc.trans (congrArg (·+14) pc))
    s g before after xy active represent room ((preserved 2 (by decide)).trans unit)
    ((congrArg BitVec.toNat (preserved 1 (by decide))).trans prime)
    ((congrArg BitVec.toNat (preserved 16 (by decide))).trans radix)
    (by simpa only [start,Nat.zero_add] using addr)
    (by simpa only [start,Nat.zero_add,show before.length+1+after.length-before.length-1=after.length by omega] using tail)
    (by simpa only [start,Nat.zero_add] using lastAt)
  have lowA : ({5,7,12,13,14,15,17} : Finset ℕ) ⊆ Finset.range 18 := by decide
  have lowB : ({3,4,5,17} : Finset ℕ) ⊆ Finset.range 18 := by decide
  refine ⟨14+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨exit.trans (by omega),vx,vy,?_⟩
  intro j hj
  apply (PackedRAM.run_written_mono Q ω c hj).trans
  rw [run_add]
  exact (footB t le_rfl).trans (Finset.union_subset ((footA 14 le_rfl).trans (Finset.union_subset_union_right lowA))
    (lowB.trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRecordPairStore -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof HashProof PackedRAM CounterProof

theorem store_record_pair {w base off q D : ℕ} (pre post : Program)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=pre.length)
    (row : Fin D→ℕ×ℕ) (r : Fin D)
    (first : (c.mem 3).toNat=(row r).1) (second : (c.mem 4).toNat=(row r).2)
    (small : (row r).1 < 2^q) (hw : 0 < w) (fits : 2*q ≤ w)
    (width : (c.mem 20).toNat=w) (area : (c.mem 21).toNat=base)
    (dest : (c.mem 22).toNat=off+q*(2*r.val)) (shift : (c.mem 23).toNat=q)
    (safe : 24 ≤ base) (cap : base+(off+q*(2*r.val))/w+1 < 2^w) :
    let Q := pre++recordPairCode++post
    let pos := off+q*(2*r.val)
    let d := run Q ω c 32
    d.pc=pre.length+32 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ side : Bool, ∀ j < q, readBit d.mem base (off+q*(2*r.val+side.toNat)+j)=
        counterSeedBit row q (q*(2*r.val+side.toNat)+j)) ∧
      (∀ j,j < pos ∨ pos+2*q ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      ∀ j ≤ 32,(run Q ω c j).written ⊆ c.written∪Finset.range 16∪putFieldCells base pos w := by
  intro Q pos d
  let ops := recordPairOperands.map Assignment.instr
  have start : ∀ j < recordPairOperands.length,Q[c.pc+j]?=recordPairOperands[j]?.map Assignment.instr := by
    intro j hj
    rw [pc]
    simpa only [Q,recordPairCode,ops,List.append_assoc,List.getElem?_map] using
      inline_append pre ops (putFieldCode++post) j (by simpa [ops] using hj)
  let a := run Q ω c 6
  obtain ⟨pcA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω recordPairOperands c start
  change a.mem=regEval recordPairOperands c.mem at memA
  have packed : a.mem 15=(c.mem 4 <<< q) ||| (c.mem 3) := by
    rw [memA]; simp [recordPairOperands,regEval,Assignment.apply,RegOp.eval,shift]
  have args : (a.mem 1).toNat=pos ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧
      (a.mem 4).toNat=2*q := by
    have room : q+q < 2^w := (show q+q ≤ w by omega).trans_lt Nat.lt_two_pow_self
    rw [memA]
    simp [recordPairOperands,regEval,Assignment.apply,RegOp.eval,width,area,dest,shift,pos,
      BitVec.toNat_add,Nat.mod_eq_of_lt room,Nat.two_mul]
  have old (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
    have other : a.mem (base+j/w)=c.mem (base+j/w) := by
      have h : 24 ≤ base+j/w := safe.trans (Nat.le_add_right ..)
      rw [memA]
      simp [recordPairOperands,regEval,Assignment.apply,Function.update_of_ne (by omega : base+j/w ≠ 4),
        Function.update_of_ne (by omega : base+j/w ≠ 3),Function.update_of_ne (by omega : base+j/w ≠ 2),
        Function.update_of_ne (by omega : base+j/w ≠ 1),Function.update_of_ne (by omega : base+j/w ≠ 15)]
    simp [readBit,other]
  have place : ∀ j < 26,Q[a.pc+j]?=putFieldCode[j]? := by
    intro j hj
    have len : (pre++ops).length=c.pc+6 := by rw [pc,List.length_append]; rfl
    have eqn := inline_append (pre++ops) putFieldCode post j (by change j < 26; exact hj)
    rw [show a.pc=c.pc+6 from pcA]
    rw [len] at eqn
    simpa only [Q,recordPairCode,ops,List.append_assoc] using eqn
  obtain ⟨pcD,inD,outD,curD,bits,_,foot⟩ := inline_packed_field_store place ω a rfl hw fits
    args.1 args.2.1 args.2.2.1 args.2.2.2 (by omega) cap
  have all : d=run Q ω a 26 := run_add Q ω c 6 26
  rw [all]
  refine ⟨pcD.trans (by rw [show a.pc=c.pc+6 from pcA,pc]),inD.trans inA,outD.trans outA,curD.trans curA,?_,?_,?_⟩
  · intro side j hj
    rw [counter_seed_coordinate row r side hj,bits,packed]
    have bitRoom : q+j < w := by omega
    cases side
    · simp only [Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,if_false]
      rw [show off+q*(2*r.val)+j=pos+j by rfl,if_pos (by omega),Nat.add_sub_cancel_left]
      simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_or,hj,BitVec.getLsbD,first]
    · simp only [Bool.toNat_true,Nat.mul_add,Nat.mul_one,if_true]
      rw [show off+(q*(2*r.val)+q)+j=pos+(q+j) by dsimp [pos]; omega,
        if_pos (by omega),Nat.add_sub_cancel_left]
      have zero : (c.mem 3).getLsbD (q+j)=false := Nat.testBit_lt_two_pow
        (first ▸ small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q j)))
      rw [BitVec.getLsbD_or,zero,Bool.or_false,BitVec.getLsbD_shiftLeft]
      simp only [bitRoom,decide_true,show ¬q+j < q by omega,decide_false,Bool.not_false,
        Bool.true_and,Nat.add_sub_cancel_left]
      exact congrArg (fun z : ℕ => z.testBit j) second
  · intro j hj
    rw [bits,if_neg (by omega)]; exact old j
  · intro j hj
    apply (run_written_mono Q ω c hj).trans
    change d.written ⊆ _
    rw [all]
    apply (foot 26 le_rfl).trans
    apply Finset.union_subset_union_left
    change a.written ⊆ _
    rw [show a.written=c.written∪regCells recordPairOperands from wrA]
    apply Finset.union_subset_union_right
    decide

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedPairTransfer -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem transfer_seed_pair_at_word {w p D q base off : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (c : Config w) (pc : c.pc=pre.length) (s : Packed) (g : ℕ)
    (before after : List (ZMod p×ZMod p)) (row : Fin D→ZMod p×ZMod p) (r : Fin D)
    (start : s.used=0) (empty : s.value=0) (high : 18 ≤ s.addr)
    (gp : 0 < g) (room : 2*g < 2^w) (cap : s.addr+before.length/g < 2^w)
    (unit : c.mem 2=1) (prime : (c.mem 1).toNat=p) (radix : (c.mem 16).toNat=p*p)
    (idx : (c.mem 5).toNat=before.length) (total : (c.mem 6).toNat=before.length+1+after.length)
    (ptr : (c.mem 7).toNat=s.addr) (factor : (c.mem 9).toNat=g)
    (small : (row r).1.val < 2^q) (fits : 2*q ≤ w) (width : (c.mem 20).toNat=w)
    (area : (c.mem 21).toNat=base) (destination : (c.mem 22).toNat=off+q*(2*r.val))
    (shift : (c.mem 23).toNat=q) (recordHigh : 24 ≤ base) (recordFit : base+(off+q*(2*r.val))/w+1 < 2^w) :
    let Q := pre++indexedLookupCode pre.length++(recordPairCode++post)
    let last := (before++row r::after).foldl (fun st z => st.push g (p*p) (digit z)) s
    let pos := off+q*(2*r.val)
    ((c.mem (s.addr+before.length/g)).toNat=last.mem (s.addr+before.length/g)) →
    ∃ t, let d := run Q ω c t
      d.pc=pre.length+55 ∧
      (∀ side : Bool, ∀ j < q, readBit d.mem base (off+q*(2*r.val+side.toNat)+j)=
        counterSeedBit (fun k => ((row k).1.val,(row k).2.val)) q (q*(2*r.val+side.toNat)+j)) ∧
      (∀ j,j < pos ∨ pos+2*q ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      ∀ u ≤ t,(run Q ω c u).written ⊆ c.written∪Finset.range 18∪putFieldCells base pos w := by
  intro Q last pos heap
  let z : Config w := {c with written:=∅}
  have prior : withPriorWrites c.written z=c := by simp [z,withPriorWrites]
  have replay (t : ℕ) : run Q ω c t=withPriorWrites c.written (run Q ω z t) := by
    conv_lhs => rw [←prior]
    exact run_prior Q ω _ _ t
  obtain ⟨t,loc,x,y,look⟩ := read_indexed_pair_at_word pre (recordPairCode++post) ω z pc s g before after
    (row r) start empty high gp room cap unit prime radix idx total ptr factor heap
  let a := run Q ω c t
  have actual : a=withPriorWrites c.written (run Q ω z t) := replay t
  have own : (run Q ω z t).written ⊆ Finset.range 18 := by simpa only [z,Finset.empty_union] using look t le_rfl
  have intact (j : ℕ) (hj : 18 ≤ j) : a.mem j=c.mem j := by
    rw [actual]
    exact run_mem_of_unwritten Q ω z t j (fun h => (Nat.not_lt_of_ge hj) (Finset.mem_range.mp (own h)))
  have aFoot : a.written ⊆ c.written∪Finset.range 18 := by
    rw [actual]
    exact Finset.union_subset (own.trans Finset.subset_union_right) Finset.subset_union_left
  let prefixCode := pre++indexedLookupCode pre.length
  have len : prefixCode.length=pre.length+23 := by rw [show prefixCode=pre++indexedLookupCode pre.length from rfl,List.length_append]; rfl
  have hw : 0 < w := by by_contra! h; have h' := Nat.eq_zero_of_le_zero h; subst w; simp at room; omega
  have atStore : a.pc=prefixCode.length := by rw [actual,len]; exact loc
  have gotX : (a.mem 3).toNat=(row r).1.val := actual ▸ x
  have gotY : (a.mem 4).toNat=(row r).2.val := actual ▸ y
  have view (j : ℕ) (hj : 18 ≤ j) : (a.mem j).toNat=(c.mem j).toNat := congrArg BitVec.toNat (intact j hj)
  obtain ⟨pcD,_,_,_,packed,frame,foot⟩ := store_record_pair prefixCode post ω a atStore
    (fun k => ((row k).1.val,(row k).2.val)) r gotX gotY small hw fits
    ((view 20 (by decide)).trans width) ((view 21 (by decide)).trans area)
    ((view 22 (by decide)).trans destination) ((view 23 (by decide)).trans shift) recordHigh recordFit
  have same : prefixCode++recordPairCode++post=Q := by simp only [prefixCode,Q,List.append_assoc]
  rw [same] at pcD packed frame foot
  refine ⟨t+32,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨pcD.trans (by rw [len]),packed,?_,?_⟩
  · intro j hj
    rw [frame j hj]
    exact congrArg (fun v : BitVec w => v.getLsbD (j%w)) (intact (base+j/w) ((show 18 ≤ base by omega).trans (Nat.le_add_right ..)))
  · intro u hu
    apply (run_written_mono Q ω c hu).trans
    rw [run_add]
    apply (foot 32 le_rfl).trans
    apply Finset.union_subset_union_left
    exact Finset.union_subset aFoot ((Finset.range_mono (by decide : 16 ≤ 18)).trans Finset.subset_union_right)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedPrefixInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem extend_seed_image {w q D base off : ℕ} (row : Fin D → ℕ × ℕ) (r : Fin D)
    {old new : Config w}
    (prior : ∀ j < q*(2*r.val),readBit old.mem base (off+j)=counterSeedBit row q j)
    (pair : ∀ side : Bool, ∀ j < q,
      readBit new.mem base (off+q*(2*r.val+side.toNat)+j)=
        counterSeedBit row q (q*(2*r.val+side.toNat)+j))
    (frame : ∀ j, j < off+q*(2*r.val) ∨ off+q*(2*r.val)+2*q ≤ j →
        readBit new.mem base j=readBit old.mem base j) :
    ∀ j < q*(2*(r.val+1)),readBit new.mem base (off+j)=counterSeedBit row q j := by
  intro j bound
  let first := q*(2*r.val)
  have upper : j < first+q+q := by
    simpa only [first,Nat.mul_add,Nat.mul_one,Nat.mul_two,Nat.add_assoc] using bound
  by_cases earlier : j < first
  · exact (frame _ (Or.inl (Nat.add_lt_add_left earlier off))).trans (prior _ earlier)
  by_cases left : j < first+q
  · have atBit := pair false (j-first) (by omega)
    simp only [Bool.toNat_false,Nat.add_zero] at atBit
    have place : first+(j-first)=j := by omega
    change readBit new.mem base (off+first+(j-first))=counterSeedBit row q (first+(j-first)) at atBit
    simpa only [Nat.add_assoc,place] using atBit
  · have atBit := pair true (j-(first+q)) (by omega)
    simp only [Bool.toNat_true,Nat.mul_add,Nat.mul_one] at atBit
    have place : first+q+(j-(first+q))=j := by omega
    have addr : off+(first+q)+(j-(first+q))=off+j := by omega
    change readBit new.mem base (off+(first+q)+(j-(first+q)))=counterSeedBit row q ((first+q)+(j-(first+q))) at atBit
    simpa only [place,addr] using atBit

theorem transfer_seed_prefix {w p D q base off : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (c : Config w) (pc : c.pc=pre.length) (s : Packed) (g : ℕ)
    (before after : List (ZMod p×ZMod p)) (row : Fin D→ZMod p×ZMod p) (r : Fin D)
    (start : s.used=0) (empty : s.value=0) (high : 18 ≤ s.addr)
    (gp : 0 < g) (room : 2*g < 2^w) (cap : s.addr+before.length/g < 2^w)
    (unit : c.mem 2=1) (prime : (c.mem 1).toNat=p) (radix : (c.mem 16).toNat=p*p)
    (idx : (c.mem 5).toNat=before.length) (total : (c.mem 6).toNat=before.length+1+after.length)
    (ptr : (c.mem 7).toNat=s.addr) (factor : (c.mem 9).toNat=g)
    (small : (row r).1.val < 2^q) (fits : 2*q ≤ w) (width : (c.mem 20).toNat=w)
    (area : (c.mem 21).toNat=base) (destination : (c.mem 22).toNat=off+q*(2*r.val))
    (shift : (c.mem 23).toNat=q) (recordHigh : 24 ≤ base) (recordFit : base+(off+q*(2*r.val))/w+1 < 2^w) :
    let Q := pre++indexedLookupCode pre.length++(recordPairCode++post)
    let last := (before++row r::after).foldl (fun st z => st.push g (p*p) (digit z)) s
    let pos := off+q*(2*r.val)
    ((c.mem (s.addr+before.length/g)).toNat=last.mem (s.addr+before.length/g)) →
    (∀ j < q*(2*r.val),readBit c.mem base (off+j)=
      counterSeedBit (fun k => ((row k).1.val,(row k).2.val)) q j) →
    ∃ t, let d := run Q ω c t
      d.pc=pre.length+55 ∧
      (∀ j < q*(2*(r.val+1)),readBit d.mem base (off+j)=
        counterSeedBit (fun k => ((row k).1.val,(row k).2.val)) q j) ∧
      (∀ j,j < off ∨ off+q*(2*(r.val+1)) ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      ∀ u ≤ t,(run Q ω c u).written ⊆ c.written∪Finset.range 18∪putFieldCells base pos w := by
  intro Q last pos src prior
  obtain ⟨t,loc,installed,rest,charge⟩ := transfer_seed_pair_at_word pre post ω c pc s g before after row r
    start empty high gp room cap unit prime radix idx total ptr factor small fits width area destination shift
    recordHigh recordFit src
  refine ⟨t,loc,extend_seed_image _ r prior installed rest,?_,charge⟩
  intro j hj
  apply rest
  rcases hj with before|after
  · exact Or.inl (before.trans_le (Nat.le_add_right ..))
  · refine Or.inr ?_
    simpa only [pos,Nat.mul_add,Nat.mul_one,Nat.mul_two,Nat.two_mul,Nat.add_assoc] using after

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCopyLoopControl -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem CopyRegs.frame {w i left p total addr g base off q first : ℕ} {m n : ℕ → BitVec w}
    (a : CopyRegs m i left p total addr g base off q first)
    (eq : ∀ j, 60 ≤ j → j ≤ 70 → n j=m j) : CopyRegs n i left p total addr g base off q first := by
  rcases a with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
  constructor <;> rw [eq _ (by decide) (by decide)] <;> assumption

theorem copy_operands {w i left p total addr g base off q first : ℕ} {P : Program}
    (ω : Tape w) (a : Config w) (regs : CopyRegs a.mem i left p total addr g base off q first)
    (site : ∀ j < copyArgOps.length,P[a.pc+j]?=copyArgOps[j]?.map Assignment.instr)
    (radix : p*p < 2^w) (idx : first+i < 2^w) (twice : 2*i < 2^w) (pos : off+q*(2*i)<2^w) :
    let b := run P ω a 13
    b.pc=a.pc+13 ∧ CopyArgs b.mem i p total addr g base off q first ∧
    (∀ j,24≤ j → b.mem j=a.mem j) ∧ b.written ⊆ a.written∪Finset.range 24 := by
  obtain ⟨pc,mem,_,_,_,foot⟩ := reg_circuit P ω copyArgOps a site
  let b := run P ω a 13
  change b.mem=regEval copyArgOps a.mem at mem
  change b.written=a.written∪regCells copyArgOps at foot
  have cells : regCells copyArgOps ⊆ Finset.range 24 := by decide
  have mid : q*(2*i)<2^w := by omega
  refine ⟨pc,?_,?_,by rw [foot];exact Finset.union_subset_union_right cells⟩
  · rw [mem]
    constructor <;> simp [regEval,copyArgOps,Assignment.apply,RegOp.eval,BitVec.toNat_add,BitVec.toNat_mul,
      regs.prime,regs.index,regs.initialIndex,regs.totalSize,regs.source,regs.factor,regs.width,regs.record,regs.offset,
      regs.bits,Nat.mod_eq_of_lt radix,Nat.mod_eq_of_lt idx,←Nat.two_mul,Nat.mod_eq_of_lt twice,Nat.mod_eq_of_lt mid,
      Nat.mod_eq_of_lt pos]
  · intro j hj
    rw [mem]
    exact regEval_preserves _ _ _ (fun h => Nat.not_lt_of_ge hj (Finset.mem_range.mp (cells h)))

theorem copy_advance {w i left p total addr g base off q first : ℕ} {P : Program}
    (ω : Tape w) (a : Config w) (regs : CopyRegs a.mem i (left+1) p total addr g base off q first)
    (site : ∀ j < copyNextOps.length,P[a.pc+j]?=copyNextOps[j]?.map Assignment.instr)
    (hw : 0 < w) (next : i+1 < 2^w) :
    let b := run P ω a 3
    b.pc=a.pc+3 ∧ CopyRegs b.mem (i+1) left p total addr g base off q first ∧
    (∀ j,71≤ j → b.mem j=a.mem j) ∧ b.written ⊆ a.written∪Finset.range 71 := by
  obtain ⟨pc,mem,_,_,_,foot⟩ := reg_circuit P ω copyNextOps a site
  let b:=run P ω a 3
  change b.mem=regEval copyNextOps a.mem at mem
  change b.written=a.written∪regCells copyNextOps at foot
  have cells : regCells copyNextOps ⊆ Finset.range 71 := by decide
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
  have leq : (1 : BitVec w) ≤ a.mem 61 := by rw [BitVec.le_def,one,regs.remaining];omega
  refine ⟨pc,?_,?_,by rw [foot];exact Finset.union_subset_union_right cells⟩
  · rw [mem]
    constructor
    · change (a.mem 60+1).toNat=i+1
      rw [BitVec.toNat_add,one,regs.index,Nat.mod_eq_of_lt next]
    · change (a.mem 61-1).toNat=left
      rw [BitVec.toNat_sub_of_le leq,one,regs.remaining]
      omega
    · exact regs.prime
    · exact regs.totalSize
    · exact regs.source
    · exact regs.factor
    · exact regs.width
    · exact regs.record
    · exact regs.offset
    · exact regs.bits
    · exact regs.initialIndex
  · intro j hj
    rw [mem]
    exact regEval_preserves _ _ _ (fun h => Nat.not_lt_of_ge hj (Finset.mem_range.mp (cells h)))

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.TrainedCounterMachine -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport SeedRow

theorem trained_parent_counter_machine {σ K w e : ℕ} {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (npos : 3≤ T.length) (alphabet : σ≤ T.length^K) (word : 2048*(K+1)*ell T.length≤ w)
    (i : ℕ) (active : i< topIndex (seededBuild P T seed))
    (site : ParentLoopAt Q e) (coins : ℕ→BitVec w) (start : Config w) (pc : start.pc=e)
    (row : let L:=lvl (seededBuild P T seed) i
      ParentRow start (kCnt σ P.length) L.c
        (cntOf σ P.length (patternHead L)) (cntOf σ P.length L.u) (cntOf σ P.length L.v)) :
    let next:=lvl (seededBuild P T seed) (i+1)
    ∃ z,ParentSegment Q coins start z ∧ z.pc=e+78 ∧
      ((z.mem 8).toNat,(z.mem 9).toNat)=cntOf σ P.length (patternHead next) ∧
      (z.mem 5).toNat=kCnt σ P.length := by
  let L:=lvl (seededBuild P T seed) i
  let n:=T.length
  let b:=ell n
  let h:=Nat.clog 2 (L.c+2)
  let t:=h-1
  let k:=kCnt σ P.length
  have σpos : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have span : L.c+2≤ L.P.length:=(adjacent (seededF seed) (rawStr P) (rawStr T) i active).span
  have dims : L.P.length≤ P.length+1:=by simpa only [L,seededBuild,rawStr,List.length_map] using
    (dimensions (seededF seed) (rawStr P) (rawStr T) i active.le).2.2
  have small : L.c≤ P.length:=by omega
  have frame:=first_record_address_bounds hm mn npos σpos alphabet small word
  have klog : k≤4*bigL σ P.length:=Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have kfit : k+1<2^w:=by dsimp [bigL] at klog;omega
  have bp : 1≤ b:=le_max_left _ _
  have bword : 2*b< w := by
    have wide : 2048*((K+1)*b)≤ w:=by simpa only [Nat.mul_assoc] using word
    have room : b≤(K+1)*b:=Nat.le_mul_of_pos_left _ (by omega)
    omega
  have nb : n+1≤2^b := (Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hb : h≤ b:=Nat.clog_le_of_le_pow (by change L.c+2≤2^b;change P.length≤ n at mn;omega)
  have hp : 0< h:=Nat.clog_pos (by decide) (by omega)
  have ht : t+1=h:=by dsimp [t];omega
  have lo : 2^t< L.c+2:=(Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp (by change t< h;omega)
  have hi : L.c+2≤2^(t+1):=ht.symm ▸ Nat.le_pow_clog (by decide : 1<2) _
  have fit : 2^(t+1)*n<2^w:=calc
    _ ≤ 2^b*2^b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (ht ▸ hb)) (by omega)
    _ = 2^(2*b) := by rw [←pow_add];congr 1;omega
    _ < _ := Nat.pow_lt_pow_right (by decide) bword
  obtain ⟨la,lb,ld⟩:=trained_counter_input_bounds P T seed hm mn hn i active
  obtain ⟨z,seg,out,pair,prec⟩:=parent_counter_loop site coins kfit t L.c n _ _ _ start pc row lo hi
    (by omega) fit la lb ld
  refine ⟨z,seg,out,?_,prec⟩
  rw [trained_parent_counter P T seed i active]
  exact pair

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingProbeState -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_probe_frame {w : ℕ} (enc : Label → BitVec w) {c d : Config w}
    (q : Probe) (mem : ∀ j, j∈({0,1,2,3,6} : Finset ℕ) → d.mem j=c.mem j)
    (rep : trainingProbeRep enc c q) : trainingProbeRep enc d q := by
  have h0 := mem 0 (by decide)
  have h1 := mem 1 (by decide)
  have h2 := mem 2 (by decide)
  have h3 := mem 3 (by decide)
  have h6 := mem 6 (by decide)
  cases q <;> simpa only [trainingProbeRep,h0,h1,h2,h3,h6] using rep

end ExactPatternStream.MachineProof
end

/- Stage.ReachableCodes -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem expand_coded (σ m i w : ℕ) (S : List ParseTree) (ρ : ℕ→ℕ) (h : ∀ z∈S,Coded σ m i z.label) :
    ∀ z∈expand S ρ (.padding i w),Coded σ m i z.label := by
  intro z hz
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
  split
  · rename_i a he
    have ha:=List.mem_of_find?_eq_some he; simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact .marker i

private theorem lemma92ReachableCodes_parents_coded {σ m : ℕ} (ω : Seeds σ m) (i w c : ℕ) (u v : Label) (S : List ParseTree)
    (A : List Bool) (h : ∀ z∈S,Coded σ m i z.label) (d : ℕ)
    (sized : ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,
      WeightProof.Accurate σ m d z ∧ wt z.leaves≤2^bigL σ m) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,Coded σ m (i+1) z.label := by
  let H:=paddedNodes S A i w u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  intro z hz
  obtain ⟨acc,small⟩:=sized z hz
  change z∈(List.range (Z.length/g)).map (fun j => parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
  have span : (j+1)*g≤ Z.length := (Nat.mul_le_mul_right g (List.mem_range.mp hj)).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  let X:=G.map (fun a => a.2.label)
  have len : X.length=g := by simp [X,G,slice,Nat.add_mul] at span ⊢; omega
  have legal : ∀ l∈X,Coded σ m i l := by
    intro l hl; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have ha' : a∈Z:=List.mem_of_mem_drop (List.mem_of_mem_take ha)
    exact expand_coded σ m i w S _ h _ (List.of_mem_zip ha').2
  have keylen : (keyOf σ m i X).length=g*levelBits σ m i := (key_width X legal).trans (by rw [len])
  let z:=sumK (kCnt σ m) (X.map (cntOf σ m))
  have hlower : val z≤ wt (parentNode (seededF ω) i u v c G).leaves := by exact_mod_cast acc.2.1
  have hf:=counter_fields (show IsCounter (kCnt σ m) z from acc.1) (hlower.trans small)
  exact Coded.node (HashProof.hash_width _ _ _ _ keylen) hf.1 hf.2

set_option maxHeartbeats 600000 in
theorem levels_coded {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    (∀ z∈L.P,Coded σ P.length j z.label) ∧ ∀ z∈L.T,Coded σ P.length j z.label := by
  let m:=P.length
  let B:=seededBuild P T ω
  have hs : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have:=List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩:=WeightProof.initial_ok σ m (rawStr P) (rawStr T)
  have ha:=WeightProof.levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true)
    _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have accur (r : ℕ) (hr : r≤ topIndex B) :=
    ha r (hr.trans_lt hlast)
  have start (S : List (Fin σ)) : ∀ z∈(rawStr S).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
    intro z hz; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha; exact .raw b.isLt
  induction j with
  | zero =>
    have hP : ∀ z∈ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact .guard
      · exact start P _ hz
    unfold seededBuild build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨hP,start T⟩
  | succ j ih =>
    let L:=lvl B j
    let D:=lvl B (j+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) j (show j< topIndex B from hj)
    have ind : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j (Nat.le_of_lt hj)).1
    obtain ⟨pc,tc⟩:=ih (Nat.le_of_lt hj)
    have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) (j+1) hj
    have width:=level_width_bound P T ω hm (j+1) hj
    have small (z : ParseTree) (hz : z.leaves.length=D.w) : wt z.leaves≤2^bigL σ m :=
      (List.length_filter_le _ _).trans (hz.le.trans width)
    have raw:=accur (j+1) hj
    change Adjacent (seededF ω) L D at adj
    change (∀ z∈L.P,Coded σ m j z.label) at pc
    change (∀ z∈L.T,Coded σ m j z.label) at tc
    have pnext:=adj.next.pat
    have tnext:=adj.next.txt
    change D.P=_ at pnext; change D.T=_ at tnext
    change (∀ z∈D.P,Coded σ m (j+1) z.label) ∧ ∀ z∈D.T,Coded σ m (j+1) z.label
    rw [←ind] at pc tc ⊢
    constructor
    · rw [pnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.P L.AP pc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←pnext] at hz; exact ⟨raw.1 z hz,small z (shape.1.width z hz)⟩
    · rw [tnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.T L.AT tc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←tnext] at hz; exact ⟨raw.2 z hz,small z (shape.2.width z hz)⟩

end ExactPatternStream.SoundProof
end

/- Stage.TrainedProbeCounter -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

private theorem lemma92TrainedProbeCounter_trained_probe_counter_layout {Q : Program} {e : ℕ}
    (site : ∀ j<110,Q[e+j]?=(trainedProbeCounterCode e)[j]?) :
    (∀ j<17,Q[e+j]?=trainedCounterFieldOps[j]?.map Assignment.instr) ∧
    (∀ j<5,Q[e+17+j]?=(trainedValueOps 81)[j]?.map Assignment.instr) ∧
    (∀ j<5,Q[e+22+j]?=(trainedValueOps 82)[j]?.map Assignment.instr) ∧
    (∀ j<5,Q[e+27+j]?=(trainedValueOps 83)[j]?.map Assignment.instr) ∧ ParentLoopAt Q (e+32) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj;rw [site j (by omega)];interval_cases j <;> rfl
  · intro j hj;rw [Nat.add_assoc,site (17+j) (by omega)];interval_cases j <;> rfl
  · intro j hj;rw [Nat.add_assoc,site (22+j) (by omega)];interval_cases j <;> rfl
  · intro j hj;rw [Nat.add_assoc,site (27+j) (by omega)];interval_cases j <;> rfl
  · apply parent_loop_layout
    intro j hj
    rw [Nat.add_assoc,site (32+j) (by omega),trainedProbeCounterCode,
      List.getElem?_append_right (by change 32≤32+j;omega)]
    congr 1
    change 32+j-32=j
    omega

theorem trained_probe_labels_coded {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (i : ℕ) (active : i< topIndex (seededBuild P T seed)) :
    let L:=lvl (seededBuild P T seed) i
    Coded σ P.length i (patternHead L) ∧ Coded σ P.length i L.u ∧ Coded σ P.length i L.v := by
  intro L
  have found:=discovered_at_level (seededF seed) (rawStr P) (rawStr T) i active
  have pre : (labels L.P).take L.g=firstPromotionGroup L:=found.2.1
  have pos : 0< L.c:=found.1
  have coded (x : Label) (h : x∈firstPromotionGroup L) : Coded σ P.length i x:=by
    rw [←pre] at h
    obtain ⟨tree,mem,rfl⟩:=List.mem_map.mp (List.mem_of_mem_take h : x∈labels L.P)
    exact (levels_coded P T seed hm i active.le).1 tree mem
  refine ⟨coded _ ?_,coded _ ?_,coded _ ?_⟩ <;> simp [firstPromotionGroup,Nat.ne_of_gt pos]

theorem locked_probe_parent_counter {σ K w e : ℕ} {Q : Program} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (npos : 3≤ T.length) (alphabet : σ≤ T.length^K)
    (word : 2048*(K+1)*ell T.length≤ w) (i : ℕ) (active : i+1< topIndex (seededBuild P T seed))
    (coins : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (site : ∀ j<110,Q[e+j]?=(trainedProbeCounterCode e)[j]?)
    (hash : (c.mem 141).toNat=hashB σ P.length) (size : (c.mem 75).toNat=Nat.clog 2 (P.length+σ))
    (probe : let L:=lvl (seededBuild P T seed) (i+1)
      trainingProbeRep (packedLabelWord w σ P.length (i+1)) c (.fixed (patternHead L) L.u L.c L.v)) :
    let next:=lvl (seededBuild P T seed) (i+1+1)
    ∃ z,ParentSegment Q coins c z ∧ z.pc=e+110 ∧
      ((z.mem 8).toNat,(z.mem 9).toNat)=cntOf σ P.length (patternHead next) ∧
      (z.mem 5).toNat=kCnt σ P.length := by
  let m:=P.length
  let B:=seededBuild P T seed
  let L:=lvl B (i+1)
  let enc:=packedLabelWord w σ m (i+1)
  have fixed : c.mem 6=enc (patternHead L) ∧ c.mem 3=1 ∧ c.mem 1=enc L.u ∧
      c.mem 2=BitVec.ofNat w L.c ∧ c.mem 0=enc L.v:=probe
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have positive : 0< bigL σ m:=by
    have h:=Nat.clog_pos (by decide : 1<2) (show 1< m+σ by dsimp [m];omega)
    unfold bigL;omega
  have fit (j : ℕ) : levelBits σ m j≤ w:=(seeded_label_word_fits K T.length m σ j mn npos hn σpos alphabet).trans
    ((Nat.mul_le_mul_right _ (by omega : 2*(64*(K+1)+33)≤2048*(K+1))).trans word)
  have span : L.c+2≤ L.P.length:=(adjacent (seededF seed) (rawStr P) (rawStr T) (i+1) active).span
  have dims : L.P.length≤ m+1:=by
    simpa only [L,B,m,seededBuild,rawStr,List.length_map] using
      (dimensions (seededF seed) (rawStr P) (rawStr T) (i+1) active.le).2.2
  have eb : ell T.length≤ w:=by
    have a : ell T.length≤(K+1)*ell T.length:=Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_assoc] at word;omega
  have safe : T.length<2^w:=lt_of_lt_of_le (by
    have h : T.length+1≤2^ell T.length:=(Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    omega : T.length<2^ell T.length) (Nat.pow_le_pow_right (by decide) eb)
  have countFit : L.c<2^w:=by change m≤ T.length at mn;omega
  obtain ⟨G,U,V⟩:=trained_probe_labels_coded P T seed hm (i+1) active
  obtain ⟨gBound,uBound,vBound⟩:=trained_counter_input_bounds P T seed hm mn hn (i+1) active
  obtain ⟨entry,headCode,runCode,endCode,loop⟩:=lemma92TrainedProbeCounter_trained_probe_counter_layout site
  let d:=run Q coins c 17
  obtain ⟨cd,atD,fields,g,u,v,cn⟩:=trained_counter_fields coins c pc entry positive (fit 1) hash size
  let a:=run Q coins d 5
  obtain ⟨da,atA,fieldsA,av,fa⟩:=trained_decode_value coins d atD 81 (by decide) (by decide)
    (patternHead L) headCode fields G (fit (i+1)) (gBound.trans_lt safe) (g.trans fixed.1)
  let b:=run Q coins a 5
  obtain ⟨ab,atB,fieldsB,bv,fb⟩:=trained_decode_value coins a atA 82 (by decide) (by decide)
    L.u runCode fieldsA U (fit (i+1)) (uBound.trans_lt safe)
    ((fa 82 (by decide) (by decide) (by decide)).trans (u.trans fixed.2.2.1))
  let p:=run Q coins b 5
  obtain ⟨bp,atP,fieldsP,pv,fp⟩:=trained_decode_value coins b atB 83 (by decide) (by decide)
    L.v endCode fieldsB V (fit (i+1)) (vBound.trans_lt safe)
    ((fb 83 (by decide) (by decide) (by decide)).trans
      ((fa 83 (by decide) (by decide) (by decide)).trans (v.trans fixed.2.2.2.2)))
  have clen : (p.mem 80).toNat=L.c:=by
    rw [fp 80 (by decide) (by decide) (by decide),fb 80 (by decide) (by decide) (by decide),
      fa 80 (by decide) (by decide) (by decide),cn,fixed.2.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFit]
  have left : (p.mem 81).toNat=val (cntOf σ m (patternHead L)):=by
    rw [fp 81 (by decide) (by decide) (by decide),fb 81 (by decide) (by decide) (by decide)];exact av
  have mid : (p.mem 82).toNat=val (cntOf σ m L.u):=by rw [fp 82 (by decide) (by decide) (by decide)];exact bv
  obtain ⟨z,pz,atZ,pair,pr⟩:=trained_parent_counter_machine P T seed hm mn hn npos alphabet word (i+1) active
    loop coins p atP ⟨fieldsP.precision,clen,left,mid,pv⟩
  exact ⟨z,(((cd.trans da).trans ab).trans bp).trans pz,atZ,pair,pr⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterPack -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem first_counter_pack {e w σ m : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (site : ∀ i<6,Q[e+i]?=parentPackOps[i]?.map Assignment.instr) (y : List Bool) (v : ℕ×ℕ)
    (coded : Coded σ m 1 (.node y v true)) (fit : levelBits σ m 1≤ w)
    (hash : (c.mem 41).toNat=(BitVec.ofBoolListBE y).toNat) (pair : ((c.mem 8).toNat,(c.mem 9).toNat)=v)
    (mw : (c.mem 0).toNat=kCnt σ m+1) (ew : (c.mem 10).toNat=expBits σ m) (one : c.mem 6=1) :
    let d:=run Q ω c 6
    ParentSegment Q ω c d ∧ d.pc=e+6 ∧ d.mem 37=packedLabelWord w σ m 1 (.node y v true) := by
  intro d
  obtain ⟨seg,loc,mem⟩:=parent_register_ops ω c pc parentPackOps site (by decide)
  have cap : (codeLabel σ m 1 (.node y v true)).length≤ w := (code_width coded).trans_le fit
  obtain ⟨hm,he⟩ : v.1<2^(kCnt σ m+1) ∧ v.2<2^expBits σ m := by cases coded;exact ⟨by assumption,by assumption⟩
  let Y:=(BitVec.ofBoolListBE y).toNat
  let M:=2^(kCnt σ m+1)
  let E:=2^expBits σ m
  let A:=Y*M+v.1
  let B:=A*E+v.2
  have value : (packedLabelWord w σ m 1 (.node y v true)).toNat=B*2+1 := by
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le cap]
    exact positive_label_value 0 y v true hm he
  have bound : B*2+1<2^w := value ▸ (packedLabelWord w σ m 1 (.node y v true)).isLt
  have ba : A≤ B := (Nat.le_mul_of_pos_right A (Nat.two_pow_pos _)).trans (Nat.le_add_right ..)
  have ym : Y*M≤ A := Nat.le_add_right .. 
  have ae : A*E≤ B := Nat.le_add_right ..
  let pre:=c.mem 41 <<< (c.mem 0).toNat
  let mid:=pre+c.mem 8
  let part:=mid <<< (c.mem 10).toNat
  let finalWord:=part+c.mem 9
  have preN : pre.toNat=Y*M := by rw [BitVec.toNat_shiftLeft,hash,mw,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show Y*M<2^w by omega)]
  have midN : mid.toNat=A := by rw [BitVec.toNat_add,preN,show (c.mem 8).toNat=v.1 from congrArg Prod.fst pair,Nat.mod_eq_of_lt (show A<2^w by omega)]
  have partN : part.toNat=A*E := by rw [BitVec.toNat_shiftLeft,midN,ew,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show A*E<2^w by omega)]
  have finalN : finalWord.toNat=B := by rw [BitVec.toNat_add,partN,show (c.mem 9).toNat=v.2 from congrArg Prod.snd pair,Nat.mod_eq_of_lt (show B<2^w by omega)]
  refine ⟨seg,loc,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show d.mem=regEval parentPackOps c.mem from mem]
  change (finalWord+finalWord+c.mem 6).toNat=_
  have hw : 0 < w := by cases w <;> simp_all
  rw [BitVec.toNat_add,BitVec.toNat_add,finalN,one,show (1 : BitVec w).toNat=1 from BitVec.toNat_one hw,value,
    show B+B=B*2 by omega,Nat.mod_eq_of_lt (by omega : B*2<2^w),Nat.mod_eq_of_lt bound]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentPack -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem trained_count_pack {w σ m e : ℕ} {Q : Program} (coins : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (site : ∀ j<24,Q[e+j]?=trainedPackCode[j]?) (y : List Bool) (v : ℕ×ℕ)
    (coded : Coded σ m 1 (.node y v true)) (fit : levelBits σ m 1≤ w) (positive : 0< bigL σ m)
    (hashWidth : (c.mem 141).toNat=hashB σ m) (size : (c.mem 75).toNat=Nat.clog 2 (m+σ))
    (hash : (c.mem 41).toNat=(BitVec.ofBoolListBE y).toNat) (pair : ((c.mem 8).toNat,(c.mem 9).toNat)=v) :
    ∃ z,ParentSegment Q coins c z ∧ z.pc=e+24 ∧ z.mem 37=packedLabelWord w σ m 1 (.node y v true) := by
  have fieldSite : ∀ j<17,Q[e+j]?=trainedCounterFieldOps[j]?.map Assignment.instr:=by
    intro j hj;rw [site j (by omega)];interval_cases j <;> rfl
  let d:=run Q coins c 17
  obtain ⟨cd,atD,fields,_,_,_,_⟩:=trained_counter_fields coins c pc fieldSite positive fit hashWidth size
  have dmem : d.mem=regEval trainedCounterFieldOps c.mem:=
    (parent_register_ops coins c pc trainedCounterFieldOps fieldSite (by decide)).2.2
  have keep8 : d.mem 8=c.mem 8:=by rw [dmem];rfl
  have keep9 : d.mem 9=c.mem 9:=by rw [dmem];rfl
  let setter : List Assignment:=[⟨.add,0,5,6⟩]
  have setSite : ∀ j<1,Q[e+17+j]?=setter[j]?.map Assignment.instr:=by
    intro j hj;rw [Nat.add_assoc,site (17+j) (by omega)];interval_cases j <;> rfl
  let p:=run Q coins d 1
  obtain ⟨dp,atP,pmem⟩:=parent_register_ops coins d atD setter setSite (by decide)
  change p.mem=regEval setter d.mem at pmem
  have hp : 0< w:=by simp [levelBits,bCnt] at fit;omega
  have kcap : kCnt σ m+1<2^w:=by have wn : w<2^w:=Nat.lt_two_pow_self;simp [levelBits,bCnt] at fit;omega
  have mw : (p.mem 0).toNat=kCnt σ m+1:=by
    rw [pmem];change (d.mem 5+d.mem 6).toNat=_
    rw [BitVec.toNat_add,fields.precision,fields.one,show (1 : BitVec w).toNat=1 from BitVec.toNat_one hp,
      Nat.mod_eq_of_lt kcap]
  have ew : (p.mem 10).toNat=expBits σ m:=by rw [pmem];exact fields.exponent
  have unit : p.mem 6=1:=by rw [pmem];exact fields.one
  have dig : (p.mem 41).toNat=(BitVec.ofBoolListBE y).toNat:=by
    rw [pmem];change (d.mem 41).toNat=_;rw [cd.frame 41 (by decide)];exact hash
  have pv : ((p.mem 8).toNat,(p.mem 9).toNat)=v:=by
    rw [pmem];change ((d.mem 8).toNat,(d.mem 9).toNat)=v;rw [keep8,keep9];exact pair
  have site6 : ∀ j<6,Q[e+18+j]?=parentPackOps[j]?.map Assignment.instr:=by
    intro j hj;rw [Nat.add_assoc,site (18+j) (by omega)];interval_cases j <;> rfl
  obtain ⟨pz,endPC,packed⟩:=first_counter_pack coins p atP site6 y v coded fit dig pv mw ew unit
  exact ⟨_,(cd.trans dp).trans pz,endPC,packed⟩

theorem promoted_head_fields {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (hm : 1≤ P.length)
    (i : ℕ) (active : i< topIndex (seededBuild P T seed)) :
    let L:=lvl (seededBuild P T seed) i
    let D:=lvl (seededBuild P T seed) (i+1)
    let y:=(seededF seed L.i L.u L.v L.c (firstPromotionGroup L)).1
    let count:=cntOf σ P.length (patternHead D)
    patternHead D=.node y count true ∧ Coded σ P.length 1 (.node y count true) := by
  intro L D y count
  let r:=seededF seed L.i L.u L.v L.c (firstPromotionGroup L)
  have headEq : patternHead D=.node r.1 r.2.1 r.2.2:=trained_parent_head P T seed i active
  have flag:=every_pattern_head_active P T seed (i+1) active
  change alphaOf (patternHead D)=true at flag
  rw [headEq] at flag
  change r.2.2=true at flag
  have cnt : count=r.2.1:=by dsimp only [count];rw [headEq];rfl
  have label : patternHead D=.node y count true:=by rw [headEq,flag,cnt]
  refine ⟨label,?_⟩
  have first:=(promotion_at_level (seededF seed) (rawStr P) (rawStr T) i active).2.1
  change D.P.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) at first
  have good : Coded σ P.length (i+1) (patternHead D):=by
    cases hp : D.P with
    | nil => simp [hp] at first
    | cons t ts =>
      have legal := (levels_coded P T seed hm (i+1) active).1 t (show t∈D.P by simp [hp])
      simpa [patternHead,labels,hp] using legal
  rw [label] at good
  cases good with
  | node hy hm he => exact Coded.node hy hm he

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedFullParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem locked_probe_full_parent {σ K w e : ℕ} {Q : Program} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (npos : 3≤ T.length) (alphabet : σ≤ T.length^K)
    (word : 2048*(K+1)*ell T.length≤ w) (i : ℕ) (active : i+1< topIndex (seededBuild P T seed))
    (coins : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (site : ∀ j<134,Q[e+j]?=(trainedFullParentCode e)[j]?)
    (hash : (c.mem 141).toNat=hashB σ P.length) (size : (c.mem 75).toNat=Nat.clog 2 (P.length+σ))
    (probe : let L:=lvl (seededBuild P T seed) (i+1)
      trainingProbeRep (packedLabelWord w σ P.length (i+1)) c (.fixed (patternHead L) L.u L.c L.v))
    (digest : let L:=lvl (seededBuild P T seed) (i+1)
      (c.mem 41).toNat=(BitVec.ofBoolListBE (seededF seed L.i L.u L.v L.c (firstPromotionGroup L)).1).toNat) :
    let D:=lvl (seededBuild P T seed) (i+1+1)
    ∃ z,ParentSegment Q coins c z ∧ z.pc=e+134 ∧ z.mem 37=packedLabelWord w σ P.length (i+1+1) (patternHead D) := by
  let m:=P.length
  let L:=lvl (seededBuild P T seed) (i+1)
  let D:=lvl (seededBuild P T seed) (i+1+1)
  let y:=(seededF seed L.i L.u L.v L.c (firstPromotionGroup L)).1
  let v:=cntOf σ m (patternHead D)
  have first : ∀ j<110,Q[e+j]?=(trainedProbeCounterCode e)[j]?:=by
    intro j hj;rw [site j (by omega),trainedFullParentCode,List.getElem?_append_left (by change j<110;exact hj)]
  have last : ∀ j<24,Q[e+110+j]?=trainedPackCode[j]?:=by
    intro j hj;rw [Nat.add_assoc,site (110+j) (by omega),trainedFullParentCode,
      List.getElem?_append_right (by change 110≤110+j;omega)]
    congr 1;change 110+j-110=j;omega
  obtain ⟨p,cp,atP,pair,_⟩:=locked_probe_parent_counter P T seed hm mn hn npos alphabet word i active
    coins c pc first hash size probe
  obtain ⟨label,code⟩:=promoted_head_fields P T seed hm (i+1) active
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have positive : 0< bigL σ m:=by
    have h:=Nat.clog_pos (by decide : 1<2) (show 1< m+σ by dsimp [m];omega)
    unfold bigL;omega
  have fit : levelBits σ m 1≤ w:=(seeded_label_word_fits K T.length m σ 1 mn npos hn σpos alphabet).trans
    ((Nat.mul_le_mul_right _ (by omega : 2*(64*(K+1)+33)≤2048*(K+1))).trans word)
  obtain ⟨z,pz,endPC,result⟩:=trained_count_pack coins p atP last y v code fit positive
    ((congrArg BitVec.toNat (cp.frame 141 (by decide))).trans hash)
    ((congrArg BitVec.toNat (cp.frame 75 (by decide))).trans size)
    ((congrArg BitVec.toNat (cp.frame 41 (by decide))).trans digest) pair
  refine ⟨z,cp.trans pz,endPC,?_⟩
  change z.mem 37=packedLabelWord w σ m (i+1+1) (patternHead D)
  rw [label,result]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeaderEncode -/
section
namespace ExactPatternStream.PackedRAM
open ImplementationProof

private theorem lemma92CountHeaderEncode_reverse_count_step {w j : ℕ} (x acc : BitVec w) (hj : j< w) :
    (((acc <<< 1) ||| (x &&& 1))).getLsbD j =
      if j=0 then x.getLsbD 0 else acc.getLsbD (j-1) := by
  have pos : 0< w := by omega
  cases j <;> simp [hj] <;> rw [BitVec.getLsbD_eq_getElem (by omega)]

theorem reverse_count_bits {w : ℕ} (d : ℕ) (x acc : BitVec w) (j : ℕ) (hj : j< w) :
    (reverseCountBits d x acc).getLsbD j =
      if j< d then x.getLsbD (d-1-j) else acc.getLsbD (j-d) := by
  induction d generalizing x acc j with
  | zero => simp [reverseCountBits]
  | succ d ih =>
    rw [reverseCountBits,ih _ _ j hj]
    by_cases low : j< d
    · rw [if_pos low,if_pos (by omega : j< d+1),BitVec.getLsbD_ushiftRight]
      congr 1 <;> omega
    · rw [if_neg low,lemma92CountHeaderEncode_reverse_count_step _ _ (by omega : j-d< w)]
      by_cases last : j=d
      · subst j
        simp
      · rw [if_neg (by omega : j-d≠0),if_neg (by omega : ¬j< d+1)]
        congr 1 <;> omega

private theorem lemma92CountHeaderEncode_count_mask {w : ℕ} (d j : ℕ) (hd : d< w) :
    ((((1:BitVec w) <<< d)-1)).getLsbD j = decide (j< d) := by
  have pos : 0< w := by omega
  have fit : 2^d<2^w := Nat.pow_lt_pow_right (by decide) hd
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one pos
  have shift : ((1:BitVec w) <<< d).toNat=2^d := by
    rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt fit]
  have sub : (((1:BitVec w) <<< d)-1).toNat=2^d-1 := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def,shift,one]
      exact Nat.one_le_two_pow),shift,one]
  change (((1:BitVec w) <<< d)-1).toNat.testBit j=_
  rw [sub,Nat.testBit_two_pow_sub_one]

private theorem lemma92CountHeaderEncode_count_header_at (c j : ℕ) :
    let d := Nat.clog 2 (c+2)
    (countHeader c)[j]?.getD false =
      if j< d then true else if j=d then false
      else if j<2*d+1 then c.testBit (d-1-(j-(d+1))) else false := by
  let d := Nat.clog 2 (c+2)
  have shape : countHeader c=List.replicate d true++(false::natBits d c) := by
    simp [countHeader,d,List.append_assoc]
  dsimp only
  change (countHeader c)[j]?.getD false =
    if j< d then true else if j=d then false
    else if j<2*d+1 then c.testBit (d-1-(j-(d+1))) else false
  rw [shape]
  by_cases first : j< d
  · rw [List.getElem?_append_left (by simpa using first),if_pos first]
    simp [List.getElem?_replicate,first]
  · have after : (List.replicate d true).length≤ j := by simpa using Nat.le_of_not_gt first
    rw [List.getElem?_append_right after,List.length_replicate,if_neg first]
    by_cases separator : j=d
    · simp [separator]
    · have offset : j-d=(j-(d+1))+1 := by omega
      rw [if_neg separator,offset,List.getElem?_cons_succ]
      by_cases binary : j<2*d+1
      · have hj : j-(d+1)< d := by omega
        have rev := List.getElem?_eq_getElem (l:=(List.range d).reverse) (by simpa using hj)
        simp [natBits,List.getElem?_map,rev,List.getElem_reverse,hj,binary]
      · have late : (natBits d c).length≤ j-(d+1) := by simp [natBits]; omega
        simp [List.getElem?_eq_none late,binary]

theorem count_header_word_bit {w c : ℕ} (x : BitVec w) (value : x.toNat=c)
    (fits : (countHeader c).length≤ w) (j : ℕ) (hj : j< w) :
    (countHeaderWord (Nat.clog 2 (c+2)) x).getLsbD j=(countHeader c)[j]?.getD false := by
  let d := Nat.clog 2 (c+2)
  have width : 2*d+1≤ w := by simpa [countHeader_len,d] using fits
  rw [lemma92CountHeaderEncode_count_header_at]
  change (countHeaderWord d x).getLsbD j=
    if j< d then true else if j=d then false
    else if j<2*d+1 then c.testBit (d-1-(j-(d+1))) else false
  have eval (i : ℕ) (hi : i< w) : (reverseCountBits d x 0).getLsbD i=
      if i< d then c.testBit (d-1-i) else false := by
    rw [reverse_count_bits _ _ _ i hi]
    simp [BitVec.getLsbD, value]
  rw [countHeaderWord,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,lemma92CountHeaderEncode_count_mask _ _ (by omega)]
  by_cases first : j< d
  · simp [first,show ¬d+1≤ j by omega]
  · by_cases separator : j=d
    · subst j; simp
    · have noEarly : ¬j< d+1 := by omega
      have cond : j-(d+1)< d ↔ j<2*d+1 := by omega
      rw [eval (j-(d+1)) (by omega)]
      simp [hj,first,separator,noEarly,cond]

end ExactPatternStream.PackedRAM
end

/- Stage.CountHeaderBuildRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

private theorem lemma92CountHeaderBuildRAM_build_header_init {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (d : ℕ) (width : (c.mem 10).toNat=d) :
    lemma92CountHeaderBuildRAM_BuildHeaderLoop (run buildCountHeaderCode ω c 4) d d (c.mem 12) 0 := by
  constructor <;> simp [buildCountHeaderCode,run,Function.iterate_succ_apply',step,pc,Config.assign,width]

private theorem lemma92CountHeaderBuildRAM_build_header_gate {w d s : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (x acc : BitVec w) (h : lemma92CountHeaderBuildRAM_BuildHeaderLoop c d s x acc) (hw : 0< w) (fit : 2*s<2^w) :
    run buildCountHeaderCode ω c 2 =
      {c.assign 46 (c.mem 44-c.mem 8) with pc:=if s=0 then 12 else 6} := by
  let a := c.assign 46 (c.mem 44-c.mem 8)
  have first : step buildCountHeaderCode ω c=a := by
    simp [step,h.pc,buildCountHeaderCode,a]
  have at5 : a.pc=5 := by simp [a,Config.assign,h.pc]
  have sign : (c.mem 44-c.mem 8).msb=decide (s=0) := by
    rw [h.unit,header_zero_test hw _ (by rwa [h.left]),h.left]
  have flag : (a.mem 46).msb=decide (s=0) := by
    simpa [a,Config.assign] using sign
  have second : step buildCountHeaderCode ω a={a with pc:=if s=0 then 12 else 6} := by
    simp only [step,at5,buildCountHeaderCode,List.getElem?_cons_succ,List.getElem?_cons_zero,flag]
    by_cases e : s=0 <;> simp [e,at5]
  rw [show 2=1+1 by decide,run_succ,run_succ,run_zero,first,second]

private theorem lemma92CountHeaderBuildRAM_build_header_more {w d s : ℕ} (ω : ℕ → BitVec w) (c : Config w) (x acc : BitVec w)
    (h : lemma92CountHeaderBuildRAM_BuildHeaderLoop c d (s+1) x acc) (hw : 0< w) (fit : 2*(s+1)<2^w) :
    lemma92CountHeaderBuildRAM_BuildHeaderLoop (run buildCountHeaderCode ω c 8) d s (x >>> 1)
      ((acc <<< 1) ||| (x &&& 1)) := by
  have one : (c.mem 8).toNat=1 :=
    (congrArg BitVec.toNat h.unit).trans (BitVec.toNat_one hw)
  have sub : (c.mem 44-c.mem 8).toNat=s := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one,h.left]; omega),h.left,one]
    omega
  let mid := {c.assign 46 (c.mem 44-c.mem 8) with pc:=6}
  have gate : run buildCountHeaderCode ω c 2=mid := by
    rw [lemma92CountHeaderBuildRAM_build_header_gate ω c x acc h hw fit]
    simp [mid]
  rw [show 8=2+6 by decide,run_add,gate]
  have loc : mid.pc=6 := rfl
  have unit : mid.mem 8=1 := by simp [mid,Config.assign,h.unit]
  have param : (mid.mem 10).toNat=d := by simp [mid,Config.assign,h.width]
  have remain : (mid.mem 46).toNat=s := by simp [mid,Config.assign,sub]
  have xmem : mid.mem 43=x := by simp [mid,Config.assign,h.value]
  have amem : mid.mem 45=acc := by simp [mid,Config.assign,h.accumulator]
  have norm : 1%2^w=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  constructor <;>
    simp [buildCountHeaderCode,run,Function.iterate_succ_apply',step,loc,Config.assign,unit,param,remain,
      xmem,amem,norm]

private theorem lemma92CountHeaderBuildRAM_build_header_loop {w d : ℕ} (ω : ℕ → BitVec w)
    (hw : 0< w) (s : ℕ) (c : Config w) (x acc : BitVec w)
    (h : lemma92CountHeaderBuildRAM_BuildHeaderLoop c d s x acc) (fit : 2*s<2^w) :
    let z := run buildCountHeaderCode ω c (8*s+2)
    z.pc=12 ∧ z.mem 8=1 ∧ (z.mem 10).toNat=d ∧ z.mem 45=reverseCountBits s x acc := by
  induction s generalizing c x acc with
  | zero =>
    change (run buildCountHeaderCode ω c 2).pc=12 ∧ _
    rw [lemma92CountHeaderBuildRAM_build_header_gate ω c x acc h hw fit]
    simp [Config.assign,h.unit,h.width,h.accumulator,reverseCountBits]
  | succ s ih =>
    have next := lemma92CountHeaderBuildRAM_build_header_more ω c x acc h hw fit
    dsimp only
    rw [show 8*(s+1)+2=8+(8*s+2) by omega,run_add,reverseCountBits]
    exact ih _ _ _ next (by omega)

private theorem lemma92CountHeaderBuildRAM_build_header_finish {w d : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=12)
    (hw : 0< w) (unit : c.mem 8=1) (width : (c.mem 10).toNat=d)
    (fit : 2*d+1≤ w) :
    let z := run buildCountHeaderCode ω c 6
    z.pc=18 ∧ (z.mem 4).toNat=2*d+1 ∧
      z.mem 15=(c.mem 45 <<< (d+1)) ||| (((1:BitVec w) <<< d)-1) := by
  have small : d+1<2^w := (show d+1≤ w by omega).trans_lt Nat.lt_two_pow_self
  have all : 2*d+1<2^w := fit.trans_lt Nat.lt_two_pow_self
  have one : (c.mem 8).toNat=1 :=
    (congrArg BitVec.toNat unit).trans (BitVec.toNat_one hw)
  have adv : (c.mem 10+c.mem 8).toNat=d+1 := by
    rw [BitVec.toNat_add,width,one,Nat.mod_eq_of_lt small]
  have final : (c.mem 10+c.mem 8+c.mem 10).toNat=2*d+1 := by
    rw [BitVec.toNat_add,adv,width,Nat.mod_eq_of_lt (by omega)]
    omega
  let z := run buildCountHeaderCode ω c 6
  have exec : z.pc=18 ∧ z.mem 4=c.mem 10+c.mem 8+c.mem 10 ∧
      z.mem 15=(c.mem 45 <<< (c.mem 10+c.mem 8).toNat) |||
        ((c.mem 8 <<< (c.mem 10).toNat)-c.mem 8) := by
    simp [z,buildCountHeaderCode,run,Function.iterate_succ_apply',step,Config.assign,pc]
  refine ⟨exec.1,(congrArg BitVec.toNat exec.2.1).trans final,?_⟩
  rw [exec.2.2,adv,width,unit]

set_option maxHeartbeats 1500000 in

theorem build_count_header {w count : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (value : (c.mem 12).toNat=count) (width : (c.mem 10).toNat=Nat.clog 2 (count+2))
    (fits : (countHeader count).length≤ w) :
    let d := Nat.clog 2 (count+2)
    let z := run buildCountHeaderCode ω c (12+8*d)
    z.pc=18 ∧ (z.mem 4).toNat=(countHeader count).length ∧
      ∀ j<(countHeader count).length,(z.mem 15).getLsbD j=(countHeader count)[j]?.getD false := by
  let d := Nat.clog 2 (count+2)
  have fit : 2*d+1≤ w := by simpa [countHeader_len,d] using fits
  have hw : 0< w := by omega
  have small : 2*d<2^w := (show 2*d≤ w by omega).trans_lt Nat.lt_two_pow_self
  let mid := run buildCountHeaderCode ω c 4
  have b := lemma92CountHeaderBuildRAM_build_header_init ω c pc d width
  obtain ⟨endPc,one,bits,reversed⟩ := lemma92CountHeaderBuildRAM_build_header_loop ω hw d mid (c.mem 12) 0 b small
  let stop := run buildCountHeaderCode ω mid (8*d+2)
  obtain ⟨pc',len,encoded⟩ := lemma92CountHeaderBuildRAM_build_header_finish ω stop endPc hw one bits fit
  dsimp only
  change (run buildCountHeaderCode ω c (12+8*d)).pc=18 ∧ _
  rw [show 12+8*d=(4+(8*d+2))+6 by omega,run_add,run_add]
  refine ⟨pc',len.trans (countHeader_len count).symm,?_⟩
  intro j hj
  rw [encoded,reversed]
  exact count_header_word_bit (c.mem 12) value fits j (hj.trans_le fits)

private theorem lemma92CountHeaderBuildRAM_build_header_written (I : Instr) (h : I ∈ buildCountHeaderCode) :
    WritesWithin buildCountHeaderCells I := by
  simp only [buildCountHeaderCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin,buildCountHeaderCells]

private theorem lemma92CountHeaderBuildRAM_build_header_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run buildCountHeaderCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ a∉buildCountHeaderCells,d.mem a=c.mem a := by
  have once (z : Config w) : let d := step buildCountHeaderCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
        ∀ a∉buildCountHeaderCells,d.mem a=z.mem a := by
    cases fetch : buildCountHeaderCode[z.pc]? with
    | none => simp [step,fetch]
    | some I =>
      have code := List.mem_of_getElem? fetch
      simp only [buildCountHeaderCode,List.mem_cons,List.not_mem_nil,or_false] at code
      have quiet (a : ℕ) (outside : a∉buildCountHeaderCells) :
          a≠4 ∧ a≠8 ∧ a≠15 ∧ a≠43 ∧ a≠44 ∧ a≠45 ∧ a≠46 ∧ a≠47 := by
        simpa [buildCountHeaderCells] using outside
      rcases code with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,fetch,Config.assign] <;> first
          | intro a ha; obtain ⟨h4,h8,h15,h43,h44,h45,h46,h47⟩ := quiet a ha
            simp [Function.update_of_ne,h4,h8,h15,h43,h44,h45,h46,h47]
          | split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,frame⟩ := once (run buildCountHeaderCode ω c t)
    exact ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(frame a ha).trans (ih.2.2.2 a ha)⟩

set_option maxHeartbeats 1500000 in

theorem inline_build_count_header {Q : Program} {w base count : ℕ}
    (code : AtBoundary Q buildCountHeaderCode base 18)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=base)
    (value : (c.mem 12).toNat=count) (width : (c.mem 10).toNat=Nat.clog 2 (count+2))
    (fits : (countHeader count).length≤ w) :
    ∃ t,let d := run Q ω c t
      d.pc=base+18 ∧ (d.mem 4).toNat=(countHeader count).length ∧
      (∀ j<(countHeader count).length,(d.mem 15).getLsbD j=(countHeader count)[j]?.getD false) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉buildCountHeaderCells,d.mem a=c.mem a) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪buildCountHeaderCells := by
  let initial : Config w := {c with pc:=0}
  have lift : atBase base initial=c := by cases c; simp_all [initial,atBase]
  let ticks := 12+8*Nat.clog 2 (count+2)
  let z := run buildCountHeaderCode ω initial ticks
  obtain ⟨exit,len,data⟩ := build_count_header ω initial rfl value width fits
  obtain ⟨t,_,eq,trace⟩ := inline_to_end (show AtBoundary Q buildCountHeaderCode base
    buildCountHeaderCode.length from code) ω initial z ticks rfl exit
  rw [lift] at eq trace
  obtain ⟨inp,out,coin,frame⟩ := lemma92CountHeaderBuildRAM_build_header_frame ω initial ticks
  refine ⟨t,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]; exact congrArg (base+·) exit
  · rw [eq]; exact len
  · rw [eq]; exact data
  · rw [eq]; exact inp
  · rw [eq]; exact out
  · rw [eq]; exact coin
  · rw [eq]; exact frame
  · intro s hs
    rw [trace s hs]
    apply run_within ω _ initial Finset.subset_union_left
    intro I h
    have larger : buildCountHeaderCells⊆c.written∪buildCountHeaderCells := Finset.subset_union_right
    have exactWrites := lemma92CountHeaderBuildRAM_build_header_written I h
    cases I <;> first | exact larger exactWrites | exact exactWrites

end ExactPatternStream.PackedRAM
end

/- Stage.CountHeaderStoreRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof HashProof ImplementationProof

theorem store_count_header_layout (pre post : Program) :
    let Q := pre++storeCountHeaderCode pre.length++post
    AtBoundary Q buildCountHeaderCode pre.length 18 ∧
    ∀ j<26,Q[pre.length+18+j]?=putFieldCode[j]? := by
  constructor
  · intro j hj
    have width : (buildCountHeaderCode.map (offsetInstr pre.length)).length=18 := rfl
    have bound : j<(storeCountHeaderCode pre.length).length := by
      simpa [storeCountHeaderCode,buildCountHeaderCode,putFieldCode] using (show j<44 by omega)
    rw [inline_append pre _ post j bound,storeCountHeaderCode,
      List.getElem?_append_left (width.symm ▸ hj),List.getElem?_map]
  · intro j hj
    have width : (buildCountHeaderCode.map (offsetInstr pre.length)).length=18 := rfl
    have bound : 18+j<(storeCountHeaderCode pre.length).length := by
      simpa [storeCountHeaderCode,buildCountHeaderCode,putFieldCode] using (show 18+j<44 by omega)
    have after : (buildCountHeaderCode.map (offsetInstr pre.length)).length≤18+j := by rw [width]; omega
    rw [Nat.add_assoc,inline_append pre _ post (18+j) bound,storeCountHeaderCode,
      List.getElem?_append_right after,width,Nat.add_sub_cancel_left]

theorem inline_store_count_header {Q : Program} {w entry heap offset count : ℕ}
    (builder : AtBoundary Q buildCountHeaderCode entry 18)
    (store : ∀ j<26,Q[entry+18+j]?=putFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (value : (c.mem 12).toNat=count) (widthField : (c.mem 10).toNat=Nat.clog 2 (count+2))
    (fits : (countHeader count).length≤ w)
    (index : (c.mem 1).toNat=offset) (width : (c.mem 2).toNat=w)
    (arena : (c.mem 3).toNat=heap) (safe : 48≤ heap) (cap : heap+offset/w+1<2^w) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+18+26 ∧ HeaderImage d heap offset (countHeader count) ∧
      (∀ j, j< offset ∨ offset+(countHeader count).length≤ j →
        readBit d.mem heap j=readBit c.mem heap j) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉buildCountHeaderCells∪putFieldCells heap offset w,d.mem a=c.mem a) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪(buildCountHeaderCells∪putFieldCells heap offset w) := by
  have hw : 0< w := by rw [countHeader_len] at fits; omega
  obtain ⟨t,loc,len,data,input,output,coin,frame,charge⟩ :=
    inline_build_count_header builder ω c pc value widthField fits
  let mid := run Q ω c t
  obtain ⟨exit,inp,out,coins,bit,kept,writes⟩ :=
    inline_packed_field_store store ω mid loc hw fits
      ((congrArg BitVec.toNat (frame 1 (by decide))).trans index)
      ((congrArg BitVec.toNat (frame 2 (by decide))).trans width)
      ((congrArg BitVec.toNat (frame 3 (by decide))).trans arena)
      len (by omega) cap
  have unchanged (j : ℕ) : readBit mid.mem heap j=readBit c.mem heap j := by
    unfold readBit
    rw [frame]
    have far : 48≤ heap+j/w := safe.trans (Nat.le_add_right _ _)
    simp [buildCountHeaderCells]
    omega
  have finalCharge : (run Q ω mid 26).written⊆
      c.written∪(buildCountHeaderCells∪putFieldCells heap offset w) := by
    rw [←Finset.union_assoc]
    exact (writes 26 le_rfl).trans (Finset.union_subset_union (charge t le_rfl) Finset.Subset.rfl)
  refine ⟨t+26,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨exit,?_,?_,inp.trans input,out.trans output,coins.trans coin,?_,?_⟩
  · intro j hj
    rw [bit,if_pos (by omega : offset≤ offset+j ∧ offset+j< offset+(countHeader count).length),
      Nat.add_sub_cancel_left]
    exact data j hj
  · intro j hj
    rw [bit,if_neg (by omega : ¬(offset≤ j ∧ j< offset+(countHeader count).length))]
    exact unchanged j
  · intro a away
    exact (kept a (fun h=> away (Finset.mem_union_right _ h))).trans
      (frame a (fun h=> away (Finset.mem_union_left _ h)))
  · intro s hs
    exact (run_written_mono Q ω c hs).trans (by rw [run_add]; exact finalCharge)

end ExactPatternStream.PackedRAM
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

theorem copyBank_cells (src dst n a : ℕ) :
    a ∈ regCells (copyBank src dst n) ↔ dst ≤ a ∧ a < dst+n := by
  induction n with
  | zero => simp [regCells,copyBank]
  | succ n ih =>
    have step : regCells (copyBank src dst (n+1))=insert (dst+n) (regCells (copyBank src dst n)) := by
      ext j
      simp [regCells,copyBank,or_comm]
    rw [step,Finset.mem_insert,ih]
    omega

theorem copyBank_image {w src dst n : ℕ} (mem : ℕ → BitVec w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    (∀ i < n, regEval (copyBank src dst n) mem (dst+i)=mem (src+i)) ∧
    ∀ a, a < dst ∨ dst+n ≤ a → regEval (copyBank src dst n) mem a=mem a := by
  induction n with
  | zero => simp [copyBank,regEval]
  | succ n ih =>
    obtain ⟨copied,other⟩ := ih (by omega)
    have last : regEval (copyBank src dst n) mem (src+n)=mem (src+n) := other _ (by omega)
    have update : regEval (copyBank src dst (n+1)) mem =
        Function.update (regEval (copyBank src dst n) mem) (dst+n) (mem (src+n)) := by
      simp [copyBank,regEval,List.foldl_append,Assignment.apply,RegOp.eval,regEval] at last ⊢
      rw [last]
    rw [update]
    constructor
    · intro i hi
      by_cases e : i=n
      · subst i; simp
      · rw [Function.update_of_ne (by omega : dst+i≠dst+n)]
        exact copied i (by omega)
    · intro a ha
      rw [Function.update_of_ne (by omega : a≠dst+n)]
      exact other a (by omega)

theorem copy_register_bank {Q : Program} {w src dst n : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (code : ∀ i < n, Q[c.pc+i]?=(copyBank src dst n)[i]?.map Assignment.instr) :
    let d := run Q ω c n
    d.pc=c.pc+n ∧ (∀ i < n, d.mem (dst+i)=c.mem (src+i)) ∧
      (∀ a, a < dst ∨ dst+n ≤ a → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ a, a ∈ d.written ↔ a ∈ c.written ∨ dst ≤ a ∧ a < dst+n := by
  obtain ⟨pc,view,inp,out,cur,foot⟩ := reg_circuit Q ω (copyBank src dst n) c (by simpa using code)
  simp only [copyBank_length] at pc view inp out cur foot
  obtain ⟨copied,other⟩ := copyBank_image c.mem apart
  exact ⟨pc,fun i hi => view ▸ copied i hi,fun a ha => view ▸ other a ha,inp,out,cur,
    fun a => by rw [foot,Finset.mem_union,copyBank_cells]⟩

end ExactPatternStream.MachineProof
end

/- Stage.ClogInline -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem clog_io {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d:=run clogCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have one (z : Config w) : let d:=step clogCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have ⟨a,b,d⟩:=one (run clogCode ω c t)
    rw [run_succ]; exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem clog_register {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t a : ℕ)
    (outside : a∉({1,2,3,4} : Finset ℕ)) : (run clogCode ω c t).mem a=c.mem a := by
  have h1 : a≠1 := by rintro rfl; simp at outside
  have h2 : a≠2 := by rintro rfl; simp at outside
  have h3 : a≠3 := by rintro rfl; simp at outside
  have h4 : a≠4 := by rintro rfl; simp at outside
  have one (z : Config w) : (step clogCode ω z).mem a=z.mem a := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem:=List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign,Function.update_of_ne,h2,h3,h4,h1] <;> split <;> rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,one,ih]

theorem inline_clog {Q : Program} {base w x : ℕ} (code : AtBoundary Q clogCode base 9)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=base) (input : (c.mem 0).toNat=x)
    (pos : 0< x) (cap : 4*x<2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=base+9 ∧ d.mem 2=BitVec.ofNat w (2^Nat.clog 2 x) ∧
      d.mem 3=BitVec.ofNat w (Nat.clog 2 x) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written⊆c.written∪Finset.range 5 ∧ ∀ a, 4< a → d.mem a=c.mem a := by
  let c₀:={c with pc:=0}
  have lift : atBase base c₀=c := by cases c; simp_all [c₀,atBase]
  let t:=3+5*Nat.clog 2 x+3
  let z:=run clogCode ω c₀ t
  obtain ⟨endpc,pow,num⟩:=clog_machine ω c₀ rfl input pos cap
  obtain ⟨k,eqn,_⟩:=inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ endpc
  rw [lift] at eqn
  obtain ⟨inp,out,cur⟩:=clog_io ω c₀ t
  refine ⟨atBase base z,⟨k,eqn⟩,congrArg (base+·) endpc,pow,num,inp,out,cur,
    clog_writes ω c₀ t,?_⟩
  intro a ha
  exact clog_register ω c₀ t a (by simp; omega)

end ExactPatternStream.MachineProof
end

/- Stage.TrainRecordMetadata -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof

private theorem lemma92TrainRecordMetadata_train_join_fields {w lo hi : ℕ} (a b : BitVec w) (room : lo+hi≤ w)
    (low : b.toNat<2^lo) :
    counterField (lo+hi) ((a <<< lo ||| b).toNat) =
      counterField lo b.toNat ++ counterField hi a.toNat := by
  apply List.ext_getElem (by simp [counterField])
  intro i lhs rhs
  have idx : i< lo+hi := by simpa [counterField] using lhs
  by_cases h : i< lo
  · rw [List.getElem_append_left (by simpa [counterField] using h)]
    simp only [counterField,List.getElem_ofFn]
    change (a <<< lo ||| b).getLsbD i = b.getLsbD i
    simp [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,h]
  · rw [List.getElem_append_right (by simpa [counterField] using Nat.le_of_not_gt h)]
    simp only [counterField,List.getElem_ofFn,List.length_ofFn]
    change (a <<< lo ||| b).getLsbD i = a.getLsbD (i-lo)
    have clear : b.getLsbD i = false := Nat.testBit_lt_two_pow
      (low.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    rw [BitVec.getLsbD_or, clear, Bool.or_false, BitVec.getLsbD_shiftLeft]
    simp only [show i< w by omega,h,decide_true,decide_false,Bool.not_false,Bool.true_and]

private theorem lemma92TrainRecordMetadata_train_trigger_width (c : ℕ) : Nat.clog 2 (2*(c+2))=Nat.clog 2 (c+2)+1 := by
  rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*(c+2))]
  rw [show (2*(c+2)+2-1)/2=c+2 by omega]

private theorem lemma92TrainRecordMetadata_train_ops_frame {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (h : i∉regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at h
    rw [show regEval (a::ops) mem=regEval ops (a.apply mem) from rfl,ih _ h.2]
    exact Function.update_of_ne h.1 _ _

set_option maxHeartbeats 1200000 in

theorem train_record_metadata {w heap start hashWidth labelWidth count : ℕ}
    {Q : Program} (ω : ℕ→BitVec w) (c : Config w) (boundary : Bool)
    (site : ∀ j<44,Q[c.pc+j]?=trainMetadataCode[j]?)
    (arity : (c.mem 2).toNat=count)
    (uFit : (c.mem 1).toNat < 2^labelWidth) (vFit : (c.mem 0).toNat < 2^labelWidth)
    (word : (c.mem 20).toNat=w) (area : (c.mem 21).toNat=heap)
    (origin : (c.mem 22).toNat=start) (label : (c.mem 23).toNat=labelWidth)
    (depth : (c.mem 24).toNat=Nat.clog 2 (count+2)) (flag : (c.mem 25).toNat=boundary.toNat)
    (hash : (c.mem 26).toNat=hashWidth) (safe : 16≤ heap)
    (fit : 2*labelWidth+3*Nat.clog 2 (count+2)+1≤ w)
    (ptr : start+2*hashWidth < 2^w) (cap : heap+(start+2*hashWidth)/w+1 < 2^w) :
    let pos := start+2*hashWidth
    let bits := trainMetadataBits labelWidth count (c.mem 1).toNat (c.mem 0).toNat boundary
    let d := run Q ω c 44
    d.pc=c.pc+44 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      HeaderImage d heap pos bits ∧
      (∀ j,j< pos ∨ pos+bits.length≤ j → readBit d.mem heap j=readBit c.mem heap j) ∧
      (∀ i∉putFieldCells heap pos w,d.mem i=c.mem i) ∧
      ∀ j≤44,(run Q ω c j).written ⊆ c.written∪putFieldCells heap pos w := by
  intro pos bits d
  let k := Nat.clog 2 (count+2)
  let total := labelWidth+(labelWidth+((k+1)+(k+k)))
  have hw : 0< w := by omega
  have totalFit : total≤ w := by dsimp [total,k]; omega
  have addOne : k+1<2^w := (show k+1≤ w by dsimp [k];omega).trans_lt Nat.lt_two_pow_self
  have inc : count+1<2^w :=
    (show count+1< count+2 by omega).trans_le ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (show k≤ w by dsimp [k];omega)))
  have code (j : ℕ) (hj : j< trainMetadataOps.length) :
      Q[c.pc+j]?=trainMetadataOps[j]?.map Assignment.instr := by
    rw [site j (by change j<18 at hj;omega), trainMetadataCode,List.getElem?_append_left
      (by simpa using hj : j<(trainMetadataOps.map Assignment.instr).length), List.getElem?_map]
  let a := run Q ω c 18
  obtain ⟨pcA,memA,inA,outA,coinA,wrA⟩ := reg_circuit Q ω trainMetadataOps c code
  change a.mem=regEval trainMetadataOps c.mem at memA
  have pc' : a.pc=c.pc+18 := pcA
  let countdown := c.mem 2+1
  let high := countdown <<< k
  let ctl := (high <<< (k+1)) ||| c.mem 25
  let upper := (ctl <<< labelWidth) ||| c.mem 0
  have word9 : (c.mem 24+1).toNat=k+1 := by
    simp [BitVec.toNat_add,depth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addOne,
      Nat.mod_eq_of_lt (show 1<2^w from Nat.one_lt_two_pow (by omega : w≠0)),k]
  have packed : a.mem 15 = (upper <<< labelWidth) ||| c.mem 1 := by
    rw [memA]
    change (((((c.mem 2+1) <<< (c.mem 24).toNat) <<< (c.mem 24+1).toNat ||| c.mem 25)
      <<< (c.mem 23).toNat ||| c.mem 0) <<< (c.mem 23).toNat ||| c.mem 1) = _
    rw [word9,label,depth]
  have sz : (a.mem 4).toNat=total := by
    rw [memA]
    change ((c.mem 24+c.mem 24+(c.mem 24+1)+c.mem 23)+c.mem 23).toNat=_
    have unit : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
    simp only [BitVec.toNat_add,depth,label,unit,Nat.add_mod_mod,Nat.mod_add_mod]
    change (k+k+(k+1)+labelWidth+labelWidth)%2^w=total
    have eq : k+k+(k+1)+labelWidth+labelWidth=total := by dsimp [total];omega
    rw [eq,Nat.mod_eq_of_lt (totalFit.trans_lt Nat.lt_two_pow_self)]
  have index : (a.mem 1).toNat=pos := by
    rw [memA]
    change (c.mem 22+(c.mem 26+c.mem 26)).toNat=_
    have h : hashWidth+hashWidth<2^w := by omega
    simp only [BitVec.toNat_add,origin,hash,Nat.mod_eq_of_lt h]
    simpa only [pos,Nat.two_mul] using Nat.mod_eq_of_lt ptr
  have args : (a.mem 2).toNat=w ∧ (a.mem 3).toNat=heap := by
    rw [memA]; change (c.mem 20 ||| c.mem 20).toNat=w ∧ (c.mem 21 ||| c.mem 21).toNat=heap
    simpa using And.intro word area
  have lowCells : regCells trainMetadataOps ⊆ Finset.range 16 := by decide
  have frame (i : ℕ) (hi : 16 ≤ i) : a.mem i=c.mem i := by
    rw [memA]; exact lemma92TrainRecordMetadata_train_ops_frame _ _ _ (fun h => (Finset.mem_range.mp (lowCells h)).not_ge hi)
  have place (j : ℕ) (hj : j<26) : Q[a.pc+j]?=putFieldCode[j]? := by
    rw [pc',Nat.add_assoc,site (18+j) (by omega),trainMetadataCode,List.getElem?_append_right
      (show (trainMetadataOps.map Assignment.instr).length ≤ 18+j from Nat.le_add_right 18 j)]
    simp only [show (trainMetadataOps.map Assignment.instr).length=18 from rfl,Nat.add_sub_cancel_left]
  obtain ⟨pcD,inD,outD,coinD,image,keep,foot⟩ := inline_packed_field_store place ω a rfl hw totalFit
    index args.1 args.2 sz safe cap
  have repr : counterField total (a.mem 15).toNat=bits := by
    have bsmall : (c.mem 25).toNat<2^(k+1) := by
      rw [flag]
      exact (show boundary.toNat≤1 by cases boundary <;> decide).trans_lt
        (Nat.one_lt_two_pow (by omega))
    have plus : countdown.toNat=count+1 := by
      simp [countdown,BitVec.toNat_add,arity,BitVec.toNat_ofNat,Nat.mod_eq_of_lt inc,
        Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : w≠0))]
    have z : counterField (k+k) high.toNat=counterField k 0++counterField k (count+1) := by
      simpa [high,plus] using lemma92TrainRecordMetadata_train_join_fields countdown (0 : BitVec w)
        (lo:=k) (hi:=k) (by dsimp [total] at totalFit;omega) (by simp)
    rw [packed,lemma92TrainRecordMetadata_train_join_fields _ _ totalFit uFit, show upper=(ctl <<< labelWidth ||| c.mem 0) from rfl,
      lemma92TrainRecordMetadata_train_join_fields _ _ (show labelWidth+((k+1)+(k+k))≤ w by dsimp [total] at totalFit;omega) vFit,
      show ctl=(high <<< (k+1) ||| c.mem 25) from rfl,
      lemma92TrainRecordMetadata_train_join_fields _ _ (show k+1+(k+k)≤ w by dsimp [total] at totalFit;omega) bsmall,z,flag]
    simp [bits,trainMetadataBits,k,lemma92TrainRecordMetadata_train_trigger_width,List.append_assoc]
  have length : bits.length=total := by rw [←repr];simp [counterField]
  have all : d=run Q ω a 26 := run_add Q ω c 18 26
  rw [all]
  refine ⟨pcD.trans (by rw [pc']),inD.trans inA,outD.trans outA,coinD.trans coinA,?_,?_,?_,?_⟩
  · intro j hj
    have inside : j< total := hj.trans_eq length
    rw [image,if_pos (by omega),Nat.add_sub_cancel_left,←repr]
    simp [counterField,inside,BitVec.getLsbD]
  · intro j hj
    rw [image,if_neg (by rw [length] at hj;omega)]
    simp only [readBit,frame _ (safe.trans (Nat.le_add_right _ _))]
  · intro i hi
    exact (keep i hi).trans (frame i (by
      by_contra! bad;exact hi (Finset.mem_union_left _ (Finset.mem_range.mpr bad))))
  · intro j hj
    apply (run_written_mono Q ω c hj).trans
    change d.written ⊆ _
    rw [all]
    apply (foot 26 le_rfl).trans
    change a.written∪_ ⊆ _
    rw [show a.written=c.written∪regCells trainMetadataOps from wrA]
    have scratch : regCells trainMetadataOps ⊆ putFieldCells heap pos w := lowCells.trans Finset.subset_union_left
    exact Finset.union_subset (Finset.union_subset_union_right scratch) Finset.subset_union_right

theorem train_record_image {w heap h q count : ℕ} (c d : Config w)
    (earlier previous tail : List Bool) (seed hash : Fin h → Bool)
    (u v : ℕ) (boundary : Bool) :
    let bits := trainMetadataBits q count u v boundary
    let pos := earlier.length+2*h
    let initial :=  counterRecordPrefix h q count seed hash (fun j=> u.testBit j.val)
      (fun j=> v.testBit j.val) (0,boundary) 0 ⟨count+1,by omega⟩
    previous.length=bits.length →
    HeaderImage c heap 0 (earlier++(List.ofFn seed++(List.ofFn hash++(previous++tail)))) →
    HeaderImage d heap pos bits →
    (∀ j,j< pos ∨ pos+bits.length≤ j → readBit d.mem heap j=readBit c.mem heap j) →
    HeaderImage d heap 0 (earlier++(initial++tail)) := by
  intro bits pos initial size old fields frame
  let head := earlier++(List.ofFn seed++List.ofFn hash)
  have hs : head.length=pos := by simp [head,pos];omega
  have src : HeaderImage c heap 0 (head++(previous++tail)) := by
    simpa only [head,List.append_assoc] using old
  obtain ⟨before,after⟩ := (header_image_append_iff c head _).mp src
  obtain ⟨_,endBits⟩ := (header_image_append_iff c previous tail).mp after
  have goal : HeaderImage d heap 0 (head++(bits++tail)) := by
    apply (header_image_append_iff d head _).mpr
    refine ⟨?_,?_⟩
    · intro j hj
      exact (frame _ (.inl (by omega))).trans (before j hj)
    · rw [Nat.zero_add,hs]
      apply (header_image_append_iff d bits tail).mpr
      refine ⟨fields,?_⟩
      rw [Nat.zero_add,hs,size] at endBits
      intro j hj
      exact (frame _ (.inr (Nat.le_add_right _ _))).trans (endBits j hj)
  simpa [initial,head,bits,trainMetadataBits,counterRecordPrefix,counterField,
    List.append_assoc] using goal

end ExactPatternStream.MachineProof
end

/- Stage.TrainRecordBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof SoundProof

private theorem lemma92TrainRecordBoundary_train_boundary_frame {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    (i : ℕ) (h : i∉regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at h
    rw [show regEval (a::ops) mem=regEval ops (a.apply mem) from rfl,ih _ h.2]
    exact Function.update_of_ne h.1 _ _

theorem train_record_boundary {w σ m i : ℕ} {Q : Program} (ω : ℕ→BitVec w)
    (c : Config w) (v : Label) (legal : Coded σ m i v)
    (fit : levelBits σ m i≤ w) (next : c.mem 0=packedLabelWord w σ m i v)
    (idx : (c.mem 14).toNat=i) (alphabet : (c.mem 171).toNat=σ)
    (site : ∀ j<14,Q[c.pc+j]?=trainBoundaryOps[j]?.map Assignment.instr) :
    let R := ({8,9,10,11,12,25} : Finset ℕ)
    let d := run Q ω c 14
    d.pc=c.pc+14 ∧ d.mem 25=bitWord w (alphaOf v) ∧ d.input=c.input ∧
    d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ x∉R,d.mem x=c.mem x) ∧ ∀ t≤14,(run Q ω c t).written⊆c.written∪R := by
  intro R d
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω trainBoundaryOps c site
  change d.mem=regEval trainBoundaryOps c.mem at mem
  have cells : regCells trainBoundaryOps=R := by decide
  have flag : c.mem 14=0 ↔ i=0 := by rw [←BitVec.toNat_inj,idx];rfl
  let marker := eqWord (c.mem 0) (c.mem 171+1)
  let lo := c.mem 0 &&& 1
  have raw : d.mem 25=(1-marker-lo)*eqWord (c.mem 14) 0+lo := by
    rw [mem]
    simp [trainBoundaryOps,regEval,Assignment.apply,RegOp.eval,eqOps,eqWord,marker,lo]
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · rw [raw]
    simp only [eqWord_correct,flag]
    have alpha := packed_alpha_source legal fit
    by_cases root : i=0
    · clear flag idx
      subst i
      have sig : c.mem 171+1=BitVec.ofNat w (σ+1) := by
        rw [←alphabet,BitVec.ofNat_add];simp
      have mk : packedLabelWord w σ m 0 (.marker 0)=BitVec.ofNat w (σ+1) := by
        simpa using packed_marker_word w σ m 0 fit
      have cmp : marker=bitWord w (decide (v=.marker 0)) := by
        simp only [marker,eqWord_correct,next,sig,←mk,packed_label_eq_iff legal (Coded.marker 0) fit]
      rw [cmp]
      by_cases e : v=.marker 0 <;> simpa [bitWord,e,BitVec.sub_add_cancel] using alpha
    · simpa [root,bitWord,lo,next] using alpha
  · intro x hx
    rw [mem]
    exact lemma92TrainRecordBoundary_train_boundary_frame _ _ _ (cells ▸ hx)
  · intro t ht
    exact (PackedRAM.run_written_mono Q ω c ht).trans
      (show d.written ⊆ c.written∪R from (wr.trans (congrArg (c.written∪·) cells)).le)

end ExactPatternStream.MachineProof
end

/- Stage.TrainRecordLocked -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof SoundProof HashProof ImplementationProof OnlineReport

theorem train_locked_record {w σ m i heap count h : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (c : Config w) (head u v : Label)
    (probe : trainingProbeRep (packedLabelWord w σ m i) c (.fixed head u count v))
    (goodU : Coded σ m i u) (goodV : Coded σ m i v)
    (site : ∀ j<58,Q[c.pc+j]?=trainLockedCode[j]?)
    (earlier previous tail : List Bool) (seed hash : Fin h→Bool)
    (previousWidth : previous.length=2*levelBits σ m i+3*Nat.clog 2 (count+2)+1)
    (old : HeaderImage c heap 0 (earlier++(List.ofFn seed++(List.ofFn hash++(previous++tail)))))
    (word : (c.mem 20).toNat=w) (area : (c.mem 21).toNat=heap)
    (origin : (c.mem 22).toNat=earlier.length) (label : (c.mem 23).toNat=levelBits σ m i)
    (depth : (c.mem 24).toNat=Nat.clog 2 (count+2)) (hashReg : (c.mem 26).toNat=h)
    (idx : (c.mem 14).toNat=i) (alphabet : (c.mem 171).toNat=σ)
    (safe : 26≤ heap) (fit : 2*levelBits σ m i+3*Nat.clog 2 (count+2)+1≤ w)
    (ptr : earlier.length+2*h<2^w) (cap : heap+(earlier.length+2*h)/w+1<2^w) :
    let pos := earlier.length+2*h
    let initial := counterRecordPrefix h (levelBits σ m i) count seed hash
      (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val)
      (0,alphaOf v) 0 ⟨count+1,by omega⟩
    let R := insert 25 (putFieldCells heap pos w)
    let d := run Q ω c 58
    d.pc=c.pc+58 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      HeaderImage d heap 0 (earlier++(initial++tail)) ∧
      (∀ j,j< pos ∨ pos+previous.length≤ j → readBit d.mem heap j=readBit c.mem heap j) ∧
      (∀ x∉R,d.mem x=c.mem x) ∧ ∀ j≤58,(run Q ω c j).written⊆c.written∪R := by
  intro pos initial R d
  obtain ⟨_,_,first,countWord,next⟩ := probe
  have fitLabel : levelBits σ m i≤ w := by omega
  have small (x : Label) (valid : Coded σ m i x) : (packedLabelWord w σ m i x).toNat<2^levelBits σ m i := by
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le ((code_width valid).trans_le fitLabel),←code_width valid]
    exact (BitVec.ofBoolListBE _).isLt
  have countFit : count<2^w :=
    (show count< count+2 by omega).trans_le ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega : Nat.clog 2 (count+2)≤ w)))
  have bsite (j : ℕ) (hj : j<14) : Q[c.pc+j]?=trainBoundaryOps[j]?.map Assignment.instr := by
    rw [site j (by omega),trainLockedCode,List.getElem?_append_left
      (show j<(trainBoundaryOps.map Assignment.instr).length from hj),List.getElem?_map]
  let a:=run Q ω c 14
  obtain ⟨pcA,flag,inp,out,coins,keep,foot⟩ :=
    train_record_boundary ω c v goodV fitLabel next idx alphabet bsite
  have pc' : a.pc=c.pc+14 := pcA
  have msite (j : ℕ) (hj : j<44) : Q[a.pc+j]?=trainMetadataCode[j]? := by
    rw [pc',Nat.add_assoc,site (14+j) (by omega),trainLockedCode,List.getElem?_append_right
      (show (trainBoundaryOps.map Assignment.instr).length≤14+j from Nat.le_add_right 14 j)]
    simp only [show (trainBoundaryOps.map Assignment.instr).length=14 from rfl,Nat.add_sub_cancel_left]
  let S := ({8,9,10,11,12,25} : Finset ℕ)
  have held (x : ℕ) (hx : x∉S) : a.mem x=c.mem x := keep x hx
  have U : a.mem 1=packedLabelWord w σ m i u := (held 1 (by decide)).trans first
  have V : a.mem 0=packedLabelWord w σ m i v := (held 0 (by decide)).trans next
  have arity : (a.mem 2).toNat=count := by rw [held 2 (by decide),countWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFit]
  have bit : (a.mem 25).toNat=(alphaOf v).toNat := by
    rw [show a.mem 25=bitWord w (alphaOf v) from flag]
    cases alphaOf v <;> simp [bitWord,BitVec.toNat_one (by omega : 0< w)]
  obtain ⟨ret,inD,outD,curD,met,frame,high,charge⟩ :=
    train_record_metadata ω a (alphaOf v) msite arity (U ▸ small u goodU) (V ▸ small v goodV)
      (by rw [held 20 (by decide),word]) (by rw [held 21 (by decide),area])
      (by rw [held 22 (by decide),origin]) (by rw [held 23 (by decide),label])
      (by rw [held 24 (by decide),depth]) bit (by rw [held 26 (by decide),hashReg]) (by omega) fit ptr cap
  let bits:=trainMetadataBits (levelBits σ m i) count (a.mem 1).toNat (a.mem 0).toNat (alphaOf v)
  have logWidth : Nat.clog 2 (2*(count+2))=Nat.clog 2 (count+2)+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(count+2))]
    rw [show (2*(count+2)+2-1)/2=count+2 by omega]
  have sameSize : previous.length=bits.length := by
    simp only [bits,trainMetadataBits,List.length_append,counterField,List.length_ofFn,logWidth,previousWidth];omega
  have oldBits (j : ℕ) : readBit a.mem heap j=readBit c.mem heap j := by
    have ge : 26≤ heap+j/w := safe.trans (Nat.le_add_right heap _)
    have h : heap+j/w∉S := by simp [S];omega
    simp [readBit,held _ h]
  have all : d=run Q ω a 44 := run_add Q ω c 14 44
  have ext (j : ℕ) (hj : j< pos ∨ pos+bits.length≤ j) : readBit d.mem heap j=readBit c.mem heap j :=
    (frame j hj).trans (oldBits j)
  have ctrl : HeaderImage d heap 0 (earlier++(initial++tail)) := by
    have full := train_record_image c d earlier previous tail seed hash (a.mem 1).toNat (a.mem 0).toNat
      (alphaOf v) sameSize old met ext
    simpa only [U,V] using full
  have sub : S⊆R := by
    change _⊆insert 25 (Finset.range 16∪_)
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  have more : putFieldCells heap pos w⊆R := Finset.subset_insert _ _
  refine ⟨ret.trans (by rw [pc']),inD.trans inp,outD.trans out,curD.trans coins,ctrl,?_,?_,?_⟩
  · simpa only [sameSize] using ext
  · intro x hx
    exact (high x (fun h=> hx (more h))).trans (held x (fun h=> hx (sub h)))
  · intro j hj
    apply (run_written_mono Q ω c hj).trans
    change d.written⊆_
    rw [all]
    exact (charge 44 le_rfl).trans (Finset.union_subset
      ((foot 14 le_rfl).trans (Finset.union_subset_union_right sub)) (more.trans Finset.subset_union_right))

end ExactPatternStream.MachineProof
end

/- Stage.SeedCopyLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem copy_guard {Q : Program} {w entry root remain : ℕ}
    (code : ∀ j < 3,Q[entry+j]?=(copyGuard root)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry) (hw : 0 < w)
    (left : (c.mem 61).toNat=remain) (bound : 2*remain < 2^w) :
    let d := run Q ω c 3
    d.pc=(if remain=0 then root else entry+3) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i ∉ ({8,14} : Finset ℕ),d.mem i=c.mem i) ∧
    ∀ s ≤ 3,(run Q ω c s).written⊆c.written∪{8,14} := by
  let a := c.assign 8 1
  let b := a.assign 14 (c.mem 61-1)
  have aLoc : a.pc=entry+1 := by simp [a,Config.assign,loc]
  have bLoc : b.pc=entry+2 := by simp [b,Config.assign,aLoc]
  have first : step Q ω c=a := by
    have i0 : Q[entry]?=some (.one 8) := code 0 (by decide)
    rw [step,loc,i0]
  have second : step Q ω a=b := by
    have i1 : Q[entry+1]?=some (.sub 14 61 8) := code 1 (by decide)
    rw [step,aLoc,i1]
    rfl
  have test : (b.mem 14).msb=decide (remain=0) := by
    have h := header_zero_test hw (c.mem 61) (by rwa [left])
    simpa only [b,Config.assign,Function.update_self,left] using h
  let d : Config w := {b with pc:=if remain=0 then root else entry+3}
  have final : step Q ω b=d := by
    have i2 : Q[entry+2]?=some (.bltz 14 root) := code 2 (by decide)
    rw [step,bLoc,i2]
    change (if (b.mem 14).msb then {b with pc:=root} else {b with pc:=entry+2+1})=d
    rw [test]
    by_cases h : remain=0
    · rw [decide_eq_true h]; simp only [d,if_pos h]; rfl
    · rw [decide_eq_false h]; simp only [d,if_neg h]; rfl
  have full : run Q ω c 3=d := by
    change run Q ω c (0+1+1+1)=d
    rw [run_succ,run_succ,run_succ,run_zero,first,second,final]
  dsimp only
  rw [full]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i outside
    have apart : i≠8 ∧ i≠14 := by simpa using outside
    simp [d,b,a,Config.assign,Function.update_of_ne,apart.1,apart.2]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [full]
    change insert 14 (insert 8 c.written)⊆c.written∪{8,14}
    apply Finset.insert_subset_iff.mpr
    refine ⟨Finset.mem_union_right _ (by decide),Finset.insert_subset_iff.mpr ?_⟩
    exact ⟨Finset.mem_union_right _ (by decide),Finset.subset_union_left⟩

theorem copy_head_length (pre : Program) : (copyHead pre).length=pre.length+16 := by
  simp only [copyHead,List.length_append,List.length_map];rfl

theorem copy_body_length (pre : Program) : (copyBody pre).length=55 := rfl

theorem copy_at_call (pre post : Program) :
    copyProgram pre post=copyHead pre++indexedLookupCode (copyHead pre).length++
      (recordPairCode++(copyTail pre++post)) := by
  simp only [copyProgram,copyBody,List.append_assoc]

theorem copy_at_guard (pre post : Program) (j : ℕ) (hj : j<3) :
    (copyProgram pre post)[pre.length+j]?=(copyGuard (pre.length+75))[j]? := by
  simpa only [copyProgram,copyHead,List.append_assoc] using inline_append pre (copyGuard (pre.length+75))
    ((copyArgOps.map Assignment.instr)++copyBody pre++copyTail pre++post) j hj

theorem copy_at_args (pre post : Program) (j : ℕ) (hj : j< copyArgOps.length) :
    (copyProgram pre post)[pre.length+3+j]?=copyArgOps[j]?.map Assignment.instr := by
  have h:=inline_append (pre++copyGuard (pre.length+75)) (copyArgOps.map Assignment.instr)
    (copyBody pre++copyTail pre++post) j (by simpa using hj)
  rw [List.length_append,show (copyGuard (pre.length+75)).length=3 from rfl] at h
  simpa only [copyProgram,copyHead,List.append_assoc,List.getElem?_map] using h

theorem copy_at_next (pre post : Program) (j : ℕ) (hj : j< copyNextOps.length) :
    (copyProgram pre post)[pre.length+71+j]?=copyNextOps[j]?.map Assignment.instr := by
  have h:=inline_append (copyHead pre++copyBody pre) (copyNextOps.map Assignment.instr)
    ([.jmp pre.length]++post) j (by simpa using hj)
  rw [List.length_append,copy_head_length,copy_body_length] at h
  rw [show pre.length+16+55=pre.length+71 by omega] at h
  simpa only [copyProgram,copyTail,List.append_assoc,List.getElem?_map] using h

theorem copy_at_jump (pre post : Program) :
    (copyProgram pre post)[pre.length+74]?=some (.jmp pre.length) := by
  have h:=inline_append (copyHead pre++copyBody pre++copyNextOps.map Assignment.instr)
    [.jmp pre.length] post 0 (by simp)
  rw [List.length_append,List.length_append,copy_head_length,copy_body_length,
    show (copyNextOps.map Assignment.instr).length=3 from rfl] at h
  rw [show pre.length+16+55+3+0=pre.length+74 by omega] at h
  simpa only [copyProgram,copyTail,List.append_assoc,List.getElem?_cons_zero] using h

theorem copy_cells_pair {base off q D w i : ℕ} (hi : i≤ D) :
    Finset.range 18 ∪ putFieldCells base (off+q*(2*i)) w ⊆ copyCells base off q D w := by
  intro j hj
  simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at hj
  simp only [copyCells,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
  have lo : off/w ≤ (off+q*(2*i))/w := Nat.div_le_div_right (Nat.le_add_right ..)
  have up : (off+q*(2*i))/w ≤ (off+q*(2*D))/w :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hi)) _)
  rcases hj with low|(low|eq₁|eq₂) <;> omega

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCopyLoopPair -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem split_seed_history {p D : ℕ} (xs ys : List (ZMod p×ZMod p))
    (row : Fin D → ZMod p×ZMod p) (r : Fin D) :
    (xs++(List.ofFn row).take r.val)++row r::((List.ofFn row).drop (r.val+1)++ys)
      = xs++List.ofFn row++ys := by
  let rs:=List.ofFn row
  have h : r.val< rs.length := by simpa [rs] using r.isLt
  have eq : rs[r.val]=row r := by simp [rs]
  change (xs++rs.take r.val)++row r::(rs.drop (r.val+1)++ys)=xs++rs++ys
  rw [← eq,← List.cons_append,← List.drop_eq_getElem_cons h]
  calc
    _ = xs++((rs.take r.val++rs.drop r.val)++ys) := by simp only [List.append_assoc]
    _ = _ := by rw [List.take_append_drop,List.append_assoc]

theorem copy_one_pair {w p D q base off g : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (s : Packed) (xs ys : List (ZMod p×ZMod p)) (row : Fin D→ZMod p×ZMod p)
    (r : Fin D) (a : Config w) (pc : a.pc=pre.length+3)
    (args : CopyRegs a.mem r.val (D-r.val) p (xs.length+D+ys.length) s.addr g base off q xs.length)
    (start : s.used=0) (empty : s.value=0) (high : 71≤ s.addr)
    (beforeBase : s.addr+(xs.length+r.val)/g< base) (gp : 0< g) (room : 2*g<2^w)
    (radix : p*p < 2^w) (twice : 2*D<2^w) (positions : off+q*(2*D)<2^w)
    (fits : 2*q≤ w) (small : (row r).1.val<2^q) (recordHigh : 71≤ base)
    (recordFit : base+(off+q*(2*D))/w+1<2^w)
    (heap : let all := (xs++List.ofFn row++ys).foldl (fun st z => st.push g (p*p) (digit z)) s
            ∀ n,s.addr≤ n → n< base → (a.mem n).toNat=all.mem n)
    (prefixBits : ∀ j< q*(2*r.val),readBit a.mem base (off+j)=
      counterSeedBit (fun k=>((row k).1.val,(row k).2.val)) q j) :
    let P := copyProgram pre post
    ∃ t, let b:=run P ω a t
      b.pc=pre.length+71 ∧
      CopyRegs b.mem r.val (D-r.val) p (xs.length+D+ys.length) s.addr g base off q xs.length ∧
      (∀ n,s.addr≤ n → n< base → b.mem n=a.mem n) ∧
      (∀ j< q*(2*(r.val+1)),readBit b.mem base (off+j)=
        counterSeedBit (fun k=>((row k).1.val,(row k).2.val)) q j) ∧
      (∀ j,j< off ∨ off+q*(2*D)≤ j → readBit b.mem base j=readBit a.mem base j) ∧
      b.written⊆a.written∪copyCells base off q D w := by
  intro P
  have le := r.isLt.le
  have more := r.isLt
  have dx := Nat.mul_le_mul_left 2 le
  have width := Nat.mul_le_mul_left q dx
  have limit := (a.mem 63).isLt
  rw [args.totalSize] at limit
  obtain ⟨loc,prepared,keep,writes⟩ := copy_operands ω a args
    (fun j hj => by rw [pc];exact copy_at_args pre post j hj) radix (by omega) (by omega) (by omega)
  let b:=run P ω a 13
  have savedBit (j : ℕ) : readBit b.mem base j=readBit a.mem base j :=
    congrArg (fun v : BitVec w => v.getLsbD (j%w)) (keep (base+j/w) ((show 24≤ base by omega).trans (Nat.le_add_right ..)))
  let z : Config w := {b with written:=∅}
  let before:=xs++(List.ofFn row).take r.val
  let after:=(List.ofFn row).drop (r.val+1)++ys
  have bl : before.length=xs.length+r.val := by simp [before,Nat.min_eq_left le]
  have al : after.length=(D-(r.val+1))+ys.length := by simp [after]
  have head : z.pc=(copyHead pre).length := by change b.pc=_;rw [copy_head_length,loc,pc]
  let postCall := copyTail pre++post
  have site : copyHead pre++indexedLookupCode (copyHead pre).length++(recordPairCode++postCall)=P :=
    (copy_at_call pre post).symm
  have hpos : base+(off+q*(2*r.val))/w+1 < 2^w := by
    have e : (off+q*(2*r.val))/w ≤ (off+q*(2*D))/w := Nat.div_le_div_right (by omega)
    omega
  have readWord : (z.mem (s.addr+before.length/g)).toNat=
       ((before++row r::after).foldl (fun st v => st.push g (p*p) (digit v)) s).mem (s.addr+before.length/g) := by
    rw [bl,show before++row r::after=xs++List.ofFn row++ys from split_seed_history xs ys row r]
    change (b.mem _).toNat=_
    rw [keep (s.addr+(xs.length+r.val)/g) ((show 24≤ s.addr by omega).trans (Nat.le_add_right ..))]
    exact heap _ (Nat.le_add_right ..) beforeBase
  obtain ⟨t,location,image,frame,bound⟩:=transfer_seed_prefix (copyHead pre) postCall ω z head s g before after row r
    start empty (by omega) gp room (by rw [bl];exact beforeBase.trans ((Nat.le_add_right base ((off+q*(2*D))/w+1)).trans_lt (by simpa only [Nat.add_assoc] using recordFit)))
    prepared.unit prepared.prime prepared.radix (by rw [bl];exact prepared.index)
    (by rw [bl,al];change (b.mem 6).toNat=_;rw [prepared.totalSize];omega)
    prepared.source prepared.factor small fits prepared.width prepared.record prepared.destination prepared.bits
    (by omega) hpos readWord (fun j hj => (savedBit (off+j)).trans (prefixBits j hj))
  rw [site] at location image frame bound
  let d:=run P ω b t
  have init : withPriorWrites b.written z=b := by simp [withPriorWrites,z]
  have replay : d=withPriorWrites b.written (run P ω z t) := by
    change run P ω b t=_
    conv_lhs => rw [←init]
    exact run_prior .. 
  have fresh : (run P ω z t).written ⊆ Finset.range 18∪putFieldCells base (off+q*(2*r.val)) w := by
    simpa only [z,Finset.empty_union] using bound t le_rfl
  have keepMiddle (n : ℕ) (lo : 24≤ n) (hi : n< base) : d.mem n=a.mem n := by
    rw [replay]
    apply Eq.trans (run_mem_of_unwritten P ω z t n ?_) (keep _ lo)
    intro hn
    have h:=fresh hn
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at h
    have first := Nat.le_add_right base ((off+q*(2*r.val))/w)
    rcases h with a|(a|a|a) <;> omega
  refine ⟨13+t,?_⟩
  dsimp only
  rw [run_add]
  change d.pc=pre.length+71 ∧
      CopyRegs d.mem r.val (D-r.val) p (xs.length+D+ys.length) s.addr g base off q xs.length ∧
      (∀ n,s.addr≤ n → n< base → d.mem n=a.mem n) ∧
      (∀ j< q*(2*(r.val+1)),readBit d.mem base (off+j)=
        counterSeedBit (fun k=>((row k).1.val,(row k).2.val)) q j) ∧
      (∀ j,j< off ∨ off+q*(2*D)≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      d.written⊆a.written∪copyCells base off q D w
  refine ⟨?_,args.frame (fun n low up => keepMiddle n (by omega) (by omega)),
    fun n hn hi => keepMiddle n (by omega) hi,?_,?_,?_⟩
  · rw [replay];exact location.trans (by rw [copy_head_length])
  · rw [replay];exact image
  · intro j hj
    rw [replay]
    apply Eq.trans (frame j ?_) (savedBit j)
    rcases hj with hj|hj
    · exact Or.inl hj
    · exact Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 r.isLt)) off).trans hj)
  · rw [replay]
    apply Finset.union_subset
    · exact (fresh.trans (copy_cells_pair le)).trans Finset.subset_union_right
    · exact writes.trans (Finset.union_subset_union_right ((Finset.range_mono (by decide : 24≤71)).trans Finset.subset_union_left))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowInstallRAM -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem install_sampled_row {w p D q base off g : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (s : Packed) (xs ys : List (ZMod p×ZMod p)) (row : Fin D→ZMod p×ZMod p)
    (a₀ : Config w) (pc₀ : a₀.pc=pre.length)
    (regs₀ : CopyRegs a₀.mem 0 D p (xs.length+D+ys.length) s.addr g base off q xs.length)
    (start : s.used=0) (empty : s.value=0) (high : 71≤ s.addr)
    (apart : ∀ r : Fin D,s.addr+(xs.length+r.val)/g< base) (gp : 0< g) (room : 2*g<2^w)
    (radix : p*p<2^w) (twice : 2*D<2^w) (positions : off+q*(2*D)<2^w)
    (fits : 2*q≤ w) (pWidth : p≤2^q) (recordHigh : 71≤ base)
    (recordFit : base+(off+q*(2*D))/w+1<2^w)
    (heap₀ : let all := (xs++List.ofFn row++ys).foldl (fun st z => st.push g (p*p) (digit z)) s
             ∀ n,s.addr≤ n → n< base → (a₀.mem n).toNat=all.mem n) :
    let P:=copyProgram pre post
    ∃ t,let b:=run P ω a₀ t
      b.pc=pre.length+75 ∧ ProjectionSeedsAt b base off q (fun k=>((row k).1.val,(row k).2.val)) ∧
      (∀ j,j< off ∨ off+q*(2*D)≤ j → readBit b.mem base j=readBit a₀.mem base j) ∧
      (∀ n,s.addr≤ n → n< base → b.mem n=a₀.mem n) ∧
      ∀ u≤ t,(run P ω a₀ u).written⊆a₀.written∪copyCells base off q D w := by
  intro P
  let all:=(xs++List.ofFn row++ys).foldl (fun st z => st.push g (p*p) (digit z)) s
  let num:=fun k=>((row k).1.val,(row k).2.val)
  let cells:=copyCells base off q D w
  have hw : 0< w := by by_contra! z;have e:=Nat.eq_zero_of_le_zero z;subst w;simp at room;omega
  have low : Finset.range 71⊆cells := Finset.subset_union_left
  let Inv (a : Config w) (i left : ℕ) := a.pc=pre.length ∧
    CopyRegs a.mem i left p (xs.length+D+ys.length) s.addr g base off q xs.length ∧
    (∀ j< q*(2*i),readBit a.mem base (off+j)=counterSeedBit num q j) ∧
    (∀ j,j< off ∨ off+q*(2*D)≤ j → readBit a.mem base j=readBit a₀.mem base j) ∧
    (∀ n,s.addr≤ n → n< base → a.mem n=a₀.mem n) ∧ a.written⊆a₀.written∪cells
  let Goal (a : Config w) := ∃ t,let b:=run P ω a t
    b.pc=pre.length+75 ∧ ProjectionSeedsAt b base off q num ∧
    (∀ j,j< off ∨ off+q*(2*D)≤ j → readBit b.mem base j=readBit a₀.mem base j) ∧
    (∀ n,s.addr≤ n → n< base → b.mem n=a₀.mem n) ∧ b.written⊆a₀.written∪cells
  have loop (left i : ℕ) (sum : i+left=D) (a : Config w) (inv : Inv a i left) : Goal a := by
    induction left generalizing i a with
    | zero =>
      obtain ⟨loc,regs,im,old,src,foot⟩:=inv
      obtain ⟨pc,_,_,_,keep,wr⟩ := copy_guard (copy_at_guard pre post) ω a loc hw regs.remaining (by omega)
      have same (n : ℕ) (ge : 71≤ n) := keep n (by simp;omega)
      have bit (j : ℕ) := congrArg (fun v : BitVec w=> v.getLsbD (j%w)) (same (base+j/w) (recordHigh.trans (Nat.le_add_right ..)))
      have eq : i=D := by omega
      subst i
      refine ⟨3,by simpa using pc,fun j hj => (bit (off+j)).trans (im j hj),
        fun j hj => (bit j).trans (old j hj),fun n hn hb => (same n (by omega)).trans (src n hn hb),?_⟩
      exact (wr 3 le_rfl).trans (Finset.union_subset foot
        ((show ({8,14} : Finset ℕ)⊆Finset.range 71 by decide).trans (low.trans Finset.subset_union_right)))
    | succ left ih =>
      obtain ⟨loc,regs,im,old,src,foot⟩:=inv
      obtain ⟨pc,_,_,_,keep,wr⟩ := copy_guard (copy_at_guard pre post) ω a loc hw regs.remaining (by omega)
      let b:=run P ω a 3
      have bkeep (n : ℕ) (ge : 60≤ n) : b.mem n=a.mem n := keep n (by simp;omega)
      have bbit (j : ℕ) : readBit b.mem base j=readBit a.mem base j :=
        congrArg (fun v : BitVec w=> v.getLsbD (j%w)) (bkeep (base+j/w) ((show 60≤ base by omega).trans (Nat.le_add_right ..)))
      have bfoot : b.written⊆a₀.written∪cells := (wr 3 le_rfl).trans
        (Finset.union_subset foot ((show ({8,14} : Finset ℕ)⊆Finset.range 71 by decide).trans (low.trans Finset.subset_union_right)))
      let r : Fin D:=⟨i,by omega⟩
      have rem : D-r.val=left+1 := by change D-i=left+1;omega
      have bregs : CopyRegs b.mem i (D-r.val) p (xs.length+D+ys.length) s.addr g base off q xs.length := by
        rw [rem];exact regs.frame (fun n hl _ => bkeep n hl)
      have bh : ∀ n,s.addr≤ n → n< base → (b.mem n).toNat=all.mem n := by
        intro n hs hb
        rw [bkeep n (by omega),src n hs hb]
        exact heap₀ n hs hb
      obtain ⟨t,atNext,restore,source,im',other,charged⟩:=copy_one_pair pre post ω s xs ys row r b
        (by simpa using pc) bregs start empty high (apart r) gp room radix twice positions fits
        ((row r).1.val_lt.trans_le pWidth) recordHigh recordFit bh
        (fun j hj=>(bbit (off+j)).trans (im j hj))
      let d:=run P ω b t
      rw [rem] at restore
      obtain ⟨atJump,nextRegs,nextKeep,nextFoot⟩:=copy_advance ω d restore
        (fun j hj=> by rw [atNext];exact copy_at_next pre post j hj) hw (by change i+1< _;omega)
      let e:=run P ω d 3
      let f:Config w:={e with pc:=pre.length}
      have hop : step P ω e=f := by
        have k : e.pc=pre.length+74 := atJump.trans (by rw [atNext])
        rw [step,k,copy_at_jump]
      have nbit (j : ℕ) : readBit e.mem base j=readBit d.mem base j :=
        congrArg (fun v : BitVec w=> v.getLsbD (j%w)) (nextKeep (base+j/w) (recordHigh.trans (Nat.le_add_right ..)))
      have ready : Inv f (i+1) left := by
        refine ⟨rfl,nextRegs,fun j hj=>(nbit (off+j)).trans (im' j hj),
          fun j hj=>(nbit j).trans ((other j hj).trans ((bbit j).trans (old j hj))),?_,?_⟩
        · intro n hn hb
          exact (nextKeep n (by omega)).trans ((source n hn hb).trans ((bkeep n (by omega)).trans (src n hn hb)))
        · apply nextFoot.trans
          exact Finset.union_subset (charged.trans (Finset.union_subset bfoot Finset.subset_union_right))
            (low.trans Finset.subset_union_right)
      obtain ⟨n,finish⟩:=ih (i+1) (by omega) f ready
      refine ⟨3+t+3+1+n,?_⟩
      have endpoint : run P ω a (3+t+3+1)=f := by
        rw [run_add,run_add,run_add]
        exact hop
      rw [run_add,endpoint]
      exact finish
  have initial : Inv a₀ 0 D := ⟨pc₀,regs₀,by simp,fun _ _=> rfl,fun _ _ _=> rfl,Finset.subset_union_left⟩
  obtain ⟨t,pc,image,frame,held,finished⟩:=loop D 0 (by omega) a₀ initial
  exact ⟨t,pc,image,frame,held,fun u hu => (run_written_mono P ω a₀ hu).trans finished⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowInstallInline -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

private theorem lemma92SeedRowInstallInline_copy_io {w : ℕ} (ω : Tape w) (c : Config w) (t : ℕ) :
    let d:=run localCopyCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have closed : localCopyCode.all lemma92SeedRowInstallInline_noExternal=true := by decide
  have one (z : Config w) : let d:=step localCopyCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : localCopyCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have ok := List.all_eq_true.mp closed i (List.mem_of_getElem? e)
      cases i <;> simp [lemma92SeedRowInstallInline_noExternal] at ok <;> simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨a,b,d⟩:=one (run localCopyCode ω c t)
    rw [run_succ];exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem copy_space {w base off D q : ℕ} (hw : 0< w) :
    (copyCells base off q D w).card*w ≤ q*(2*D)+74*w := by
  let last:=off+q*(2*D)
  have cells:=Finset.card_union_le (Finset.range 71) (Finset.Icc (base+off/w) (base+last/w+1))
  change (copyCells base off q D w).card≤ _ at cells
  rw [Finset.card_range,Nat.card_Icc] at cells
  have carry : last/w≤ off/w+(q*(2*D))/w+1 := by
    rw [show last=off+q*(2*D) from rfl,Nat.add_div hw]
    split <;> omega
  have ordered : off/w≤ last/w := Nat.div_le_div_right (Nat.le_add_right ..)
  have count : (copyCells base off q D w).card≤(q*(2*D))/w+74 := by omega
  have price:=Nat.mul_le_mul_right w count
  rw [Nat.add_mul] at price
  have payload:=Nat.div_mul_le_self (q*(2*D)) w
  omega

theorem install_sampled_row_inline {w p D q base off g entry : ℕ} [NeZero p] {P : Program}
    (site : AtBoundary P localCopyCode entry 75) (ω : Tape w) (s : Packed)
    (xs ys : List (ZMod p×ZMod p)) (row : Fin D→ZMod p×ZMod p)
    (a : Config w) (pc : a.pc=entry)
    (regs : CopyRegs a.mem 0 D p (xs.length+D+ys.length) s.addr g base off q xs.length)
    (start : s.used=0) (empty : s.value=0) (high : 71≤ s.addr)
    (apart : ∀ r : Fin D,s.addr+(xs.length+r.val)/g< base) (gp : 0< g) (room : 2*g<2^w)
    (radix : p*p<2^w) (twice : 2*D<2^w) (positions : off+q*(2*D)<2^w)
    (fits : 2*q≤ w) (pWidth : p≤2^q) (recordHigh : 71≤ base)
    (recordFit : base+(off+q*(2*D))/w+1<2^w)
    (heap : let all := (xs++List.ofFn row++ys).foldl (fun st z => st.push g (p*p) (digit z)) s
            ∀ n,s.addr≤ n → n< base → (a.mem n).toNat=all.mem n) :
    ∃ t,let b:=run P ω a t
      b.pc=entry+75 ∧ ProjectionSeedsAt b base off q (fun k=>((row k).1.val,(row k).2.val)) ∧
      (∀ j,j< off ∨ off+q*(2*D)≤ j → readBit b.mem base j=readBit a.mem base j) ∧
      (∀ n,s.addr≤ n → n< base → b.mem n=a.mem n) ∧
      ∀ u≤ t,let d:=run P ω a u
        d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
        d.written⊆a.written∪copyCells base off q D w ∧
        (∀ h,h∉copyCells base off q D w → d.mem h=a.mem h) ∧
        spaceBits w d ≤ spaceBits w a+q*(2*D)+74*w := by
  let fresh:Config w:={a with written:=∅}
  let z:Config w:={fresh with pc:=0}
  obtain ⟨t,loc,img,out,held,bound⟩:=install_sampled_row [] [] ω s xs ys row z rfl regs start empty high
    apart gp room radix twice positions fits pWidth recordHigh recordFit heap
  let dest:=run localCopyCode ω z t
  have z0 : atBase entry z=fresh := by cases a;subst entry;rfl
  have lastPC : dest.pc=localCopyCode.length := loc
  obtain ⟨k,kt,last,trace⟩:=inline_to_end site ω z dest t rfl lastPC
  rw [z0] at last trace
  have init : withPriorWrites a.written fresh=a := by simp [fresh,withPriorWrites]
  have replay (v : ℕ) : run P ω a v=withPriorWrites a.written (run P ω fresh v) := by
    conv_lhs => rw [←init]
    exact run_prior .. 
  refine ⟨k,?_⟩
  dsimp only
  rw [replay k,last]
  refine ⟨congrArg (entry+·) loc,img,out,held,?_⟩
  intro u hu
  rw [replay u,trace u hu]
  obtain ⟨a',b',c'⟩ := lemma92SeedRowInstallInline_copy_io ω z u
  have ub : (run localCopyCode ω z u).written ⊆ copyCells base off q D w := by
    simpa only [localCopyCode,z,fresh,Finset.empty_union] using bound u (hu.trans kt)
  have total : (run localCopyCode ω z u).written∪a.written ⊆ a.written∪copyCells base off q D w :=
    Finset.union_subset (ub.trans Finset.subset_union_right) Finset.subset_union_left
  refine ⟨a',b',c',total,fun h outside=> run_mem_of_unwritten localCopyCode ω z u h (fun v=> outside (ub v)),?_⟩
  have hw : 0< w := by by_contra! hz;have e:=Nat.eq_zero_of_le_zero hz;subst w;simp at room;omega
  have count := (Finset.card_le_card total).trans (Finset.card_union_le _ _)
  have cost := Nat.mul_le_mul_right w count
  rw [Nat.add_mul] at cost
  have amount := copy_space (base:=base) (off:=off) (q:=q) (D:=D) hw
  change w*((run localCopyCode ω z u).written∪a.written).card ≤ w*a.written.card+q*(2*D)+74*w
  rw [Nat.mul_comm w ((run localCopyCode ω z u).written∪a.written).card,Nat.mul_comm w a.written.card]
  exact cost.trans (by omega)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCopyRecordImage -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem installed_record_seed {w base off cap L b : ℕ} (c d : Config w)
    (s : HSeed L b) (tail : List Bool) (fits : hashQ b*(2*hashRounds L b)≤ cap)
    (fresh : HeaderImage c base off (List.replicate cap false++tail))
    (pairs : ProjectionSeedsAt d base off (hashQ b) (counterSeedRow s))
    (pres : ∀ j,off+hashQ b*(2*hashRounds L b)≤ j → readBit d.mem base j=readBit c.mem base j) :
    HeaderImage d base off (List.ofFn (counterRecordSeed (cap:=cap) s)++tail) := by
  obtain ⟨zero,rest⟩:=(header_image_append_iff c _ _).mp fresh
  apply (header_image_append_iff d _ _).mpr
  constructor
  · intro j hj
    have inCap : j< cap := by simpa using hj
    rw [List.getElem?_eq_getElem hj,Option.getD_some,List.getElem_ofFn]
    change readBit d.mem base (off+j)=counterSeedBit (counterSeedRow s) (hashQ b) j
    by_cases used : j< hashQ b*(2*hashRounds L b)
    · exact pairs j used
    · have hz:=zero j (by simpa using inCap)
      rw [pres _ (by omega),counter_seed_padding _ (by omega)]
      simpa only [List.getElem?_eq_getElem (by simpa using inCap : j<(List.replicate cap false).length),
        List.getElem_replicate,Option.getD_some] using hz
  · simp only [List.length_ofFn,List.length_replicate] at rest ⊢
    intro j hj
    rw [pres _ (by omega)]
    exact rest j hj

theorem installed_seed_in_hierarchy {w base start cap L b : ℕ} (c d : Config w)
    (s : HSeed L b) (head tail : List Bool) (fits : hashQ b*(2*hashRounds L b)≤ cap)
    (fresh : HeaderImage c base start (head++(List.replicate cap false++tail)))
    (pairs : ProjectionSeedsAt d base (start+head.length) (hashQ b) (counterSeedRow s))
    (pres : ∀ j,j< start+head.length ∨ start+head.length+hashQ b*(2*hashRounds L b)≤ j →
      readBit d.mem base j=readBit c.mem base j) :
    HeaderImage d base start (head++(List.ofFn (counterRecordSeed (cap:=cap) s)++tail)) := by
  obtain ⟨first,rest⟩:=(header_image_append_iff c _ _).mp fresh
  apply (header_image_append_iff d _ _).mpr
  refine ⟨?_,installed_record_seed c d s tail fits rest pairs (fun j hj => pres j (Or.inr hj))⟩
  intro j hj
  exact (pres (start+j) (Or.inl (Nat.add_lt_add_left hj start))).trans (first j hj)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainRecordInitialized -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof OnlineReport

theorem initialize_trained_layout (pre post : Program) :
    let Q:=pre++initializeTrainedCode pre.length++post
    (∀ j<58,Q[pre.length+j]?=trainLockedCode[j]?) ∧
      AtBoundary Q localCopyCode (pre.length+58) 75 := by
  intro Q
  constructor
  · intro j hj
    simpa only [Q,initializeTrainedCode,List.append_assoc] using inline_append pre trainLockedCode
      ((localCopyCode.take 75).map (offsetInstr (pre.length+58))++post) j (show j<58 from hj)
  · have placed:=atBoundary_append (pre++trainLockedCode) localCopyCode post 75 (by decide)
    simpa only [Q,initializeTrainedCode,List.length_append,show trainLockedCode.length=58 from rfl,
      List.append_assoc] using placed

theorem initialize_trained_record {w σ m i base count h L b g tailWidth : ℕ}
    [NeZero (hashPrime b)] {Q : Program} (ω : Tape w) (c : Config w)
    (head u v : Label) (earlier : List Bool) (s : Packed) (seed : HSeed L b)
    (xs ys : List (ZMod (hashPrime b)×ZMod (hashPrime b)))
    (probe : trainingProbeRep (packedLabelWord w σ m i) c (.fixed head u count v))
    (goodU : Coded σ m i u) (goodV : Coded σ m i v)
    (metadataSite : ∀ j<58,Q[c.pc+j]?=trainLockedCode[j]?)
    (copySite : AtBoundary Q localCopyCode (c.pc+58) 75) :
    let off := earlier.length
    let pos := off+2*h
    let width := levelBits σ m i
    let F := 2*width+3*Nat.clog 2 (count+2)+1
    let D := hashRounds L b
    let q := hashQ b
    let p := hashPrime b
    let row := counterRecordPrefix h width count (counterRecordSeed (cap:=h) seed) (fun _=> false)
      (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val)
      (0,alphaOf v) 0 ⟨count+1,by omega⟩
    let R := insert 25 (putFieldCells base pos w)∪copyCells base off q D w
    HeaderImage c base 0 (earlier++List.replicate (h+h+F+tailWidth) false) →
    (c.mem 20).toNat=w → (c.mem 21).toNat=base → (c.mem 22).toNat=off →
    (c.mem 23).toNat=width → (c.mem 24).toNat=Nat.clog 2 (count+2) → (c.mem 26).toNat=h →
    (c.mem 14).toNat=i → (c.mem 171).toNat=σ → F≤ w → pos<2^w → base+pos/w+1<2^w →
    CopyRegs c.mem 0 D p (xs.length+D+ys.length) s.addr g base off q xs.length →
    s.used=0 → s.value=0 → 71≤ s.addr → (∀ r : Fin D,s.addr+(xs.length+r.val)/g< base) →
    0< g → 2*g<2^w → p*p<2^w → 2*D<2^w → off+q*(2*D)<2^w →
    2*q≤ w → p≤2^q → q*(2*D)≤ h → 71≤ base → base+(off+q*(2*D))/w+1<2^w →
    (let all := (xs++List.ofFn seed++ys).foldl (fun st z=> st.push g (p*p) (digit z)) s
     ∀ n,s.addr≤ n → n< base → (c.mem n).toNat=all.mem n) →
    ∃ t,let d := run Q ω c t
      d.pc=c.pc+133 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      HeaderImage d base 0 (earlier++(row++List.replicate tailWidth false)) ∧
      (∀ j,j< off ∨ pos+F≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      (∀ n,s.addr≤ n → n< base → d.mem n=c.mem n) ∧
      (∀ n∉R,d.mem n=c.mem n) ∧ ∀ j≤ t,(run Q ω c j).written⊆c.written∪R := by
  intro off pos width F D q p row R old word heap origin label depth hashReg idx alphabet fits ptr cap
    regs start empty high apart gp room radix twice positions pairFit pWidth used safe endFit source
  let z : Fin h→Bool := fun _=> false
  let tail := List.replicate tailWidth false
  let prev := List.replicate F false
  let a:=run Q ω c 58
  let M:=insert 25 (putFieldCells base pos w)
  let C:=copyCells base off q D w
  have blank : HeaderImage c base 0 (earlier++(List.ofFn z++(List.ofFn z++(prev++tail)))) := by
    simpa only [z,prev,tail,List.ofFn_const,List.replicate_add,List.append_assoc] using old
  obtain ⟨atA,inA,outA,coinA,init,away,keep,charged⟩ :=
    train_locked_record ω c head u v probe goodU goodV metadataSite earlier prev tail z z
      (by simp [prev,F,width]) blank word heap origin label depth hashReg idx alphabet (by omega)
      fits ptr cap
  have frame (n : ℕ) (lo : 26≤ n) (hi : n< base) : a.mem n=c.mem n := by
    apply keep
    have ge : base≤ base+pos/w := Nat.le_add_right _ _
    change n∉insert 25 (putFieldCells base pos w)
    simp only [putFieldCells,Finset.mem_insert,Finset.mem_union,Finset.mem_range,Finset.mem_singleton]
    omega
  have saved := regs.frame (fun j lo hi=> frame j (by omega) (by omega))
  have sample : let all := (xs++List.ofFn seed++ys).foldl (fun st z=> st.push g (p*p) (digit z)) s
      ∀ n,s.addr≤ n → n< base → (a.mem n).toNat=all.mem n := by
    intro all n lo hi
    rw [frame n (by omega) hi]
    exact source n lo hi
  obtain ⟨t,atD,pairs,outside,kept,trace⟩:=install_sampled_row_inline copySite ω s xs ys seed a atA
    saved start empty high apart gp room radix twice positions pairFit pWidth safe endFit sample
  let d:=run Q ω a t
  let controlBits := trainMetadataBits width count (packedLabelWord w σ m i u).toNat
    (packedLabelWord w σ m i v).toNat (alphaOf v)
  let rest := List.ofFn z++(controlBits++tail)
  have fresh : HeaderImage a base 0 (earlier++(List.replicate h false++rest)) := by
    simpa only [z,rest,controlBits,width,trainMetadataBits,counterRecordPrefix,counterField,List.ofFn_const,Fin.val_zero,Nat.mul_zero,Nat.zero_add,List.append_assoc] using init
  have placed : ProjectionSeedsAt d base (0+earlier.length) q (counterSeedRow seed) := by
    have coord : (fun k : Fin D => ((seed k).1.val,(seed k).2.val))=counterSeedRow seed := by
      funext k
      rfl
    rw [Nat.zero_add,←coord]
    exact pairs
  have img := installed_seed_in_hierarchy a d seed earlier rest used fresh placed
    (by simpa only [Nat.zero_add,off] using outside)
  have complete : HeaderImage d base 0 (earlier++(row++tail)) := by
    simpa only [row,z,rest,controlBits,trainMetadataBits,counterRecordPrefix,counterField,List.ofFn_const,Fin.val_zero,Nat.mul_zero,Nat.zero_add,List.append_assoc] using img
  obtain ⟨inD,outD,coinD,chargeD,other,_⟩:=trace t le_rfl
  have size : prev.length=F := by simp [prev]
  have ext (j : ℕ) (hj : j< off ∨ pos+F≤ j) : readBit d.mem base j=readBit c.mem base j := by
    have afterSeed : j< off ∨ off+q*(2*D)≤ j := by dsimp [pos] at hj;omega
    apply (outside j afterSeed).trans
    apply away
    change j< pos ∨ pos+prev.length≤ j
    rw [size]
    dsimp [pos];omega
  have memory : d.written⊆c.written∪R := by
    have msub : M⊆R := Finset.subset_union_left
    have csub : C⊆R := Finset.subset_union_right
    apply chargeD.trans
    exact Finset.union_subset ((charged 58 le_rfl).trans (Finset.union_subset_union_right msub))
      (csub.trans Finset.subset_union_right)
  refine ⟨58+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨atD.trans (by omega),inD.trans inA,outD.trans outA,coinD.trans coinA,complete,ext,?_,?_,?_⟩
  · intro n lo hi
    exact (kept n lo hi).trans (frame n (by omega) hi)
  · intro n hn
    exact (other n (fun hc=> hn (Finset.mem_union_right M hc))).trans
      (keep n (fun hm=> hn (Finset.mem_union_left C hm)))
  · intro j hj
    apply (run_written_mono Q ω c hj).trans
    rw [run_add]
    exact memory

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ProjectionRegionBudget -/
section
namespace ExactPatternStream.HashProof
open ImplementationProof

theorem projection_workspace_bits (D b : ℕ) (hb : 4 ≤ b) :
    projectionRegionBits D b + projectionJobBits D b ≤ 10*b*(D+1) := by
  have q : 2*hashQ b ≤ b := by unfold hashQ; omega
  exact projection_bank_budget b (hashQ b) D hb q

theorem projection_workspace_fits {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (B : List Level) (i : ℕ) (long : hashB σ m < hashInputWidth σ m B i) :
    let b := hashB σ m
    let D := hashRounds (hashInputWidth σ m B i) b
    projectionRegionBits D b + projectionJobBits D b ≤ countHashBits σ m i (lvl B i).c := by
  dsimp only
  let L := hashInputWidth σ m B i
  let b := hashB σ m
  let d := Nat.clog 2 ((lvl B i).c+2)
  have large : 1 < bigL σ m := by
    unfold bigL
    have h : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    omega
  have hb : 4 ≤ b := by
    have h : 0 < Nat.clog 2 (bigL σ m) := Nat.clog_pos (by decide) large
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  let tail := 3*d + (if i=0 then bigL σ m else 0)
  have castTail : (tail:ℝ) = 3*(d:ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
    dsimp [tail]
    split_ifs <;> push_cast <;> rfl
  have logle : Real.logb 2 (2+(L:ℝ)/b) ≤ (tail:ℝ) := by
    rw [castTail]
    exact packed_level_log hσ hm B i
  let total := projectionRegionBits (hashRounds L b) b + projectionJobBits (hashRounds L b) b
  have hcast : (total:ℝ) ≤ (10*b*(hashRounds L b+1):ℕ) := by
    exact_mod_cast projection_workspace_bits (hashRounds L b) b hb
  have rate := hcast.trans (projection_bits_le long hb)
  have final : (total:ℝ) ≤ (countHashBits σ m i (lvl B i).c:ℝ) := by
    change (total:ℝ) ≤ ((170*b*tail:ℕ):ℝ)
    push_cast
    exact rate.trans (mul_le_mul_of_nonneg_left logle (by positivity))
  exact_mod_cast final

end ExactPatternStream.HashProof
end

/- Stage.TrainRecordWidth -/
section
namespace ExactPatternStream.MachineProof

theorem train_record_width {k n m σ count w : ℕ} (i : ℕ)
    (lengths : m≤ n) (alphabet : σ≤ n^k) (arity : count≤ m+1)
    (wide : (1024*(k+1))*ell n≤ w) :
    2*levelBits σ m i+3*Nat.clog 2 (count+2)+1≤ w := by
  let e:=ell n
  let a:=(k+1)*e
  have pos : 1≤ e := le_max_left _ _
  have leA : e≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have cap : n+1≤2^e := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have sig : σ≤2^a := calc
    σ ≤ (2^e)^k := alphabet.trans (Nat.pow_le_pow_left (by omega : n≤2^e) _)
    _ = 2^(e*k) := by rw [pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a];rw [Nat.mul_comm e k,Nat.succ_mul];omega)
  have mp : m≤2^a := lengths.trans ((show n≤2^e by omega).trans (Nat.pow_le_pow_right (by decide) leA))
  have maxLog : Nat.clog 2 (m+σ)≤ a+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have big : bigL σ m≤8*(a+1) := Nat.mul_le_mul_left 8 maxLog
  have self (x : ℕ) : Nat.clog 2 x≤ x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have node : 2+hashB σ m+bCnt σ m ≤ 21*bigL σ m+4 := by
    have x:=self (bigL σ m)
    have y:=self (4*bigL σ m)
    have z:=self (bigL σ m+1)
    unfold hashB bCnt kCnt expBits
    omega
  have root : Nat.clog 2 (σ+2)≤ a+2 := by
    apply Nat.clog_le_of_le_pow
    have p : 0<2^a := Nat.two_pow_pos _
    rw [pow_succ,pow_succ];omega
  have labels : levelBits σ m i≤168*a+172 := by
    unfold levelBits
    split <;> omega
  have small : Nat.clog 2 (count+2)≤ e+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_succ]
    omega
  change 1024*(k+1)*e≤ w at wide
  rw [Nat.mul_assoc] at wide
  change 1024*a≤ w at wide
  omega

end ExactPatternStream.MachineProof
end

/- Stage.PrimeSearchRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

namespace PrimeSearch

theorem signed_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let w:=(64*(k+2)+3)*ell n
    2*hashPrime (hashB σ m)<2^w ∧ 2*(residualPrime n m σ : ℕ)<2^w := by
  obtain ⟨small,large⟩:=seed_moduli_fit k n m σ hmn hn hσ
  have positive:=MainProof.ell_pos n
  have exponent : (64*(k+2)+2)*ell n+1≤(64*(k+2)+3)*ell n := by nlinarith
  have grow : 2^((64*(k+2)+2)*ell n+1) ≤ 2^((64*(k+2)+3)*ell n) :=
    Nat.pow_le_pow_right (by decide) exponent
  rw [pow_succ'] at grow
  exact ⟨(Nat.mul_lt_mul_of_pos_left small (by decide : 0<2)).trans_le grow,
    (Nat.mul_lt_mul_of_pos_left large (by decide : 0<2)).trans_le grow⟩

end PrimeSearch
end ExactPatternStream.ImplementationProof
end

/- Stage.ResidualPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_boot_operands (m σ n : ℕ) :
    4*(m+σ) ≤ 2*(residualPrime n m σ : ℕ) := by
  let p : ℕ := residualPrime n m σ
  change 4*(m+σ) ≤ 2*p
  by_cases small : m+σ ≤ 1
  · have pmin : 2 ≤ p := (residualPrime n m σ).property.two_le
    omega
  · let e := Nat.clog 2 (m+σ)
    have ep : 0 < e := Nat.clog_pos (by decide) (by omega)
    have xle : m+σ ≤ 2^e := Nat.le_pow_clog (by decide) _
    have expo : e+1 ≤ 4*bigL σ m := by change e+1 ≤ 4*(8*e); omega
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) expo
    rw [pow_succ] at bound
    have gt : 2^(4*bigL σ m) < p := (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.1
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRowWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open MainProof HashProof

theorem width_from_headers {k n m σ : ℕ} (hm : 1≤ m) (hmn : m≤ n) (hn : 3≤ n)
    (hσ : 1≤ σ) (bound : σ≤ n^k) :
    let w:=(8*(64*(k+2)+2))*ell n
    let q:=hashQ (hashB σ m)
    2*blockLen σ m<2^w ∧ 0< q ∧ 2*q< w ∧ hashPrime (hashB σ m)≤2^q ∧ (hashPrime (hashB σ m))^2<2^w := by
  let d:=(64*(k+2)+2)*ell n
  let w:=8*d
  have width_eq : (8*(64*(k+2)+2))*ell n=w := by simp [w,d,Nat.mul_assoc]
  dsimp only
  rw [width_eq]
  have cover : 2^(4*bigL σ m)<2^d :=
    (residualPrime_bounds k n m σ hmn hn bound).1.trans (seed_moduli_fit k n m σ hmn hn bound).2
  have ll : 4*bigL σ m< d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cover
  have logle : Nat.clog 2 (bigL σ m)≤ bigL σ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨_,r,hs⟩:=packed_widths hσ hm
  have raw : levelBits σ m 0< w := by dsimp [w]; omega
  have node : levelBits σ m 1< w := by
    have hn:=hs 1 (by decide)
    unfold hashB at hn
    dsimp [w]; omega
  have header : m+3 ≤ 2^(ell n+1) := by rw [pow_succ]; have:=lt_pow_ell n; omega
  have bp : Nat.clog 2 (bigL σ m)>0 := by
    have a : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    apply Nat.clog_pos (by decide)
    unfold bigL; omega
  have b4 : 4≤ hashB σ m := by unfold hashB; omega
  have qpos : 0< hashQ (hashB σ m) := by unfold hashQ; omega
  have lo : ell n≤ d := by
    have := Nat.le_mul_of_pos_left (ell n) (show 0<64*(k+2)+2 by omega)
    exact this
  have dpos : 2≤ d := by
    have :=Nat.mul_le_mul_left (64*(k+2)+2) (ell_pos n)
    dsimp [d]; omega
  have cnt : Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2 ≤ 2*w := by
    simp [levelBits] at raw node
    omega
  have width_bits : 2*w≤2^(d+4) := by
    have cover : d≤2^d := Nat.lt_two_pow_self.le
    dsimp [w]; rw [pow_add]; norm_num; omega
  have block : 2*blockLen σ m<2^w := calc
    _ ≤ 2 * (2^(ell n+1) * 2^(d+4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul header (cnt.trans width_bits))
    _ = 2^(1+(ell n+1)+(d+4)) := by simp only [pow_add,pow_one,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have hb : 2+hashB σ m+bCnt σ m< w := by simpa [levelBits] using node
  have both : 2*hashQ (hashB σ m)< w := by unfold hashQ; omega
  have pcap:=(prime_interval _ b4).2
  refine ⟨block,qpos,both,pcap,?_⟩
  calc
    _ ≤ (2^(hashQ (hashB σ m)))^2 := Nat.pow_le_pow_left pcap _
    _ = 2^(2*hashQ (hashB σ m)) := by rw [←pow_mul,Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) both

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_bounds {k n m σ w : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 3 ≤ n)
    (hs : 1 ≤ σ) (bound : σ ≤ n^k) (wide : (8*(64*(k+2)+2))*ell n ≤ w) :
    let ph := hashPrime (hashB σ m)
    let pr : ℕ := residualPrime n m σ
    let L := bigL σ m
    let q := hashQ (hashB σ m)
    let g := w/(2*q)
    n < 2^w ∧ 2*pr < 2^w ∧ 2*ph < 2^w ∧ 4*(m+σ) < 2^w ∧
      4*(L+1) < 2^w ∧ 4*(σ+2) < 2^w ∧ 0 < w ∧ 2*blockLen σ m < 2^w ∧
      0 < q ∧ 2*q < w ∧ 0 < g ∧ 2*g < 2^w ∧ ph*ph < 2^w ∧ (ph*ph)^g ≤ 2^w := by
  intro ph pr L q g
  let W := (8*(64*(k+2)+2))*ell n
  have pow : 2^W ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have minExp : (64*(k+2)+3)*ell n ≤ w := (Nat.mul_le_mul_right (ell n)
    (show 64*(k+2)+3 ≤ 8*(64*(k+2)+2) by omega)).trans wide
  have powS := Nat.pow_le_pow_right (by decide : 0 < 2) minExp
  obtain ⟨hph,hpr⟩ := PrimeSearch.signed_fits k n m σ hmn hn bound
  have rCap : 2*pr < 2^w := hpr.trans_le powS
  have pCap : 2*ph < 2^w := hph.trans_le powS
  obtain ⟨block,qpos,qFit,field,square⟩ := width_from_headers hm hmn hn hs bound
  have qword : 2*q < w := qFit.trans_le wide
  let a := Nat.clog 2 (m+σ)
  have ap : 0 < a := Nat.clog_pos (by decide) (by omega)
  have Lp : 0 < L := by change 0 < 8*a; omega
  have peak : 2^(4*L) < pr := (firstPrimeAbove_spec (x:=2^(4*L)) (by positivity)).2.1
  have cover : m+σ ≤ 2^a := Nat.le_pow_clog (by decide) _
  have two : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ap
  have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+3 ≤ 4*L by change a+3 ≤ 4*(8*a); omega)
  rw [pow_add] at shift
  norm_num at shift
  have sigmaFit : 4*(σ+2) < 2^w := by omega
  have powerL : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have pad := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+2 ≤ 4*L by omega)
  rw [pow_add] at pad
  norm_num at pad
  have logFit : 4*(L+1) < 2^w := by omega
  have ncap : n < 2^w := (MainProof.lt_pow_ell n).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (show 0 < 8*(64*(k+2)+2) by omega)).trans wide))
  have denom : 0 < 2*q := by change 0 < hashQ (hashB σ m) at qpos; dsimp [q]; omega
  have gp : 0 < g := Nat.div_pos qword.le denom
  have packed : (2*q)*g ≤ w := Nat.mul_div_le _ _
  have twice : 2*g ≤ w := (Nat.mul_le_mul_right g (by omega : 2 ≤ 2*q)).trans packed
  have squareFit : ph*ph < 2^w := by simpa [ph,pow_two] using square.trans_le pow
  have capacity : (ph*ph)^g ≤ 2^w := calc
    (ph*ph)^g ≤ (((2:ℕ)^q)*2^q)^g := Nat.pow_le_pow_left (Nat.mul_le_mul field field) _
    _ = 2^((2*q)*g) := by rw [←pow_add,←pow_mul]; congr 2; omega
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) packed
  refine ⟨ncap,rCap,pCap,(residual_boot_operands m σ n).trans_lt rCap,logFit,sigmaFit,by omega,
    block.trans_le pow,qpos,qword,gp,twice.trans_lt Nat.lt_two_pow_self,squareFit,capacity⟩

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

/- Stage.FirstPublicRecordBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof

theorem counted_seed_bits_fit {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (B : List Level) (i : ℕ) :
    let b := hashB σ m
    let L := hashInputWidth σ m B i
    hashQ b * (2 * hashRounds L b) ≤ countHashBits σ m i (lvl B i).c := by
  intro b L
  by_cases short : L ≤ b
  · simp [hashRounds, short]
  · have bank := projection_workspace_fits hσ hm B i (lt_of_not_ge short)
    let d := hashRounds L b
    let q := hashQ b
    change d*(4*q+2)+4*q+(d+1)*(4*q+2) ≤ _ at bank
    change q*(2*d) ≤ _
    exact le_trans (by nlinarith : q*(2*d) ≤ d*(4*q+2)+4*q+(d+1)*(4*q+2)) bank

end ExactPatternStream.ImplementationProof.SeedRow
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

private theorem lemma92TrainedScannedParent_scan_copy {w σ m j count base start : ℕ} {a d : Config w} {h u v : Label}
    (s : PositiveHashScan σ m j count base start h u v a) (keep : ∀ j,j<60 → d.mem j=a.mem j) :
    PositiveHashScan σ m j count base start h u v d := by
  obtain ⟨p1,p2,p3,p10,p12,p34,p35,p36,p32,p37,p39,p42,p43⟩:=s
  constructor <;> simp only [keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),keep 10 (by decide),
    keep 12 (by decide),keep 34 (by decide),keep 35 (by decide),keep 36 (by decide),keep 32 (by decide),
    keep 37 (by decide),keep 39 (by decide),keep 42 (by decide),keep 43 (by decide)] <;> assumption

attribute [local irreducible] DynBrooks.run

theorem trained_parent_from_record_framed {σ K w e base start tail : ℕ} {Q : Program} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (npos : 3≤ T.length) (alphabet : σ≤ T.length^K)
    (word : 2048*(K+1)*ell T.length≤ w) (i : ℕ) (active : i+1< topIndex (seededBuild P T seed))
    (coins : ℕ→BitVec w) (c : Config w) (pc : c.pc=e) (site : ScannedParentAt Q e) (safe : 512≤ base)
    (hashWidth : (c.mem 141).toNat=hashB σ P.length) (size : (c.mem 75).toNat=Nat.clog 2 (P.length+σ)) :
    let L:=lvl (seededBuild P T seed) (i+1)
    let D:=lvl (seededBuild P T seed) (i+1+1)
    let cap:=countHashBits σ P.length (i+1) L.c
    PositiveHashScan σ P.length (i+1) L.c base start (patternHead L) L.u L.v c →
    HeaderImage c base start (trainedScanPayload seed w (i+1) L.c tail L.u L.v) →
    start+2*cap<2^w → base+(start+2*cap)/w+1<2^w →
    ∃ t,let z:=run Q coins c t
      z.pc=e+2281 ∧ z.mem 37=packedLabelWord w σ P.length (i+1+1) (patternHead D) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ r,PromotionKeeps r base → z.mem r=c.mem r) ∧
      (∀ x,x< start+cap ∨ start+2*cap≤ x → readBit z.mem base x=readBit c.mem base x) ∧
      ∀ s≤ t,(run Q coins c s).written⊆c.written∪(Finset.range 512∪guardedRecordArea base (start+2*cap) w) := by
  intro L D cap scan image bitEnd wordEnd
  let m:=P.length
  let area:=c.written∪(Finset.range 512∪guardedRecordArea base (start+2*cap) w)
  let d:=run Q coins c 4
  obtain ⟨atD,dmem,din,dout,dco,dw⟩:=reg_circuit Q coins keepScanProbe c (pc.symm ▸ site.save)
  have saved (j : ℕ) (s0 : j≠300) (s1 : j≠301) (s2 : j≠302) (s3 : j≠303) : d.mem j=c.mem j:=by
    rw [show d.mem=regEval keepScanProbe c.mem from dmem]
    simp [keepScanProbe,regEval,Assignment.apply,Function.update_of_ne,s0,s1,s2,s3]
  have slow (j : ℕ) (h : j<60) : d.mem j=c.mem j:=saved j (by omega) (by omega) (by omega) (by omega)
  have source : d.mem 300=c.mem 37 ∧ d.mem 301=c.mem 39 ∧ d.mem 302=c.mem 42 ∧ d.mem 303=c.mem 43:=by
    rw [show d.mem=regEval keepScanProbe c.mem from dmem]
    simp [keepScanProbe,regEval,Assignment.apply,RegOp.eval]
  have img : HeaderImage d base start (trainedScanPayload seed w (i+1) L.c tail L.u L.v):=by
    intro j hj
    have high : 512≤ base+(start+j)/w:=safe.trans (Nat.le_add_right _ _)
    have different (u : ℕ) (hu : u<512) : base+(start+j)/w≠u:=Nat.ne_of_gt (hu.trans_le high)
    rw [readBit,saved (base+(start+j)/w) (different 300 (by decide)) (different 301 (by decide))
      (different 302 (by decide)) (different 303 (by decide))]
    exact image j hj
  have posD : d.pc=e+4:=atD.trans (by rw [pc];rfl)
  obtain ⟨s,ret,dig,inp,out,co,frame,exterior,foot⟩:=trained_positive_hash P T seed hm mn hn npos alphabet word i active
    coins d posD site.scan (by omega) (lemma92TrainedScannedParent_scan_copy scan slow) img bitEnd wordEnd
  let a:=run Q coins d s
  let b:=run Q coins a 5
  have loc : a.pc=e+2142:=ret
  obtain ⟨atB,bmem,bi,bo,bc,bw⟩:=reg_circuit Q coins restoreScanProbe a (loc.symm ▸ site.restore)
  have bpc : b.pc=e+2147:=atB.trans (by rw [loc];rfl)
  have get (j : ℕ) (lo : 60≤ j) (hi : j< base) : a.mem j=d.mem j:=frame j lo hi
  have fixed : trainingProbeRep (packedLabelWord w σ m (i+1)) b (.fixed (patternHead L) L.u L.c L.v):=by
    change b.mem 6=_ ∧ b.mem 3=1 ∧ b.mem 1=_ ∧ b.mem 2=_ ∧ b.mem 0=_
    rw [show b.mem=regEval restoreScanProbe a.mem from bmem]
    simp only [restoreScanProbe,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : 6≠0),Function.update_of_ne (by decide : 6≠1),
      Function.update_of_ne (by decide : 6≠2),Function.update_of_ne (by decide : 6≠3)]
    have n : c.mem 43=BitVec.ofNat w L.c:=by rw [←scan.countWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp [get 300 (by decide) (by omega),get 301 (by decide) (by omega),get 302 (by decide) (by omega),
      get 303 (by decide) (by omega),source.1,source.2.1,source.2.2.1,source.2.2.2,scan.head,scan.repeated,scan.lastLabel,n,m]
  have kept (j : ℕ) (lo : 60≤ j) (hi : j<300) : b.mem j=c.mem j:=by
    rw [show b.mem=regEval restoreScanProbe a.mem from bmem]
    have same : regEval restoreScanProbe a.mem j=a.mem j:=by
      have j0 : j≠0:=by omega
      have j1 : j≠1:=by omega
      have j2 : j≠2:=by omega
      have j3 : j≠3:=by omega
      have j6 : j≠6:=by omega
      simp [restoreScanProbe,regEval,Assignment.apply,Function.update_of_ne,j0,j1,j2,j3,j6]
    rw [same,get j lo (by omega),saved j (by omega) (by omega) (by omega) (by omega)]
  have bdig : b.mem 41=a.mem 41:=by rw [show b.mem=regEval restoreScanProbe a.mem from bmem];rfl
  obtain ⟨z,bz,endPC,head⟩:=locked_probe_full_parent P T seed hm mn hn npos alphabet word i active
    coins b bpc site.pack ((congrArg BitVec.toNat (kept 141 (by decide) (by decide))).trans hashWidth)
    ((congrArg BitVec.toNat (kept 75 (by decide) (by decide))).trans size) fixed
    ((congrArg BitVec.toNat bdig).trans dig)
  have dFoot : d.written⊆area:=by
    rw [show d.written=c.written∪regCells keepScanProbe from dw]
    exact Finset.union_subset Finset.subset_union_left
      (((by decide : regCells keepScanProbe⊆Finset.range 512).trans Finset.subset_union_left).trans Finset.subset_union_right)
  have aFoot : a.written⊆area:=(foot s le_rfl).trans (Finset.union_subset dFoot
    ((Finset.union_subset_union_left (Finset.range_mono (by decide : 60≤512))).trans Finset.subset_union_right))
  have bFoot : b.written⊆area:=by
    rw [show b.written=a.written∪regCells restoreScanProbe from bw]
    exact Finset.union_subset aFoot
      (((by decide : regCells restoreScanProbe⊆Finset.range 512).trans Finset.subset_union_left).trans Finset.subset_union_right)
  have preserved (r : ℕ) (hr : PromotionKeeps r base) : z.mem r=c.mem r:=by
    obtain ⟨lo,bank,ub⟩:=hr
    have away : r∉firstCounterScratch:=by simp [firstCounterScratch];omega
    have untouched : r∉regCells restoreScanProbe:=by simp [regCells,restoreScanProbe];omega
    have restore : b.mem r=a.mem r:=by rw [show b.mem=regEval restoreScanProbe a.mem from bmem];exact regEval_preserves _ _ _ untouched
    exact (bz.frame r away).trans (restore.trans ((get r (by omega) ub).trans (saved r (by omega) (by omega) (by omega) (by omega))))
  have outside (x : ℕ) (hx : x< start+cap ∨ start+2*cap≤ x) :
      readBit z.mem base x=readBit c.mem base x := by
    let addr:=base+x/w
    have hi : 512≤ addr:=safe.trans (Nat.le_add_right ..)
    have endWord : z.mem addr=b.mem addr:=bz.frame addr (by simp [firstCounterScratch];omega)
    have restoreWord : b.mem addr=a.mem addr:=by
      rw [show b.mem=regEval restoreScanProbe a.mem from bmem]
      exact regEval_preserves _ _ _ (by simp [regCells,restoreScanProbe];omega)
    have saveWord : d.mem addr=c.mem addr:=saved addr (by omega) (by omega) (by omega) (by omega)
    calc
      readBit z.mem base x = readBit a.mem base x := by
        unfold readBit
        rw [show z.mem (base+x/w)=a.mem (base+x/w) from endWord.trans restoreWord]
      _ = readBit d.mem base x := exterior x hx
      _ = readBit c.mem base x := by
        unfold readBit
        rw [show d.mem (base+x/w)=c.mem (base+x/w) from saveWord]
  have zFoot : z.written⊆area:=bz.writes.trans (Finset.union_subset bFoot
    (((by decide : firstCounterScratch⊆Finset.range 512).trans Finset.subset_union_left).trans Finset.subset_union_right))
  have path : Reach Q coins c z:=Reach.trans (Reach.trans (⟨4,rfl⟩ : Reach Q coins c d) (⟨s,rfl⟩ : Reach Q coins d a))
    (Reach.trans (⟨5,rfl⟩ : Reach Q coins a b) bz.reach)
  obtain ⟨t,rt⟩:=path
  refine ⟨t,?_⟩
  dsimp only
  rw [rt]
  exact ⟨endPC,head,bz.input.trans (bi.trans (inp.trans din)),bz.output.trans (bo.trans (out.trans dout)),
    bz.coins.trans (bc.trans (co.trans dco)),preserved,outside,fun j hj=>(run_written_mono Q coins c hj).trans (rt.symm ▸ zFoot)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem trained_parent_address_bounds (k : ℕ) : ∃ C : ℕ,2048*(k+1)≤ C ∧ ∀ {σ w : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length →
    σ≤ T.length^k → C*ell T.length≤ w → ∀ j,j< topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let off:=trainedPayloadStart σ m n B j
    let cap:=countHashBits σ m j (lvl B j).c
    off+2*cap<2^w ∧ ∀ g,recordsBaseAfterSeeds 512 (68*bigL σ m) g+(off+2*cap)/w+1<2^w := by
  obtain ⟨A,offsets⟩:=count_records_offsets_fit k
  let M:=max A (2048*(k+1))
  have enough : 2048*(k+1)≤ M:=le_max_right A _
  refine ⟨M+2,by omega,?_⟩
  intro σ w P T seed hm mn hn alphabet wide j live m n B off cap
  let u:=M*ell n
  have epos:=MainProof.ell_pos n
  have uWide : u+2≤ w:=by change (M+2)*ell n≤ w at wide;rw [Nat.add_mul] at wide;dsimp [u];omega
  have spare : 4*(2^u)≤2^w:=by
    have p:=Nat.pow_le_pow_right (by decide : 0<2) uWide
    rw [pow_add] at p;omega
  have bound : trainedHeapBits σ m n B (j+1)<2^u:=
    (offsets P T seed hn hm mn alphabet (j+1) live).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left ..)))
  have data : off+2*cap<2^u:=(trained_parent_area_cover σ m n B j).trans_lt bound
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have first:=(first_record_address_bounds (j:=0) hm mn hn σpos alphabet (Nat.zero_le _)
    (Nat.mul_le_mul_right (ell n) (le_max_right A (2048*(k+1))))).2.2.2.2.2.1
  change 512+68*bigL σ m+1<2^u at first
  refine ⟨by omega,?_⟩
  intro g
  have a:=Nat.div_le_self (68*bigL σ m) g
  have b:=Nat.div_le_self (off+2*cap) w
  unfold recordsBaseAfterSeeds
  omega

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

/- Stage.PromotionScannerRegisters -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem capture_promotion {w σ m j count base off : ℕ} {Q : Program} (coins : ℕ→BitVec w) (c : Config w)
    (head u v : Label) (site : ∀ a<10,Q[c.pc+a]?=capturePromotionOps[a]?.map Assignment.instr)
    (probe : trainingProbeRep (packedLabelWord w σ m j) c (.fixed head u count v))
    (word : (c.mem 20).toNat=w) (heap : (c.mem 21).toNat=base) (offset : (c.mem 22).toNat=off)
    (width : (c.mem 23).toNat=levelBits σ m j) (depth : (c.mem 24).toNat=Nat.clog 2 (count+2))
    (prime : (c.mem 62).toNat=hashPrime (hashB σ m)) :
    let d:=run Q coins c 10
    d.pc=c.pc+10 ∧ PromotionScanSaved σ m j count base off head u v d ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written=c.written∪regCells capturePromotionOps ∧
    ∀ a,a<304 ∨ 314≤ a → d.mem a=c.mem a := by
  intro d
  obtain ⟨pc,mem,ins,outs,co,wr⟩:=reg_circuit Q coins capturePromotionOps c site
  have eq : d.mem=regEval capturePromotionOps c.mem:=mem
  obtain ⟨h,_,uword,n,vword⟩:=probe
  refine ⟨pc,?_,ins,outs,co,wr,?_⟩
  · constructor <;> rw [eq] <;> simpa [capturePromotionOps,regEval,Assignment.apply,RegOp.eval] using
      (by first | exact h | exact uword | exact vword | exact n | exact word | exact heap | exact offset |
                 exact width | exact depth | exact prime)
  · intro a bound
    rw [eq]
    apply regEval_preserves
    simp [regCells,capturePromotionOps]
    omega

theorem PromotionScanSaved.frame {w σ m j count base off : ℕ} {c d : Config w} {head u v : Label}
    (s : PromotionScanSaved σ m j count base off head u v c) (same : ∀ a,304≤ a → a≤313 → d.mem a=c.mem a) :
    PromotionScanSaved σ m j count base off head u v d := by
  obtain ⟨h,u,v,n,w,b,o,l,d,p⟩:=s
  constructor <;> rw [same _ (by decide) (by decide)] <;> assumption

theorem enter_promotion_scan {w σ m j count base off : ℕ} {Q : Program} (coins : ℕ→BitVec w) (c : Config w)
    {head u v : Label} (site : ∀ a<21,Q[c.pc+a]?=enterPromotionScanOps[a]?.map Assignment.instr)
    (s : PromotionScanSaved σ m j count base off head u v c) (width : (c.mem 141).toNat=hashB σ m)
    (fit : count<2^w) :
    let d:=run Q coins c 21
    d.pc=c.pc+21 ∧ PositiveHashScan σ m j count base off head u v d ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written=c.written∪regCells enterPromotionScanOps ∧
    ∀ a,60≤ a → d.mem a=c.mem a := by
  intro d
  obtain ⟨pc,mem,ins,outs,co,wr⟩:=reg_circuit Q coins enterPromotionScanOps c site
  have eq : d.mem=regEval enterPromotionScanOps c.mem:=mem
  have scale : d.mem 34=BitVec.ofNat w (340*hashB σ m):=by
    rw [eq]
    let four : BitVec w:=(1+1)*(1+1)
    change (((four*four+1)*(four+1))*four)*c.mem 141=_
    have b : c.mem 141=BitVec.ofNat w (hashB σ m):=by rw [←width,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [b]
    simp only [four,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have atWord (a val : ℕ) (h : (c.mem a).toNat=val) : c.mem a=BitVec.ofNat w val:=by
    rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have offW:=atWord 310 off s.offset
  have depW:=atWord 312 _ s.depth
  have countN : (c.mem 307).toNat=count:=by rw [s.lengthWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  refine ⟨pc,?_,ins,outs,co,wr,?_⟩
  · constructor
    all_goals first | exact scale | rw [eq]
    all_goals simp [enterPromotionScanOps,regEval,Assignment.apply,RegOp.eval,offW,depW,s.machineWidth,
      s.heap,s.lengthWord,s.labelWidth,s.prime,s.first,s.repeated,s.lastLabel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro a high
    rw [eq]
    apply regEval_preserves
    have h : regCells enterPromotionScanOps⊆Finset.range 60:=by decide
    exact fun hit=> Nat.not_lt_of_ge high (Finset.mem_range.mp (h hit))

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeaderFromCountRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

theorem inline_count_width {Q : Program} {entry w count : ℕ}
    (save : ∀ i< saveHeaderArgs.length,Q[entry+i]?=saveHeaderArgs[i]?.map Assignment.instr)
    (logCode : AtBoundary Q clogCode (entry+6) 9)
    (restore : ∀ i< restoreHeaderArgs.length,Q[entry+15+i]?=restoreHeaderArgs[i]?.map Assignment.instr)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (input : (c.mem 12).toNat=count) (room : 4*(count+2)<2^w) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+19 ∧ (d.mem 10).toNat=Nat.clog 2 (count+2) ∧
      d.mem 1=c.mem 1 ∧ d.mem 2=c.mem 2 ∧ d.mem 3=c.mem 3 ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i∉widthPrepCells,d.mem i=c.mem i) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪widthPrepCells := by
  have hw : 0< w := by by_contra! h; simp [show w=0 by omega] at room
  let a := run Q ω c 6
  obtain ⟨pa,ma,ia,oa,ca,wa⟩ := reg_circuit Q ω saveHeaderArgs c (by simpa [loc] using save)
  change a.pc=c.pc+6 at pa
  change a.mem=regEval saveHeaderArgs c.mem at ma
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
  have sum : (c.mem 12+1+1).toNat=count+2 := by
    rw [BitVec.toNat_add,BitVec.toNat_add,input,one,
      Nat.mod_eq_of_lt (by omega : count+1<2^w),Nat.mod_eq_of_lt (by omega : count+1+1<2^w)]
  have nAt : (a.mem 0).toNat=count+2 := by
    rw [ma]
    simpa [regEval,saveHeaderArgs,Assignment.apply,RegOp.eval] using sum
  obtain ⟨b,⟨u,reach⟩,pb,_,exp,ib,ob,cb,wb,keepb⟩ :=
    inline_clog logCode ω a (pa.trans (by rw [loc])) nAt (by omega) room
  let d := run Q ω b 4
  have pcB : b.pc=entry+15 := pb
  obtain ⟨pd,md,id,od,cd,wd⟩ := reg_circuit Q ω restoreHeaderArgs b (by simpa [pcB] using restore)
  change d.mem=regEval restoreHeaderArgs b.mem at md
  have exponent : Nat.clog 2 (count+2)<2^w :=
    ((Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.lt_two_pow_self (n:=count+2)).le).trans_lt (by omega)
  have restored : d.mem 1=c.mem 1 ∧ d.mem 2=c.mem 2 ∧ d.mem 3=c.mem 3 := by
    simp [md,regEval,restoreHeaderArgs,Assignment.apply,RegOp.eval,
      keepb 43 (by decide),keepb 44 (by decide),keepb 45 (by decide),ma,saveHeaderArgs]
  have full : run Q ω c (6+u+4)=d := by rw [run_add,run_add]; change run Q ω (run Q ω a u) 4=d; rw [reach]
  have frame {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w) (i : ℕ) (hi : i∉regCells ops) :
      regEval ops mem i=mem i := by
    induction ops generalizing mem with
    | nil => rfl
    | cons op ops ih =>
      have apart : i≠op.dst ∧ i∉regCells ops := by simpa [regCells] using hi
      change regEval ops (op.apply mem) i=mem i
      rw [ih _ apart.2]
      exact Function.update_of_ne apart.1 _ _
  have footprint : d.written⊆c.written∪widthPrepCells := by
    change d.written=b.written∪regCells restoreHeaderArgs at wd
    change a.written=c.written∪regCells saveHeaderArgs at wa
    rw [wd]
    rw [wa] at wb
    simpa only [widthPrepCells,←Finset.union_assoc] using Finset.union_subset_union wb (Finset.Subset.refl (regCells restoreHeaderArgs))
  refine ⟨6+u+4,?_⟩
  dsimp only
  rw [full]
  refine ⟨pd.trans (by rw [pcB]; rfl),?_,restored.1,restored.2.1,restored.2.2,
    id.trans (ib.trans ia),od.trans (ob.trans oa),cd.trans (cb.trans ca),?_,?_⟩
  · simp [md,regEval,restoreHeaderArgs,Assignment.apply,RegOp.eval,exp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt exponent]
  · intro i away
    simp only [widthPrepCells,Finset.mem_union,not_or,Finset.mem_range] at away
    rw [md,frame _ _ _ away.2,keepb i (by omega),ma,frame _ _ _ away.1.1]
  · intro s hs
    exact (run_written_mono Q ω c hs).trans (by rw [full]; exact footprint)

theorem count_width_margin {count w : ℕ} (hw : 4≤ w)
    (fits : (countHeader count).length≤ w) : 4*(count+2)<2^w := by
  let d := Nat.clog 2 (count+2)
  have cover : count+2≤2^d := Nat.le_pow_clog (by decide) _
  have h : 2*d+1≤ w := by simpa only [d,countHeader_len] using fits
  have more : d+2< w := by omega
  calc 4*(count+2) ≤ 4*2^d := Nat.mul_le_mul_left _ cover
       _ = 2^(d+2) := by rw [Nat.pow_add,Nat.mul_comm]
       _ < 2^w := Nat.pow_lt_pow_right (by decide) more

theorem inline_store_header_from_count {Q : Program} {entry w count heap offset : ℕ}
    (save : ∀ i< saveHeaderArgs.length,Q[entry+i]?=saveHeaderArgs[i]?.map Assignment.instr)
    (logCode : AtBoundary Q clogCode (entry+6) 9)
    (restore : ∀ i< restoreHeaderArgs.length,Q[entry+15+i]?=restoreHeaderArgs[i]?.map Assignment.instr)
    (builder : AtBoundary Q buildCountHeaderCode (entry+19) 18)
    (store : ∀ j<26,Q[entry+37+j]?=HashProof.putFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (input : (c.mem 12).toNat=count) (hw : 4≤ w) (fits : (countHeader count).length≤ w)
    (index : (c.mem 1).toNat=offset) (width : (c.mem 2).toNat=w) (area : (c.mem 3).toNat=heap)
    (safe : 48≤ heap) (cap : heap+offset/w+1<2^w) :
    ∃ t,let d := run Q ω c t
      let scratch := widthPrepCells ∪ (buildCountHeaderCells∪HashProof.putFieldCells heap offset w)
      d.pc=entry+63 ∧ HeaderImage d heap offset (countHeader count) ∧
      (∀ j,j< offset ∨ offset+(countHeader count).length≤ j → readBit d.mem heap j=readBit c.mem heap j) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i∉scratch,d.mem i=c.mem i) ∧ ∀ s≤ t,(run Q ω c s).written⊆c.written∪scratch := by
  obtain ⟨t,pc,len,h1,h2,h3,inp,out,coin,keep,charge⟩ :=
    inline_count_width save logCode restore ω c loc input (count_width_margin hw fits)
  let a := run Q ω c t
  have countAt : (a.mem 12).toNat=count := (congrArg BitVec.toNat (keep 12 (by decide))).trans input
  obtain ⟨u,ret,image,unchanged,inp',out',coin',keep',charge'⟩ :=
    inline_store_count_header builder store ω a pc countAt len fits
      ((congrArg BitVec.toNat h1).trans index) ((congrArg BitVec.toNat h2).trans width)
      ((congrArg BitVec.toNat h3).trans area) safe cap
  have heapFrame (j : ℕ) : readBit a.mem heap j=readBit c.mem heap j := by
    unfold readBit
    rw [keep]
    have far : 48≤ heap+j/w := safe.trans (Nat.le_add_right _ _)
    simp [widthPrepCells,regCells,saveHeaderArgs,restoreHeaderArgs]
    omega
  refine ⟨t+u,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨ret,image,fun j h=>(unchanged j h).trans (heapFrame j),inp'.trans inp,out'.trans out,
    coin'.trans coin,?_,?_⟩
  · intro i hi
    simp only [Finset.mem_union,not_or] at hi
    exact (keep' i (by simpa only [Finset.mem_union,not_or] using hi.2)).trans (keep i hi.1)
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [run_add,←Finset.union_assoc]
    exact (charge' u le_rfl).trans (Finset.union_subset_union (charge t le_rfl) Finset.Subset.rfl)

theorem header_from_count_layout (pre post : Program) :
    let Q := appendHeaderFromCount pre post
    let entry := pre.length
    (∀ i< saveHeaderArgs.length,Q[entry+i]?=saveHeaderArgs[i]?.map Assignment.instr) ∧
    AtBoundary Q clogCode (entry+6) 9 ∧
    (∀ i< restoreHeaderArgs.length,Q[entry+15+i]?=restoreHeaderArgs[i]?.map Assignment.instr) ∧
    AtBoundary Q buildCountHeaderCode (entry+19) 18 ∧
    ∀ j<26,Q[entry+37+j]?=HashProof.putFieldCode[j]? := by
  let saves := saveHeaderArgs.map Assignment.instr
  let a := pre++saves
  let logs := (clogCode.take 9).map (offsetInstr a.length)
  let b := a++logs
  let restores := restoreHeaderArgs.map Assignment.instr
  let c := b++restores
  let body := storeCountHeaderCode c.length
  have al : a.length=pre.length+6 := by rw [List.length_append]; rfl
  have bl : b.length=pre.length+15 := by rw [List.length_append,al]; rfl
  have cl : c.length=pre.length+19 := by rw [List.length_append,bl]; rfl
  have s := store_count_header_layout c post
  change AtBoundary (c++body++post) buildCountHeaderCode c.length 18 ∧ _ at s
  change (∀ i< saveHeaderArgs.length,(c++body++post)[pre.length+i]?=_) ∧
    AtBoundary (c++body++post) clogCode (pre.length+6) 9 ∧
    (∀ i< restoreHeaderArgs.length,(c++body++post)[pre.length+15+i]?=_) ∧
    AtBoundary (c++body++post) buildCountHeaderCode (pre.length+19) 18 ∧ _
  refine ⟨?_,?_,?_,cl ▸ s.1,?_⟩
  · intro i hi
    have eq := inline_append pre saves (logs++restores++body++post) i (by simpa [saves] using hi)
    simpa only [c,b,a,List.append_assoc,saves,List.getElem?_map] using eq
  · have eq := atBoundary_append a clogCode (restores++body++post) 9 (by decide)
    simpa only [c,b,logs,List.append_assoc,al] using eq
  · intro i hi
    have eq := inline_append b restores (body++post) i (by simpa [restores] using hi)
    simpa only [c,bl,List.append_assoc,restores,List.getElem?_map] using eq
  · intro j hj
    change (c++body++post)[pre.length+37+j]?=HashProof.putFieldCode[j]?
    have last : c.length+18+j=pre.length+37+j := by omega
    exact last ▸ s.2 j hj

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordZeroAppend -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem zero_payload_promotion {w : ℕ} (c d : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i))
    (old : HeaderImage c base 0 (countRecordHeap height counts payload))
    (untouched : ∀ j, startBit (countRecordBits σ m n counts) height≤ j →
      readBit c.mem base j=false)
    (header : HeaderImage d base (startBit (countRecordBits σ m n counts) height)
      (countHeader (counts height)))
    (frame : ∀ j, j< startBit (countRecordBits σ m n counts) height ∨
      startBit (countRecordBits σ m n counts) height+(countHeader (counts height)).length≤ j →
        readBit d.mem base j=readBit c.mem base j) :
    let length := countPayloadBits σ m n height (counts height)
    let newPayload := Function.update payload height (List.replicate length false)
    HeaderImage d base 0 (countRecordHeap (height+1) counts newPayload) ∧
    (∀ j, startBit (countRecordBits σ m n counts) (height+1)≤ j → readBit d.mem base j=false) := by
  let length := countPayloadBits σ m n height (counts height)
  let newPayload := Function.update payload height (List.replicate length false)
  let start := startBit (countRecordBits σ m n counts) height
  let code := countHeader (counts height)
  have same (i : ℕ) (hi : i< height) : newPayload i=payload i :=
    Function.update_of_ne hi.ne _ _
  have widths (i : ℕ) (hi : i< height) :
      (newPayload i).length=countPayloadBits σ m n i (counts i) := by rw [same i hi,sizes i hi]
  have oldShape : countRecordHeap height counts newPayload=countRecordHeap height counts payload := by
    unfold countRecordHeap
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [same i (List.mem_range.mp hi)]
  have current : HeaderImage c base 0 (countRecordHeap height counts newPayload) := by
    rw [oldShape]
    exact old
  have zero : newPayload height=List.replicate length false := Function.update_self _ _ _
  have newBlock : HeaderImage d base start (code++newPayload height) := by
    rw [zero]
    intro j hj
    by_cases early : j< code.length
    · rw [List.getElem?_append_left early]
      exact header j early
    · have after : code.length≤ j := Nat.le_of_not_gt early
      have clean : readBit d.mem base (start+j)=false :=
        (frame _ (.inr (Nat.add_le_add_left after _))).trans (untouched _ (Nat.le_add_right _ _))
      rw [clean,List.getElem?_append_right after]
      have valid : j-code.length< length := by
        simp only [List.length_append,List.length_replicate] at hj
        omega
      simp [valid]
  refine ⟨count_record_heap_promote c d base σ m n height counts newPayload widths current newBlock
    (fun j hj=> frame j (.inl hj)),?_⟩
  intro j hj
  have after : start+code.length≤ j := by
    rw [startBit_succ] at hj
    change start+(code.length+length)≤ j at hj
    omega
  exact (frame j (.inr after)).trans (untouched j ((Nat.le_add_right _ _).trans after))

end ExactPatternStream.PackedRAM
end

/- Stage.PromoteRecordFromCount -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

theorem promote_record_from_count {w : ℕ} (pre post : Program) (ω : ℕ→BitVec w)
    (c : Config w) (pc : c.pc=pre.length) (σ m n heap height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (old : HeaderImage c heap 0 (countRecordHeap height counts payload))
    (empty : ∀ j,startBit (countRecordBits σ m n counts) height≤ j → readBit c.mem heap j=false)
    (input : (c.mem 12).toNat=counts height) (hw : 4≤ w)
    (fits : (countHeader (counts height)).length≤ w)
    (index : (c.mem 1).toNat=startBit (countRecordBits σ m n counts) height)
    (word : (c.mem 2).toNat=w) (area : (c.mem 3).toNat=heap)
    (safe : 48≤ heap) (cap : heap+(c.mem 1).toNat/w+1<2^w) :
    let Q := appendHeaderFromCount pre post
    let zeroRow := List.replicate (countPayloadBits σ m n height (counts height)) false
    let next := Function.update payload height zeroRow
    let cells := widthPrepCells ∪ (buildCountHeaderCells∪HashProof.putFieldCells heap (c.mem 1).toNat w)
    ∃ t,let d := run Q ω c t
      d.pc=pre.length+63 ∧ HeaderImage d heap 0 (countRecordHeap (height+1) counts next) ∧
      (∀ j,startBit (countRecordBits σ m n counts) height+(countHeader (counts height)).length≤ j →
        readBit d.mem heap j=false) ∧
      (∀ j,startBit (countRecordBits σ m n counts) (height+1)≤ j → readBit d.mem heap j=false) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉cells,d.mem a=c.mem a) ∧ ∀ s≤ t,(run Q ω c s).written⊆c.written∪cells := by
  let Q := appendHeaderFromCount pre post
  have ⟨save,logCode,restore,builder,store⟩ := header_from_count_layout pre post
  obtain ⟨t,ret,header,frame,inp,out,coin,keep,charged⟩ :=
    inline_store_header_from_count save logCode restore builder store ω c pc input hw fits
      index word area safe (by simpa only [←index] using cap)
  obtain ⟨new,tail⟩ :=
    zero_payload_promotion c (run Q ω c t) heap σ m n height counts payload sizes old empty header frame
  refine ⟨t,ret,new,?_,tail,inp,out,coin,by simpa only [index] using keep,
    by simpa only [index] using charged⟩
  intro j hj
  exact (frame j (.inr hj)).trans (empty j ((Nat.le_add_right _ _).trans hj))

end ExactPatternStream.PackedRAM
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

private theorem lemma92TrainRecordAllocation_alloc_save_site (pre post : Program) (j : ℕ) (hj : j<48) :
    (allocateTrainedProgram pre post)[pre.length+j]?=(copyBank 0 80 48)[j]?.map Assignment.instr := by
  let b:=lemma92TrainRecordAllocation_allocPrefix pre
  let u := saveHeaderArgs.map Assignment.instr
  let l := (clogCode.take 9).map (offsetInstr (b++u).length)
  let v := restoreHeaderArgs.map Assignment.instr
  let tail := storeCountHeaderCode (b++u++l++v).length ++ (lemma92TrainRecordAllocation_allocRestore++post)
  have atPos:=inline_append pre lemma92TrainRecordAllocation_allocSave (lemma92TrainRecordAllocation_allocArgs++u++l++v++tail) j (by simpa [lemma92TrainRecordAllocation_allocSave] using hj)
  simpa only [allocateTrainedProgram,appendHeaderFromCount,b,u,l,v,tail,lemma92TrainRecordAllocation_allocPrefix,lemma92TrainRecordAllocation_allocSave,
    List.getElem?_map,List.append_assoc] using atPos

private theorem lemma92TrainRecordAllocation_alloc_args_site (pre post : Program) (j : ℕ) (hj : j<7) :
    (allocateTrainedProgram pre post)[pre.length+48+j]?=allocateHeaderArgs[j]?.map Assignment.instr := by
  let b:=lemma92TrainRecordAllocation_allocPrefix pre
  let u := saveHeaderArgs.map Assignment.instr
  let l := (clogCode.take 9).map (offsetInstr (b++u).length)
  let v := restoreHeaderArgs.map Assignment.instr
  let tail := storeCountHeaderCode (b++u++l++v).length ++ (lemma92TrainRecordAllocation_allocRestore++post)
  have atPos:=inline_append (pre++lemma92TrainRecordAllocation_allocSave) lemma92TrainRecordAllocation_allocArgs (u++l++v++tail) j (by change j<7;exact hj)
  rw [List.length_append, show lemma92TrainRecordAllocation_allocSave.length=48 by simp [lemma92TrainRecordAllocation_allocSave]] at atPos
  simpa only [allocateTrainedProgram,appendHeaderFromCount,b,u,l,v,tail,lemma92TrainRecordAllocation_allocPrefix,lemma92TrainRecordAllocation_allocArgs,
    List.getElem?_map,List.append_assoc] using atPos

private theorem lemma92TrainRecordAllocation_alloc_restore_site (pre post : Program) (j : ℕ) (hj : j<48) :
    (allocateTrainedProgram pre post)[pre.length+118+j]?=(copyBank 80 0 48)[j]?.map Assignment.instr := by
  have atPos:=inline_append (appendHeaderFromCount (lemma92TrainRecordAllocation_allocPrefix pre) []) lemma92TrainRecordAllocation_allocRestore post j (by simpa [lemma92TrainRecordAllocation_allocRestore] using hj)
  rw [lemma92TrainRecordAllocation_header_end_len,lemma92TrainRecordAllocation_alloc_prefix_length] at atPos
  rw [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post)]
  rw [show pre.length+55+63=pre.length+118 by omega] at atPos
  simpa only [lemma92TrainRecordAllocation_allocRestore,List.getElem?_map,List.append_assoc] using atPos

theorem allocate_trained_header {w σ m n i base : ℕ} (pre post : Program) (ω : ℕ→BitVec w)
    (c : Config w) (pc : c.pc=pre.length) (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j < i,(payload j).length=countPayloadBits σ m n j (counts j))
    (old : HeaderImage c base 0 (countRecordHeap i counts payload))
    (blank : ∀ j,startBit (countRecordBits σ m n counts) i≤ j → readBit c.mem base j=false)
    (count : (c.mem 2).toNat=counts i) (hw : 4≤ w)
    (word : (c.mem 20).toNat=w) (arena : (c.mem 21).toNat=base)
    (index : (c.mem 22).toNat=startBit (countRecordBits σ m n counts) i+(countHeader (counts i)).length)
    (depth : (c.mem 24).toNat=Nat.clog 2 (counts i+2))
    (fits : (countHeader (counts i)).length≤ w) (safe : 128≤ base)
    (cap : base+startBit (countRecordBits σ m n counts) i/w+1<2^w) :
    let start:=startBit (countRecordBits σ m n counts) i
    let R:=Finset.range 48∪Finset.Ico 80 128∪putFieldCells base start w
    let Q:=allocateTrainedProgram pre post
    ∃ t,let d:=run Q ω c t
      d.pc=pre.length+166 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      HeaderImage d base 0 (countRecordHeap (i+1) counts
        (Function.update payload i (List.replicate (countPayloadBits σ m n i (counts i)) false))) ∧
      (∀ j,startBit (countRecordBits σ m n counts) (i+1)≤ j → readBit d.mem base j=false) ∧
      (∀ a,a< base → (a<80 ∨ 128≤ a) → d.mem a=c.mem a) ∧
      (∀ a∉R,d.mem a=c.mem a) ∧ ∀ j≤ t,(run Q ω c j).written⊆c.written∪R := by
  intro start R Q
  let a:=run Q ω c 48
  obtain ⟨atA,save,keepA,iA,oA,kA,footA⟩:=copy_register_bank (src:=0) (dst:=80) (n:=48) ω c
    (Or.inl (by decide)) (by rw [pc];exact lemma92TrainRecordAllocation_alloc_save_site pre post)
  have locA : a.pc=pre.length+48 := atA.trans (congrArg (·+48) pc)
  let e:=run Q ω a 7
  obtain ⟨atE,mem,iE,oE,kE,footE⟩:=reg_circuit Q ω allocateHeaderArgs a
    (by rw [locA];exact lemma92TrainRecordAllocation_alloc_args_site pre post)
  change e.mem=regEval allocateHeaderArgs a.mem at mem
  have argsCells : regCells allocateHeaderArgs⊆Finset.range 48 := by decide
  have eAt : e.pc=(lemma92TrainRecordAllocation_allocPrefix pre).length := atE.trans (by rw [locA,lemma92TrainRecordAllocation_alloc_prefix_length];rfl)
  have keepE (j : ℕ) (hj : 48≤ j) : e.mem j=a.mem j := by
    rw [mem];exact regEval_preserves _ _ _ (fun h=> Nat.not_lt_of_ge hj (Finset.mem_range.mp (argsCells h)))
  have saved (j : ℕ) (hj : j<48) : e.mem (80+j)=c.mem j :=
    (keepE _ (by omega)).trans (by simpa only [Nat.zero_add] using save j hj)
  have original (j : ℕ) (hj : 128≤ j) : e.mem j=c.mem j :=
    (keepE _ (by omega)).trans (keepA _ (Or.inr hj))
  have eBit (j : ℕ) : readBit e.mem base j=readBit c.mem base j :=
    congrArg (fun z : BitVec w=> z.getLsbD (j%w)) (original _ (safe.trans (Nat.le_add_right ..)))
  have readA (j : ℕ) (hj : j<80) : (a.mem j).toNat=(c.mem j).toNat := congrArg BitVec.toNat (keepA _ (Or.inl hj))
  have two : (a.mem 24+a.mem 24).toNat=2*Nat.clog 2 (counts i+2) := by
    rw [BitVec.toNat_add,readA _ (by decide),depth,←Nat.two_mul]
    exact Nat.mod_eq_of_lt (by have ll:=countHeader_len (counts i);have p:=Nat.lt_two_pow_self (n:=w);omega)
  have span : (a.mem 24+a.mem 24+1).toNat=(countHeader (counts i)).length := by
    rw [BitVec.toNat_add,two,show (1:BitVec w).toNat=1 from BitVec.toNat_one (by omega)]
    rw [countHeader_len]
    exact Nat.mod_eq_of_lt (by have l:=countHeader_len (counts i);have h:=Nat.lt_two_pow_self (n:=w);omega)
  have idx : (e.mem 1).toNat=start := by
    rw [mem];change (a.mem 22-(a.mem 24+a.mem 24+1)).toNat=_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,span,readA _ (by decide),index];omega),
      span,readA _ (by decide),index,Nat.add_sub_cancel]
  have argK : (e.mem 12).toNat=counts i := by
    rw [mem];change (a.mem 2 ||| a.mem 2).toNat=_
    rw [BitVec.or_self,readA _ (by decide),count]
  have argW : (e.mem 2).toNat=w := by
    rw [mem];change (a.mem 20 ||| a.mem 20).toNat=_
    rw [BitVec.or_self,readA _ (by decide),word]
  have argB : (e.mem 3).toNat=base := by
    rw [mem];change (a.mem 21 ||| a.mem 21).toNat=_
    rw [BitVec.or_self,readA _ (by decide),arena]
  obtain ⟨t,loc,im,_,clean,ih,oh,kh,frame,spent⟩:=promote_record_from_count
    (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post) ω e eAt σ m n base i counts payload sizes
    (fun j hj=>(eBit _).trans (old j hj)) (fun j hj=>(eBit j).trans (blank j hj))
    argK hw fits idx argW argB (by omega) (by rw [idx];exact cap)
  let f:=run Q ω e t
  have atF : f.pc=pre.length+118 := loc.trans (by rw [lemma92TrainRecordAllocation_alloc_prefix_length])
  let d:=run Q ω f 48
  obtain ⟨atD,rest,keepD,iD,oD,kD,footD⟩:=copy_register_bank (src:=80) (dst:=0) (n:=48) ω f
    (Or.inr (by decide)) (by rw [atF];exact lemma92TrainRecordAllocation_alloc_restore_site pre post)
  have lowH : widthPrepCells∪buildCountHeaderCells⊆Finset.range 48 := by decide
  have hdrOut (v : ℕ) (low : 48≤ v) (hb : v< base) : f.mem v=e.mem v := by
    apply frame
    intro memv
    change v∈widthPrepCells∪(buildCountHeaderCells∪putFieldCells base (e.mem 1).toNat w) at memv
    have ge:=Nat.le_add_right base ((e.mem 1).toNat/w)
    simp only [Finset.mem_union,putFieldCells,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at memv
    rcases memv with a|a|a|a|a
    · exact (Nat.not_lt_of_ge low) (Finset.mem_range.mp (lowH (Finset.mem_union_left _ a)))
    · exact (Nat.not_lt_of_ge low) (Finset.mem_range.mp (lowH (Finset.mem_union_right _ a)))
    all_goals omega
  have same (v : ℕ) (hb : v< base) (un : v<80 ∨ 128≤ v) : d.mem v=c.mem v := by
    by_cases lo : v<48
    · have rst : d.mem v=f.mem (80+v) := by simpa only [Nat.zero_add] using rest v lo
      exact rst.trans ((hdrOut (80+v) (by omega) (by omega)).trans (saved v lo))
    · exact (keepD _ (Or.inr (by omega))).trans ((hdrOut _ (by omega) hb).trans ((keepE _ (by omega)).trans (keepA _ un)))
  have finalBit (j : ℕ) : readBit d.mem base j=readBit f.mem base j :=
    congrArg (fun z : BitVec w=> z.getLsbD (j%w)) (keepD _ (Or.inr ((show 48≤ base by omega).trans (Nat.le_add_right ..))))
  have T : Finset.range 48⊆R := Finset.subset_union_left.trans Finset.subset_union_left
  have S : Finset.Ico 80 128 ⊆R := Finset.subset_union_right.trans Finset.subset_union_left
  have H : widthPrepCells∪(buildCountHeaderCells∪putFieldCells base (e.mem 1).toNat w) ⊆ R := by
    rw [idx]
    exact Finset.union_subset ((Finset.subset_union_left.trans lowH).trans T)
      (Finset.union_subset ((Finset.subset_union_right.trans lowH).trans T) Finset.subset_union_right)
  have fA:a.written⊆c.written∪R := by
    intro j hj
    rcases (footA j).mp hj with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (S (Finset.mem_Ico.mpr h))
  have fE:e.written⊆c.written∪R := by
    change (run Q ω a allocateHeaderArgs.length).written⊆_
    rw [footE];exact Finset.union_subset fA ((argsCells.trans T).trans Finset.subset_union_right)
  have ff:f.written⊆c.written∪R := (spent t le_rfl).trans (Finset.union_subset fE (H.trans Finset.subset_union_right))
  have fd:d.written⊆c.written∪R := by
    intro j hj
    rcases (footD j).mp hj with h|h
    · exact ff h
    · exact Finset.mem_union_right _ (T (Finset.mem_range.mpr h.2))
  have jump:run Q ω c (48+7+t+48)=d := by rw [run_add,run_add,run_add]
  refine ⟨48+7+t+48,?_⟩
  dsimp only;rw [jump]
  refine ⟨atD.trans (by rw [atF]),iD.trans (ih.trans (iE.trans iA)),
    oD.trans (oh.trans (oE.trans oA)),kD.trans (kh.trans (kE.trans kA)),
    fun j hj=>(finalBit _).trans (im j hj),fun j hj=>(finalBit j).trans (clean j hj),same,?_,?_⟩
  · intro v hv
    have wl : 48≤ v := by by_contra! small;exact hv (T (Finset.mem_range.mpr small))
    have ss : v<80 ∨ 128≤ v := by
      by_contra! inside;exact hv (S (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
    exact (keepD v (Or.inr wl)).trans ((frame v (fun x=> hv (H x))).trans ((keepE v wl).trans (keepA v ss)))
  · intro j hj
    apply (run_written_mono Q ω c hj).trans
    rw [jump];exact fd

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainRecordHierarchy -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof OnlineReport

private theorem lemma92TrainRecordHierarchy_appended_payload {height : ℕ} (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (bits : List Bool) :
    countRecordHeap (height+1) counts (Function.update payload height bits) =
      (countRecordHeap height counts payload++countHeader (counts height))++bits := by
  rw [count_record_heap_snoc,Function.update_self]
  have earlier : countRecordHeap height counts (Function.update payload height bits) =
      countRecordHeap height counts payload := by
    unfold countRecordHeap
    apply congrArg recordHeap
    apply List.map_congr_left
    intro j hj
    rw [Function.update_of_ne (List.mem_range.mp hj).ne bits payload]
  rw [earlier,List.append_assoc]

theorem initialize_counted_hierarchy {w σ m n i base g : ℕ}
    [NeZero (hashPrime (hashB σ m))] (pre post : Program) (ω : Tape w) (c : Config w)
    (pc : c.pc=pre.length) (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j < i,(payload j).length=countPayloadBits σ m n j (counts j))
    (head u v : Label) (s : Packed) :
    let k:=counts i
    let width:=levelBits σ m i
    let depth:=Nat.clog 2 (k+2)
    let h:=countHashBits σ m i k
    let b:=hashB σ m
    let p:=hashPrime b
    let L:=(k+2)*width
    let D:=hashRounds L b
    let q:=hashQ b
    let tailWidth:=(depth+1)*slotBits (kCnt σ m) n+5
    let F:=2*width+3*depth+1
    let off:=startBit (countRecordBits σ m n counts) i+(countHeader k).length
    let pos:=off+2*h
    let limit:=startBit (countRecordBits σ m n counts) (i+1)
    let Q:=pre++initializeTrainedCode pre.length++post
    let R:=insert 25 (putFieldCells base pos w)∪copyCells base off q D w
    ∀ (seed : HSeed L b) (xs ys : List (ZMod p×ZMod p)),
    let row := counterRecordPrefix h width k (counterRecordSeed (cap:=h) seed) (fun _=> false)
      (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val)
      (0,alphaOf v) 0 ⟨k+1,by omega⟩ ++ List.replicate tailWidth false
    trainingProbeRep (packedLabelWord w σ m i) c (.fixed head u k v) →
    Coded σ m i u → Coded σ m i v →
    HeaderImage c base 0 (countRecordHeap (i+1) counts
      (Function.update payload i (List.replicate (countPayloadBits σ m n i k) false))) →
    (∀ j,limit≤ j → readBit c.mem base j=false) →
    (c.mem 20).toNat=w → (c.mem 21).toNat=base → (c.mem 22).toNat=off →
    (c.mem 23).toNat=width → (c.mem 24).toNat=depth → (c.mem 26).toNat=h →
    (c.mem 14).toNat=i → (c.mem 171).toNat=σ → F≤ w → pos<2^w → base+pos/w+1<2^w →
    CopyRegs c.mem 0 D p (xs.length+D+ys.length) s.addr g base off q xs.length →
    s.used=0 → s.value=0 → 71≤ s.addr → (∀ r : Fin D,s.addr+(xs.length+r.val)/g< base) →
    0< g → 2*g<2^w → p*p<2^w → 2*D<2^w → off+q*(2*D)<2^w →
    2*q≤ w → p≤2^q → q*(2*D)≤ h → 71≤ base → base+(off+q*(2*D))/w+1<2^w →
    (let all := (xs++List.ofFn seed++ys).foldl (fun st z=> st.push g (p*p) (digit z)) s
     ∀ x,s.addr≤ x → x< base → (c.mem x).toNat=all.mem x) →
    ∃ t,let d:=run Q ω c t
      d.pc=pre.length+133 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      HeaderImage d base 0 (countRecordHeap (i+1) counts (Function.update payload i row)) ∧
      (∀ j < i+1,((Function.update payload i row) j).length=countPayloadBits σ m n j (counts j)) ∧
      (∀ j,limit≤ j → readBit d.mem base j=false) ∧
      (∀ x,s.addr≤ x → x< base → d.mem x=c.mem x) ∧
      (∀ x∉R,d.mem x=c.mem x) ∧ ∀ j≤ t,(run Q ω c j).written⊆c.written∪R := by
  intro k width depth h b p L D q tailWidth F off pos limit Q R seed xs ys row probe goodU goodV
    blank unused word heap origin label logword hashReg idx sigma fits ptr cap regs start empty high apart
    gp room radix twice positions pairFit pWidth used safe endFit source
  let prev:=countRecordHeap i counts payload++countHeader k
  have offEq : prev.length=off := by
    simp only [prev,off,List.length_append,count_record_heap_length σ m n i counts payload sizes]
  have logTwice : Nat.clog 2 (2*(k+2))=depth+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(k+2))]
    rw [show (2*(k+2)+2-1)/2=k+2 by omega]
  have amount : countPayloadBits σ m n i k=h+h+F+tailWidth := by
    change 2*h+2*width+Nat.clog 2 (2*(k+2))+2*depth+
      (depth+1)*slotBits (kCnt σ m) n+5=_
    rw [logTwice]
    dsimp only [F,tailWidth]
    omega
  have old : HeaderImage c base 0 (prev++List.replicate (h+h+F+tailWidth) false) := by
    simpa only [lemma92TrainRecordHierarchy_appended_payload,prev,k,amount] using blank
  obtain ⟨metaAt,copyAt⟩:=initialize_trained_layout pre post
  have metaSite : ∀ j<58,Q[c.pc+j]?=trainLockedCode[j]? := by rw [pc];exact metaAt
  have copySite : AtBoundary Q localCopyCode (c.pc+58) 75 := by rw [pc];exact copyAt
  have init:=initialize_trained_record (h:=h) (tailWidth:=tailWidth) ω c head u v prev s seed xs ys
    probe goodU goodV metaSite copySite old word heap (origin.trans offEq.symm) label logword hashReg idx
    sigma fits (by rw [offEq];exact ptr) (by rw [offEq];exact cap)
    (by rw [offEq];exact regs) start empty high apart gp room radix twice
    (by rw [offEq];exact positions) pairFit pWidth used safe (by rw [offEq];exact endFit) source
  obtain ⟨t,atD,inD,outD,curD,img,ext,sourceKept,frame,charge⟩:=init
  have rowSize : row.length=countPayloadBits σ m n i k := by
    rw [amount]
    simp only [row,counterRecordPrefix,counterField,List.length_append,List.length_ofFn,
      List.length_replicate,logTwice,F]
    dsimp only [depth]
    omega
  have endEq : limit=off+countPayloadBits σ m n i k := by
    dsimp only [limit,off]
    rw [startBit_succ]
    simp only [countRecordBits,k,Nat.add_assoc]
  refine ⟨t,atD.trans (by rw [pc]),inD,outD,curD,?_,?_,?_,sourceKept,?_,?_⟩
  · rw [lemma92TrainRecordHierarchy_appended_payload]
    exact img
  · intro j hj
    by_cases last : j=i
    · subst j
      simpa only [Function.update_self] using rowSize
    · rw [Function.update_of_ne last]
      exact sizes j (by omega)
  · intro j hj
    apply (ext j (Or.inr ?_)).trans (unused j hj)
    rw [offEq]
    rw [endEq,amount] at hj
    omega
  · simpa only [offEq] using frame
  · simpa only [offEq] using charge

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainRecordPromotion -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof OnlineReport

theorem promote_trained_hierarchy {w σ m n i base g : ℕ}
    [NeZero (hashPrime (hashB σ m))] (pre post : Program) (ω : Tape w) (c : Config w)
    (pc : c.pc=pre.length) (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j < i,(payload j).length=countPayloadBits σ m n j (counts j))
    (head u v : Label) (s : Packed) :
    let k:=counts i
    let width:=levelBits σ m i
    let depth:=Nat.clog 2 (k+2)
    let h:=countHashBits σ m i k
    let b:=hashB σ m
    let p:=hashPrime b
    let L:=(k+2)*width
    let D:=hashRounds L b
    let q:=hashQ b
    let tailWidth:=(depth+1)*slotBits (kCnt σ m) n+5
    let F:=2*width+3*depth+1
    let off:=startBit (countRecordBits σ m n counts) i+(countHeader k).length
    let pos:=off+2*h
    let limit:=startBit (countRecordBits σ m n counts) (i+1)
    let first:=allocateTrainedProgram pre []
    let Q:=allocateTrainedProgram pre (initializeTrainedCode first.length++post)
    let RH:=Finset.range 48∪Finset.Ico 80 128∪putFieldCells base (startBit (countRecordBits σ m n counts) i) w
    let RI:=insert 25 (putFieldCells base pos w)∪copyCells base off q D w
    let R:=RH∪RI
    ∀ (seed : HSeed L b) (xs ys : List (ZMod p×ZMod p)),
    let row := counterRecordPrefix h width k (counterRecordSeed (cap:=h) seed) (fun _=> false)
      (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val)
      (0,alphaOf v) 0 ⟨k+1,by omega⟩ ++ List.replicate tailWidth false
    trainingProbeRep (packedLabelWord w σ m i) c (.fixed head u k v) →
    Coded σ m i u → Coded σ m i v →
    HeaderImage c base 0 (countRecordHeap i counts payload) →
    (∀ j,startBit (countRecordBits σ m n counts) i≤ j → readBit c.mem base j=false) →
    (c.mem 20).toNat=w → (c.mem 21).toNat=base → (c.mem 22).toNat=off →
    (c.mem 23).toNat=width → (c.mem 24).toNat=depth → (c.mem 26).toNat=h →
    (c.mem 14).toNat=i → (c.mem 171).toNat=σ → 4≤ w → F≤ w → pos<2^w → base+pos/w+1<2^w →
    CopyRegs c.mem 0 D p (xs.length+D+ys.length) s.addr g base off q xs.length →
    s.used=0 → s.value=0 → 128≤ s.addr → (∀ r : Fin D,s.addr+(xs.length+r.val)/g< base) →
    0< g → 2*g<2^w → p*p<2^w → 2*D<2^w → off+q*(2*D)<2^w →
    2*q≤ w → p≤2^q → q*(2*D)≤ h → 172≤ base → base+(off+q*(2*D))/w+1<2^w →
    (let all := (xs++List.ofFn seed++ys).foldl (fun st z=> st.push g (p*p) (digit z)) s
     ∀ x,s.addr≤ x → x< base → (c.mem x).toNat=all.mem x) →
    ∃ t,let d:=run Q ω c t
      d.pc=pre.length+299 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      HeaderImage d base 0 (countRecordHeap (i+1) counts (Function.update payload i row)) ∧
      (∀ j < i+1,((Function.update payload i row) j).length=countPayloadBits σ m n j (counts j)) ∧
      (∀ j,limit≤ j → readBit d.mem base j=false) ∧
      (∀ x,s.addr≤ x → x< base → d.mem x=c.mem x) ∧
      (∀ x∉R,d.mem x=c.mem x) ∧ ∀ j≤ t,(run Q ω c j).written⊆c.written∪R := by
  intro k width depth h b p L D q tailWidth F off pos limit first Q RH RI R seed xs ys row probe
    goodU goodV old unused word heap origin label logword hashReg idx sigma hw fits ptr cap regs
    start empty high apart gp room radix twice positions pairFit pWidth used safe endFit source
  have fitsH : (countHeader k).length≤ w := by
    rw [countHeader_len];change 2*depth+1≤ w
    dsimp only [F] at fits;omega
  have count : (c.mem 2).toNat=k := by
    have cover : k+2≤2^depth := Nat.le_pow_clog (by decide) _
    have dw : depth≤ w := by dsimp only [F] at fits;omega
    have powLe : 2^depth≤2^w := Nat.pow_le_pow_right (by decide) dw
    rw [probe.2.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^w)]
  have capH : base+startBit (countRecordBits σ m n counts) i/w+1<2^w := by
    have le : startBit (countRecordBits σ m n counts) i≤ pos := by dsimp only [pos,off];omega
    have le' := Nat.div_le_div_right (c:=w) le
    omega
  obtain ⟨t,atD,inD,outD,curD,blank,zeros,keep,frameD,spaceD⟩:=
    allocate_trained_header pre (initializeTrainedCode first.length++post) ω c pc counts payload
      sizes old unused count hw word heap origin logword fitsH (by omega) capH
  let d:=run Q ω c t
  have next : d.pc=first.length := atD.trans (alloc_end_pc pre).symm
  have low (j : ℕ) (hj : j<80) : d.mem j=c.mem j := keep _ (by omega) (Or.inl hj)
  have highEq (j : ℕ) (hj : 128≤ j) (hb : j< base) : d.mem j=c.mem j := keep _ hb (Or.inr hj)
  have probeD : trainingProbeRep (packedLabelWord w σ m i) d (.fixed head u k v) :=
    ⟨(low 6 (by decide)).trans probe.1,(low 3 (by decide)).trans probe.2.1,
      (low 1 (by decide)).trans probe.2.2.1,(low 2 (by decide)).trans probe.2.2.2.1,
      (low 0 (by decide)).trans probe.2.2.2.2⟩
  have regsD:=regs.frame (n:=d.mem) (fun j _ hj=> low j (by omega))
  have srcD : let all := (xs++List.ofFn seed++ys).foldl (fun st z=> st.push g (p*p) (digit z)) s
              ∀ x,s.addr≤ x → x< base → (d.mem x).toNat=all.mem x := by
    intro all j hj hb
    exact (congrArg BitVec.toNat (highEq _ (high.trans hj) hb)).trans (source j hj hb)
  have code : first++initializeTrainedCode first.length++post=Q := by
    change _=allocateTrainedProgram pre (initializeTrainedCode first.length++post)
    rw [alloc_append pre (initializeTrainedCode first.length++post)]
    exact List.append_assoc ..
  have init:=initialize_counted_hierarchy first post ω d next counts payload sizes head u v s seed xs ys
    probeD goodU goodV blank zeros
    ((congrArg BitVec.toNat (low _ (by decide))).trans word)
    ((congrArg BitVec.toNat (low _ (by decide))).trans heap)
    ((congrArg BitVec.toNat (low _ (by decide))).trans origin)
    ((congrArg BitVec.toNat (low _ (by decide))).trans label)
    ((congrArg BitVec.toNat (low _ (by decide))).trans logword)
    ((congrArg BitVec.toNat (low _ (by decide))).trans hashReg)
    ((congrArg BitVec.toNat (low _ (by decide))).trans idx)
    ((congrArg BitVec.toNat (highEq 171 (by decide) (by omega))).trans sigma)
    fits ptr cap regsD start empty (by omega) apart gp room radix twice positions pairFit pWidth used
    (by omega) endFit srcD
  dsimp only at init
  rw [code] at init
  obtain ⟨t',atE,inE,outE,curE,image,lens,clean,saveE,frameE,spaceE⟩:=init
  have nextPC : first.length+133=pre.length+299 := by rw [alloc_end_pc]
  have jump : run Q ω c (t+t')=run Q ω d t' := run_add ..
  refine ⟨t+t',?_⟩
  dsimp only;rw [jump]
  refine ⟨atE.trans nextPC,inE.trans inD,outE.trans outD,curE.trans curD,image,lens,clean,
    fun j hj hb=>(saveE j hj hb).trans (highEq _ (high.trans hj) hb),?_,?_⟩
  · intro a ha
    exact (frameE a (fun h=> ha (Finset.mem_union_right RH h))).trans
      (frameD a (fun h=> ha (Finset.mem_union_left RI h)))
  · have taken : d.written⊆c.written∪R := (spaceD t le_rfl).trans
      (Finset.union_subset_union_right (show RH⊆R from Finset.subset_union_left))
    have final : (run Q ω d t').written⊆c.written∪R := (spaceE t' le_rfl).trans
      (Finset.union_subset taken (show RI⊆c.written∪R from Finset.subset_union_right.trans Finset.subset_union_right))
    intro j hj
    apply (run_written_mono Q ω c hj).trans
    rw [jump];exact final

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionInstallFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_install_cell {w base header off cap q d bits a : ℕ}
    (headerEnd : header≤ bits) (fieldEnd : off+2*cap≤ bits) (seedFit : q*(2*d)≤ cap)
    (hit : a∈promotionInstallCells w base header off cap q d) :
    (a<71 ∨ 80≤ a ∧ a<128) ∨ base≤ a ∧ a≤ base+bits/w+1 := by
  have s : off+q*(2*d)≤ bits:=by omega
  have ub1:=Nat.div_le_div_right (c:=w) headerEnd
  have ub2:=Nat.div_le_div_right (c:=w) fieldEnd
  have ub3:=Nat.div_le_div_right (c:=w) s
  have h1:=Nat.le_add_right base (header/w)
  have h2:=Nat.le_add_right base ((off+2*cap)/w)
  have h3:=Nat.le_add_right base (off/w)
  simp only [promotionInstallCells,putFieldCells,copyCells,Finset.mem_union,Finset.mem_range,Finset.mem_Icc,
    Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at hit
  omega

theorem promotion_install_area {w base header off cap q d bits : ℕ} (hw : 0< w)
    (headerEnd : header≤ bits) (fieldEnd : off+2*cap≤ bits) (seedFit : q*(2*d)≤ cap) :
    promotionInstallCells w base header off cap q d⊆Finset.range 512∪guardedRecordArea base bits w := by
  intro a ha
  rcases promotion_install_cell headerEnd fieldEnd seedFit ha with low|⟨lo,hi⟩
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  · have en:=(record_guard_write (base:=base) hw (le_refl bits)).2
    exact Finset.mem_union_right _ (packed_area_interval.mpr ⟨lo,hi.trans_lt (packed_area_interval.mp en).2⟩)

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

/- Stage.PromotionSeedSource -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_seed_pairs_length {σ m : ℕ} (seed : Seeds σ m) (B : List Level) (j : ℕ) :
    (promotionSeedPairs seed B j).length=∑ i∈Finset.range j,hashRounds (hashInputWidth σ m B i) (hashB σ m) := by
  induction j with
  | zero => simp [promotionSeedPairs]
  | succ j ih => simp [promotionSeedPairs,Finset.sum_range_succ,ih]

theorem promotion_seed_before_heap {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (g : ℕ) :
    let m:=P.length
    let B:=seededBuild P T seed
    let D:=hashRounds (hashInputWidth σ m B j) (hashB σ m)
    ∀ r : Fin D,512+((promotionSeedPairs seed B j).length+r.val)/g<
      recordsBaseAfterSeeds 512 (68*bigL σ m) g := by
  intro m B D r
  have count:=retained_rounds_le P T seed hm (j:=j+1) live
  dsimp only at count
  rw [Finset.sum_range_succ] at count
  have sub : (promotionSeedPairs seed B j).length+r.val≤68*bigL σ m:=by
    rw [promotion_seed_pairs_length]
    change (∑ a∈Finset.range j,hashRounds (hashInputWidth σ m B a) (hashB σ m))+D≤ _ at count
    exact (Nat.add_le_add_left r.isLt.le _).trans count
  have fits:=Nat.div_le_div_right (c:=g) sub
  unfold recordsBaseAfterSeeds
  omega

theorem promotion_machine_width_at_least (k : ℕ) : ∃ cw : ℕ,2048*(k+1)≤ cw ∧ ∀ {σ w : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k → cw*ell T.length≤ w → ∀ j,j< topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let c:=(lvl B j).c
    let off:=trainedPayloadStart σ m n B j
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) (w/(2*hashQ (hashB σ m)))
    PromotionMachineLimits w σ m j c off base := by
  obtain ⟨cw,wide,addresses⟩:=trained_parent_address_bounds k
  refine ⟨cw,wide,?_⟩
  intro σ w P T seed hm mn hn alphabet enough j live m n B c off base
  let b:=hashB σ m
  let q:=hashQ b
  let cap:=countHashBits σ m j c
  let D:=hashRounds ((c+2)*levelBits σ m j) b
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have large : 2048*(k+1)*ell n≤ w:=(Nat.mul_le_mul_right _ wide).trans enough
  have aux : (8*(64*(k+2)+2))*ell n≤ w:=(Nat.mul_le_mul_right _ (by omega : 8*(64*(k+2)+2)≤2048*(k+1))).trans large
  have ep : 1≤ ell n:=MainProof.ell_pos _
  have word4 : 4≤ w:=by
    have a : 0<(k+1)*ell n:=Nat.mul_pos (by omega) ep
    rw [Nat.mul_assoc] at large;omega
  obtain ⟨nfit,_,_,_,_,_,_,_,qpos,qwidth,gpos,gfit,square,_⟩:=parameter_bounds hm mn hn σpos alphabet aux
  have span : c+2≤(lvl B j).P.length:=(adjacent (seededF seed) (rawStr P) (rawStr T) j live).span
  have dim : (lvl B j).P.length≤ m+1:=by
    simpa only [B,m,seededBuild,rawStr,List.length_map] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have cm : c≤ m+1:=by omega
  have cfit : c<2^w:=by change m≤ n at mn;change n<2^w at nfit;omega
  have metadata:=train_record_width (k:=k) (w:=w) j mn alphabet cm
    ((Nat.mul_le_mul_right _ (by omega : 1024*(k+1)≤2048*(k+1))).trans large)
  have hL:=Nat.clog_pos (by decide : 1<2) (show 1< m+σ by dsimp [m];omega)
  have ordinary : 4≤ b:=by have t:=Nat.clog_pos (by decide : 1<2) (show 1< bigL σ m by unfold bigL;omega);dsimp [b,hashB];omega
  have seedBound : q*(2*D)≤ cap:=counted_seed_bits_fit σpos hm B j
  have rd : 2*D≤ q*(2*D):=Nat.le_mul_of_pos_left _ qpos
  obtain ⟨endB,addrAll⟩:=addresses P T seed hm mn hn alphabet enough j live
  change off+2*cap<2^w at endB
  have endA : base+(off+2*cap)/w+1<2^w:=addrAll _
  have div := Nat.div_le_div_right (c:=w) (show off+q*(2*D)≤ off+2*cap by omega)
  refine ⟨word4,metadata,cfit,endB,endA,gpos,gfit,square,?_,?_,qwidth.le,(prime_interval b ordinary).2,seedBound,?_⟩
  · change 2*D<2^w;omega
  · change off+q*(2*D)<2^w;omega
  · change base+(off+q*(2*D))/w+1<2^w;omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionInstallFromLock -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem install_from_locked_probe_framed {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (active : j< topIndex (seededBuild P T seed))
    (pre post : Program) (coins : ℕ→BitVec w) (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ) :
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let L:=lvl B j
    let count:=L.c
    let counts:=trainedCounts B
    let width:=levelBits σ m j
    let b:=hashB σ m
    let p:=hashPrime b
    let q:=hashQ b
    let g:=w/(2*q)
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    let off:=trainedPayloadStart σ m n B j
    let headOff:=trainedHeapBits σ m n B j
    let bits:=trainedHeapBits σ m n B (j+1)
    let cap:=countHashBits σ m j count
    let rounds:=hashRounds (hashInputWidth σ m B j) b
    let startIndex:=(promotionSeedPairs seed B j).length
    let tail:=(Nat.clog 2 (count+2)+1)*slotBits (kCnt σ m) n+3
    let Q:=promotePackedProgram pre post
    c.pc=pre.length → PromotionRegisterInput σ m j count base off (patternHead L) L.u L.v c →
    CopyRegs c.mem 0 rounds p (startIndex+rounds) 512 g base off q startIndex →
    (∀ a< j,(payload a).length=countPayloadBits σ m n a (counts a)) →
    HeaderImage c base 0 (countRecordHeap j counts payload) →
    (∀ a,headOff≤ a → readBit c.mem base a=false) →
    (∀ a,512≤ a → a< base → (c.mem a).toNat=promotionSourceMemory seed B (j+1) g initial a) →
    PromotionMachineLimits w σ m j count off base →
    ∃ t,let z:=run Q coins c t
      z.pc=(promotionInstalledPrefix pre).length ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      PromotionScanSaved σ m j count base off (patternHead L) L.u L.v z ∧
      HeaderImage z base off (trainedScanPayload seed w j count tail L.u L.v) ∧
      (∀ a,bits≤ a → readBit z.mem base a=false) ∧
      (∀ a,512≤ a → a< base → z.mem a=c.mem a) ∧ z.mem 75=c.mem 75 ∧ z.mem 141=c.mem 141 ∧
      (∀ r,PromotionKeeps r base → z.mem r=c.mem r) ∧
      PromotionHeapImage P T seed j z payload ∧
      ∀ s≤ t,(run Q coins c s).written⊆c.written∪(Finset.range 512∪guardedRecordArea base bits w) := by
  intro m n B L count counts width b p q g base off headOff bits cap rounds startIndex tail Q pc regs copy sizes
    old blank source limits
  letI : NeZero p:=⟨(hashPrime_prime b).ne_zero⟩
  let xs:=promotionSeedPairs seed B j
  let row:=levelSeed seed j (hashInputWidth σ m B j)
  let origin : Packed:=⟨512,0,0,initial⟩
  let capPre:=promotionCapturePrefix pre
  let allocated:=allocateTrainedProgram capPre []
  let rest:=enterPromotionScanOps.map Assignment.instr++scannedParentCode (promotionScannerPrefix pre).length++post
  have layout:=promote_packed_layout pre post
  have code : Q=allocateTrainedProgram capPre (initializeTrainedCode allocated.length++rest):=layout.2.1
  let d:=run Q coins c 10
  obtain ⟨atD,ss,din,dout,dco,dwr,mem⟩:=capture_promotion coins c (patternHead L) L.u L.v (pc.symm ▸ layout.1)
    regs.probe regs.word regs.heap regs.offset regs.labelWidth regs.depth copy.prime
  have locD : d.pc=capPre.length:=atD.trans (by rw [pc,promotion_capture_length])
  have low (a : ℕ) (h : a<304) : d.mem a=c.mem a:=mem a (Or.inl h)
  have high (a : ℕ) (h : 512≤ a) : d.mem a=c.mem a:=mem a (Or.inr (by omega))
  have safe : 512≤ base:=(Nat.le_add_right 512 _).trans (Nat.le_succ _)
  have readSame (pos : ℕ) : readBit d.mem base pos=readBit c.mem base pos:=by
    rw [readBit,high _ (safe.trans (Nat.le_add_right ..))];rfl
  have probeD:=training_probe_frame (packedLabelWord w σ m j) (.fixed (patternHead L) L.u count L.v)
    (c:=c) (d:=d) (fun a ha=> low a (by simp at ha;omega)) regs.probe
  have copyD:=copy.frame (n:=d.mem) (fun a x y=> low a (by omega))
  have oldD : HeaderImage d base 0 (countRecordHeap j counts payload):=by intro a ha;rw [readSame];exact old a ha
  have zeroD (a : ℕ) (h : headOff≤ a) : readBit d.mem base a=false:=(readSame a).trans (blank a h)
  have src (a : ℕ) (ha : origin.addr≤ a) (hb : a< base) :
      (d.mem a).toNat=((xs++List.ofFn row++[]).foldl (fun (st : Packed) z=> st.push g (p*p) (digit z)) origin).mem a:=by
    rw [high a ha,List.append_nil];exact source a ha hb
  obtain ⟨_,gu,gv⟩:=trained_probe_labels_coded P T seed hm j active
  have apart:=promotion_seed_before_heap P T seed hm j active g
  have core:=promote_trained_hierarchy (w:=w) (σ:=σ) (m:=m) (n:=n) (i:=j) (base:=base) (g:=g)
    capPre rest coins d locD counts payload sizes (patternHead L) L.u L.v origin row xs []
    probeD gu gv oldD zeroD
    ((congrArg BitVec.toNat (low 20 (by decide))).trans regs.word)
    ((congrArg BitVec.toNat (low 21 (by decide))).trans regs.heap)
    ((congrArg BitVec.toNat (low 22 (by decide))).trans regs.offset)
    ((congrArg BitVec.toNat (low 23 (by decide))).trans regs.labelWidth)
    ((congrArg BitVec.toNat (low 24 (by decide))).trans regs.depth)
    ((congrArg BitVec.toNat (low 26 (by decide))).trans regs.hashCap)
    ((congrArg BitVec.toNat (low 14 (by decide))).trans regs.level)
    ((congrArg BitVec.toNat (low 171 (by decide))).trans regs.alphabet)
    limits.word limits.metadata limits.cursor limits.addr (by simpa only [List.length_nil,Nat.add_zero,startIndex,xs,rounds,p,q,b,origin,off,trainedPayloadStart,counts,trainedCounts,B,hashInputWidth,m] using copyD)
    rfl rfl (by decide : 128≤512) apart limits.groupPos limits.groupFits limits.primeSquare limits.rounds
    limits.seedStop limits.digitWidth limits.primeBits limits.used (by omega : 172≤ base) limits.seedAddr src
  dsimp only at core
  rw [←code] at core
  obtain ⟨u,endPC,zIn,zOut,zCo,img,lens,zeros,seedSafe,regSafe,space⟩:=core
  let z:=run Q coins d u
  have area : off+2*cap≤ bits:=trained_parent_area_cover σ m n B j
  have headLe : headOff≤ off:=Nat.le_add_right _ _
  have headerEnd : headOff≤ bits:=by omega
  have regKeep (a : ℕ) (lower : 71≤ a) (window : a<80 ∨ 128≤ a) (under : a< base) : z.mem a=d.mem a:=by
    apply regSafe
    intro hit
    have place:=promotion_install_cell (a:=a) (q:=q) (d:=rounds) headerEnd area limits.used hit
    omega
  have savedZ:=ss.frame (d:=z) (fun a lo hi=> regKeep a (by omega) (Or.inr (by omega)) (by omega))
  have got:=trained_heap_callback_image (σ:=σ) (m:=m) (n:=n) (i:=j) (base:=base) (w:=w)
    z counts payload L.u L.v row lens img
  have heapBound : promotionInstallCells w base headOff off cap q rounds⊆Finset.range 512∪guardedRecordArea base bits w:=
    promotion_install_area (by have h:=limits.word;omega) headerEnd area limits.used
  let arena:=c.written∪(Finset.range 512∪guardedRecordArea base bits w)
  have dArea : d.written⊆arena:=by
    rw [show d.written=c.written∪regCells capturePromotionOps from dwr]
    exact Finset.union_subset Finset.subset_union_left
      (((by decide : regCells capturePromotionOps⊆Finset.range 512).trans Finset.subset_union_left).trans Finset.subset_union_right)
  have zArea : z.written⊆arena:=(space u le_rfl).trans (Finset.union_subset dArea (heapBound.trans Finset.subset_union_right))
  have whole : run Q coins c (10+u)=z:=run_add ..
  refine ⟨10+u,?_⟩
  dsimp only
  rw [whole]
  refine ⟨endPC.trans ?_,zIn.trans din,zOut.trans dout,zCo.trans dco,savedZ,got,zeros,?_,?_,?_,?_,?_,?_⟩
  · rw [promotion_installed_length,promotion_capture_length]
  · intro a ha hb;exact (seedSafe a ha hb).trans (high a ha)
  · exact (regKeep 75 (by decide) (Or.inl (by decide)) (by omega)).trans (low 75 (by decide))
  · exact (regKeep 141 (by decide) (Or.inr (by decide)) (by omega)).trans (low 141 (by decide))
  · intro r hr
    obtain ⟨lo,bank,ub⟩:=hr
    exact (regKeep r (by omega) (by omega) ub).trans (mem r (by omega))
  · apply PromotionHeapImage.initial
    · simp only [promotionInitialRow, trained_scan_payload_initial, counts, trainedCounts, row, hashInputWidth, L, B, m, n, Nat.add_assoc, Nat.reduceAdd] at lens ⊢
      exact lens
    · simp only [promotionInitialRow, trained_scan_payload_initial, counts, trainedCounts, row, hashInputWidth, L, B, m, n, Nat.add_assoc, Nat.reduceAdd] at img ⊢
      exact img
    · exact zeros
  · intro a ha;exact (run_written_mono Q coins c ha).trans (whole.symm ▸ zArea)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionFromLock -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem guarded_area_grows {base a b w : ℕ} (h : a≤ b) : guardedRecordArea base a w⊆guardedRecordArea base b w := by
  intro x hx
  obtain ⟨lo,hi⟩:=packed_area_interval.mp hx
  apply packed_area_interval.mpr
  exact ⟨lo,hi.trans_le (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) (by omega : a+2*w+w-1≤ b+2*w+w-1)) _)⟩

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem positive_lock_parent_run_framed {σ w k : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (word : 2048*(k+1)*ell T.length≤ w)
    (i : ℕ) (active : i+1< topIndex (seededBuild P T seed)) (pre post : Program)
    (coins : ℕ→BitVec w) (c : Config w) (pc : c.pc=pre.length) (payload : ℕ→List Bool) (initial : ℕ→ℕ)
    (ready : PromotionReady P T seed (i+1) c payload initial) :
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let j:=i+1
    let L:=lvl B j
    let D:=lvl B (j+1)
    let g:=w/(2*hashQ (hashB σ m))
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    let off:=trainedPayloadStart σ m n B j
    let bits:=trainedHeapBits σ m n B (j+1)
    let Q:=promotePackedProgram pre post
    PromotionMachineLimits w σ m j L.c off base →
    ∃ t,let z:=run Q coins c t
      z.pc=pre.length+2611 ∧ z.mem 37=packedLabelWord w σ m (j+1) (patternHead D) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ r,PromotionKeeps r base → z.mem r=c.mem r) ∧
      PromotionHeapImage P T seed j z payload ∧
      ∀ s≤ t,(run Q coins c s).written⊆c.written∪(Finset.range 512∪guardedRecordArea base bits w) := by
  intro m n B j L D g base off bits Q lim
  obtain ⟨regs,copy,sizes,old,blank,src,hash,size⟩:=ready
  obtain ⟨s,pcA,aIn,aOut,aCo,saved,img,_,_,a75,a141,aKeep,stackA,aFoot⟩:=install_from_locked_probe_framed P T seed hm j active
    pre post coins c payload initial pc regs copy sizes old blank src lim
  let a:=run Q coins c s
  let b:=run Q coins a 21
  have layout:=promote_packed_layout pre post
  have atA : a.pc=(promotionInstalledPrefix pre).length:=pcA
  obtain ⟨pcB,scan,bi,bo,bc,bw,keep⟩:=enter_promotion_scan coins a (atA.symm ▸ layout.2.2.1) saved
    ((congrArg BitVec.toNat a141).trans hash) lim.countFits
  have atB : b.pc=(promotionScannerPrefix pre).length:=by
    rw [promotion_scanner_length]
    exact pcB.trans (by rw [atA,promotion_installed_length])
  have safe : 512≤ base:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
  let tail:=(Nat.clog 2 (L.c+2)+1)*slotBits (kCnt σ m) n+3
  have imageB : HeaderImage b base off (trainedScanPayload seed w j L.c tail L.u L.v):=by
    intro x hx
    rw [readBit,keep _ (show 60≤ base+(off+x)/w from (by omega : 60≤ base).trans (Nat.le_add_right ..))]
    exact img x hx
  have hb : (b.mem 141).toNat=hashB σ m:=(congrArg BitVec.toNat ((keep 141 (by decide)).trans a141)).trans hash
  have sb : (b.mem 75).toNat=Nat.clog 2 (m+σ):=(congrArg BitVec.toNat ((keep 75 (by decide)).trans a75)).trans size
  obtain ⟨u,pcZ,head,zi,zo,zc,zKeep,outside,zFoot⟩:=trained_parent_from_record_framed P T seed hm mn twice hn alphabet word i active
    coins b atB layout.2.2.2 safe hb sb scan imageB lim.cursor lim.addr
  have stackB : PromotionHeapImage P T seed j b payload:=stackA.frame512
    (fun r hr=> keep r (by omega))
  have stackZ : PromotionHeapImage P T seed j (run Q coins b u) payload:=stackB.transport outside
  let area:=c.written∪(Finset.range 512∪guardedRecordArea base bits w)
  have aArea : a.written⊆area:=aFoot s le_rfl
  have bArea : b.written⊆area:=by
    rw [show b.written=a.written∪regCells enterPromotionScanOps from bw]
    exact Finset.union_subset aArea (((by decide : regCells enterPromotionScanOps⊆Finset.range 512).trans
      Finset.subset_union_left).trans Finset.subset_union_right)
  have heap:=guarded_area_grows (w:=w) (base:=base) (trained_parent_area_cover σ m n B j)
  have last : (run Q coins b u).written⊆area:=(zFoot u le_rfl).trans (Finset.union_subset bArea
    ((Finset.union_subset_union_right heap).trans Finset.subset_union_right))
  have total : run Q coins c (s+21+u)=run Q coins b u:=by rw [run_add,run_add]
  refine ⟨s+21+u,?_⟩
  dsimp only
  rw [total]
  exact ⟨pcZ.trans (by rw [promotion_scanner_length]),head,zi.trans (bi.trans aIn),zo.trans (bo.trans aOut),
    zc.trans (bc.trans aCo),fun r hr=>(zKeep r hr).trans ((keep r (by obtain ⟨low,_,_⟩:=hr;omega)).trans (aKeep r hr)),
    stackZ,fun r hr=>(run_written_mono Q coins c hr).trans (total.symm ▸ last)⟩

theorem packed_promotion_for_widths (k : ℕ) :
    ∃ W : ℕ, 2048*(k+1)≤ W ∧ ∀ cw, W≤ cw → ∃ K, PackedPromotionAt k cw K := by
  obtain ⟨threshold,baseWide,limits⟩:=promotion_machine_width_at_least k
  refine ⟨threshold,baseWide,?_⟩
  intro cw enough
  have wide:=baseWide.trans enough
  obtain ⟨K,charge⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ P T seed pre post hm mn twice hn alpha i active m n B j D w Q g base coins c payload initial pc ready inside
  let fresh : Config w:={c with written:=∅}
  have word : 2048*(k+1)*ell n≤ w:=Nat.mul_le_mul_right _ wide
  have valid : PromotionReady P T seed j fresh payload initial:=by
    obtain ⟨r,copy,sizes,old,blank,src,hash,size⟩:=ready
    exact ⟨⟨r.probe,r.word,r.heap,r.offset,r.labelWidth,r.depth,r.hashCap,r.level,r.alphabet⟩,
      copy,sizes,old,blank,src,hash,size⟩
  obtain ⟨t,pz,head,ii,oo,cc,keep,stack,foot⟩:=positive_lock_parent_run_framed P T seed hm mn twice hn alpha word i active pre post coins
    fresh pc payload initial valid (limits P T seed hm mn hn alpha (Nat.mul_le_mul_right _ enough) j active)
  have replay (s : ℕ) : run Q coins c s=withPriorWrites c.written (run Q coins fresh s):=by
    have restore : withPriorWrites c.written fresh=c:=by simp [withPriorWrites,fresh]
    conv_lhs => rw [←restore]
    exact run_prior ..
  have room : trainedHeapBits σ m n B j≤ trainedHeapBits σ m n B (j+1):=by
    simp only [trainedHeapBits,startBit,Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  have carries : trainedParentArena w σ m n B j⊆trainedParentArena w σ m n B (j+1):=
    Finset.union_subset_union_right (guarded_area_grows room)
  let A:=trainedParentArena w σ m n B (j+1)
  have scratch : Finset.range 512∪guardedRecordArea base (trainedHeapBits σ m n B (j+1)) w⊆A:=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
  refine ⟨t,?_⟩
  dsimp only
  rw [replay t]
  refine ⟨pz,head,ii,oo,cc,keep,stack.frame (fun _ _=> rfl),?_⟩
  intro s hs
  have kept : (run Q coins fresh s).written⊆Finset.range 512∪guardedRecordArea base (trainedHeapBits σ m n B (j+1)) w:=by
    simpa only [fresh,Finset.empty_union] using foot s hs
  have real : (run Q coins c s).written⊆A:=by
    rw [replay s]
    exact Finset.union_subset (kept.trans scratch) (inside.trans carries)
  refine ⟨real,charge P T seed hm mn hn alpha (j+1) active _ real,?_⟩
  intro a low high
  rw [replay s]
  apply run_mem_of_unwritten Q coins fresh s a
  intro hit
  rcases Finset.mem_union.mp (kept hit) with h|h
  · exact (Nat.not_lt_of_ge low) (Finset.mem_range.mp h)
  · exact (Nat.not_lt_of_ge (packed_area_interval.mp h).1) high

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem solution (k : ℕ) :
    ∃ W : ℕ, 2048*(k+1)≤ W ∧ ∀ cw, W≤ cw → ∃ K, PackedPromotionAt k cw K :=
  @ExactPatternStream.ImplementationProof.packed_promotion_for_widths k
