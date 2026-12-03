-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_public_record_at_least
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:37:59.619581+00:00
-- url     : https://prove2.me/submissions/b8c0e14a-11d0-4cea-aef3-87a94af7a63e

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
import Theorems.hex_8a.hex_d4.Thm_ExactPatternStream_ImplementationProof_first_adaptive_promotion_header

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

theorem Reach.one {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : step Q ω a = b) : Reach Q ω a b := ⟨1,h⟩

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

end ExactPatternStream.PackedRAM
end

/- Stage.LabelCode -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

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

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedRecordMutation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem count_record_heap_snoc (height : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) :
    countRecordHeap (height+1) counts payload =
      countRecordHeap height counts payload++(countHeader (counts height)++payload height) := by
  unfold countRecordHeap
  rw [List.range_succ,List.map_append,record_heap_append]
  simp [recordHeap]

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

/- Stage.SeedFirstCopyArgs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem retained_length_from_cursor {g start address unused D : ℕ} (pos : start≤ address)
    (free : unused≤ g) (eq : g*address+(g-unused)=g*start+D) :
    g*(address-start)+(g-unused)=D := by
  have add : address=start+(address-start) := by omega
  conv at eq => lhs; rw [add,Nat.mul_add]
  omega

theorem first_copy_cursor {P : Program} {w D p b g start address unused base off : ℕ}
    (ω : Tape w) (a : Config w)
    (site : ∀ j< firstCopyCursorOps.length,P[a.pc+j]?=firstCopyCursorOps[j]?.map Assignment.instr)
    (ph : (a.mem 192).toNat=p) (group : (a.mem 194).toNat=g) (bits : (a.mem 45).toNat=b)
    (atWord : (a.mem 202).toNat=address) (rem : (a.mem 203).toNat=unused)
    (origin : (a.mem 64).toNat=start) (width : (a.mem 66).toNat=w)
    (record : (a.mem 67).toNat=base) (offset : (a.mem 68).toNat=off)
    (pos : start≤ address) (free : unused≤ g)
    (volume : g*address+(g-unused)=g*start+D) (room : D<2^w) (twoFit : 2<2^w) :
    let d:=run P ω a 12
    d.pc=a.pc+12 ∧ CopyRegs d.mem 0 D p D start g base off (b/2) 0 ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j<60 ∨ 70< j → d.mem j=a.mem j) ∧
      d.written⊆a.written∪Finset.Icc 60 70 := by
  have len:=retained_length_from_cursor pos free volume
  have hw : 0< w := by by_contra! z;have hz:=Nat.eq_zero_of_le_zero z;subst w;norm_num at twoFit
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one];exact Nat.mod_eq_of_lt twoFit
  have wordDiff : (a.mem 202-a.mem 64).toNat=address-start := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,origin,atWord];exact pos),atWord,origin]
  have slots : (a.mem 194-a.mem 203).toNat=g-unused := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,rem,group];exact free),group,rem]
  have stored : (a.mem 194*(a.mem 202-a.mem 64)).toNat=g*(address-start) := by
    rw [BitVec.toNat_mul,wordDiff,group,Nat.mod_eq_of_lt (by omega)]
  have count : (a.mem 194*(a.mem 202-a.mem 64)+(a.mem 194-a.mem 203)).toNat=D := by
    rw [BitVec.toNat_add,stored,slots,len,Nat.mod_eq_of_lt room]
  obtain ⟨pc,mem,ins,outs,coin,wr⟩:=reg_circuit P ω firstCopyCursorOps a site
  let d:=run P ω a 12
  change d.mem=regEval firstCopyCursorOps a.mem at mem
  change d.written=a.written∪regCells firstCopyCursorOps at wr
  have cells : regCells firstCopyCursorOps ⊆ Finset.Icc 60 70 := by decide
  refine ⟨pc,?_,ins,outs,coin,?_,by rw [wr];exact Finset.union_subset_union_right cells⟩
  · rw [mem]
    constructor
    · change (a.mem 60-a.mem 60).toNat=0;simp
    · change ((a.mem 194 ||| a.mem 194)*(a.mem 202-a.mem 64)+((a.mem 194 ||| a.mem 194)-a.mem 203)).toNat=D
      simpa only [BitVec.or_self] using count
    · change (a.mem 192 ||| a.mem 192).toNat=p;simpa using ph
    · change ((_ ||| _):BitVec w).toNat=D
      rw [BitVec.or_self]
      change ((a.mem 194 ||| a.mem 194)*(a.mem 202-a.mem 64)+((a.mem 194 ||| a.mem 194)-a.mem 203)).toNat=D
      simpa using count
    · exact origin
    · change (a.mem 194 ||| a.mem 194).toNat=g;simpa using group
    · exact width
    · exact record
    · exact offset
    · change (a.mem 45/((1:BitVec w)+1)).toNat=b/2
      rw [BitVec.toNat_udiv,bits,two]
    · change (a.mem 70-a.mem 70).toNat=0;simp
  · intro j away
    rw [mem]
    exact regEval_preserves _ _ _ (fun h => by have eq:=Finset.mem_Icc.mp (cells h);omega)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstRecordAddresses -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem first_record_addresses {w g logSize logCount : ℕ} {P : Program} (ω : Tape w)
    (a : Config w)
    (site : ∀ j< firstRecordAddressOps.length,P[a.pc+j]?=firstRecordAddressOps[j]?.map Assignment.instr)
    (hardware : (a.mem 1).toNat=w) (size : (a.mem 75).toNat=logSize)
    (count : (a.mem 76).toNat=logCount) (group : (a.mem 194).toNat=g)
    (constants : 544<2^w) (fits : 512+68*(8*logSize)+1<2^w)
    (header : 2*logCount+1<2^w) :
    let d:=run P ω a 16
    d.pc=a.pc+16 ∧ (d.mem 64).toNat=512 ∧ (d.mem 66).toNat=w ∧
      (d.mem 67).toNat=512+68*(8*logSize)/g+1 ∧ (d.mem 68).toNat=2*logCount+1 ∧
      (∀ j,j∉({60,61,64,66,67,68}:Finset ℕ)→d.mem j=a.mem j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      d.written=a.written∪{60,61,64,66,67,68} := by
  obtain ⟨pc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω firstRecordAddressOps a site
  let d:=run P ω a 16
  change d.mem=regEval firstRecordAddressOps a.mem at mem
  change d.written=a.written∪regCells firstRecordAddressOps at writes
  have cells : regCells firstRecordAddressOps=({60,61,64,66,67,68}:Finset ℕ) := by decide
  have hw : 0< w := by by_contra! z;have zz:=Nat.eq_zero_of_le_zero z;subst w;norm_num at constants
  let one:BitVec w:=1
  let two:=one+one
  let four:=two+two
  have o : one.toNat=1 := BitVec.toNat_one hw
  have t : two.toNat=2 := by change (one+one).toNat=_;rw [BitVec.toNat_add,o,Nat.mod_eq_of_lt (by omega)]
  have f : four.toNat=4 := by change (two+two).toNat=_;rw [BitVec.toNat_add,t,Nat.mod_eq_of_lt (by omega)]
  have v : (four+one).toNat=5 := by rw [BitVec.toNat_add,f,o,Nat.mod_eq_of_lt (by omega)]
  have e : (four+four).toNat=8 := by rw [BitVec.toNat_add,f,Nat.mod_eq_of_lt (by omega)]
  have n : (four+four+one).toNat=9 := by rw [BitVec.toNat_add,e,o,Nat.mod_eq_of_lt (by omega)]
  let source:=one <<< (four+four+one).toNat
  let extra:=one <<< (four+one).toNat
  have sourceNat : source.toNat=512 := by
    change (one <<< (four+four+one).toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,o,n];exact Nat.mod_eq_of_lt (by omega : 512<2^w)
  have extraNat : extra.toNat=32 := by
    change (one <<< (four+one).toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,o,v];exact Nat.mod_eq_of_lt (by omega : 32<2^w)
  have scale : (extra+source).toNat=544 := by
    rw [BitVec.toNat_add,extraNat,sourceNat,Nat.mod_eq_of_lt constants]
  have product : ((extra+source)*a.mem 75).toNat=68*(8*logSize) := by
    rw [BitVec.toNat_mul,scale,size,show 544*logSize=68*(8*logSize) by omega,Nat.mod_eq_of_lt (by omega)]
  have quotient : ((extra+source)*a.mem 75/a.mem 194).toNat=68*(8*logSize)/g := by rw [BitVec.toNat_udiv,product,group]
  have small := Nat.div_le_self (68*(8*logSize)) g
  have addr : ((extra+source)*a.mem 75/a.mem 194+source).toNat=68*(8*logSize)/g+512 := by
    rw [BitVec.toNat_add,sourceNat,quotient,Nat.mod_eq_of_lt (by omega)]
  have double : (a.mem 76+a.mem 76).toNat=2*logCount := by
    rw [BitVec.toNat_add,count,←Nat.two_mul,Nat.mod_eq_of_lt (by omega)]
  refine ⟨pc,?_,?_,?_,?_,?_,ins,outs,coin,by rw [writes,cells]⟩
  · rw [mem];exact sourceNat
  · rw [mem];change (a.mem 1 ||| a.mem 1).toNat=w;simpa using hardware
  · rw [mem];change ((extra+source)*a.mem 75/a.mem 194+source+one).toNat=_
    rw [BitVec.toNat_add,addr,o,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [mem];change (a.mem 76+a.mem 76+one).toNat=_
    rw [BitVec.toNat_add,double,o,Nat.mod_eq_of_lt header]
  · intro j hj
    rw [mem];exact regEval_preserves _ _ _ (cells ▸ hj)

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

/- Stage.PromotionPublicState -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SeedRow

theorem root_heap_image {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (c : Config w) (j : ℕ) :
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let L:=lvl B 0
    let base:=promotionHeapBase w σ m
    L.c=j →
    HeaderImage c base 0 (countHeader j ++ firstRecordPayload (w:=w) n j
      (levelSeed seed 0 (hashInputWidth σ m B 0)) L.u L.v) →
    (∀ a,(countHeader j).length+countPayloadBits σ m n 0 j≤ a → readBit c.mem base a=false) →
    PromotionHeapImage P T seed 0 c (fun _=>[]) := by
  intro m n B L base count im zero
  subst j
  let row := promotionInitialRow (w:=w) P T seed 0
  have logTwice : Nat.clog 2 (2*(L.c+2))=Nat.clog 2 (L.c+2)+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(L.c+2))]
    rw [show (2*(L.c+2)+2-1)/2=L.c+2 by omega]
  apply PromotionHeapImage.initial
  · intro a ha
    obtain rfl : a=0:=by omega
    rw [Function.update_self]
    change (trainedScanPayload seed w 0 L.c _ L.u L.v).length = countPayloadBits σ m n 0 L.c
    rw [trained_scan_payload_initial]
    simp only [counterRecordPrefix,counterField,List.length_append,List.length_ofFn,List.length_replicate,
      countPayloadBits,logTwice]
    dsimp only [m,n,L,B] at *
    omega
  · rw [count_record_heap_snoc, Function.update_self]
    exact im
  · intro a ha
    apply zero
    simpa only [trainedHeapBits,startBit,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,
      countRecordBits,trainedCounts] using ha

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

/- Stage.FirstCountHeaderInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

theorem first_count_length (entry : ℕ) : (firstCountCode entry).length=145 := by
  simp only [firstCountCode,List.length_append,List.length_map,copyBank_length]
  rfl

private theorem lemma92FirstCountHeaderInstall_mapped_at (pre post : Program) (ops : List Assignment) :
    ∀ i < ops.length,(pre++ops.map Assignment.instr++post)[pre.length+i]?=ops[i]?.map Assignment.instr := by
  intro i hi
  rw [inline_append pre _ post i (by simpa using hi),List.getElem?_map]

theorem first_count_append (pre post : Program) :
    FirstCountAt (pre++firstCountCode pre.length++post) pre.length := by
  let save := (copyBank 0 96 48).map Assignment.instr
  let setup := firstCountSetup.map Assignment.instr
  let restore := (copyBank 96 0 48).map Assignment.instr
  let body := storeCountHeaderCode (pre.length+53)
  have ls : save.length=48 := by simp [save]
  have lu : setup.length=5 := rfl
  have lb : body.length=44 := rfl
  have atStore := store_count_header_layout (pre++save++setup) (restore++post)
  have loc : (pre++save++setup).length=pre.length+53 := by simp only [List.length_append,ls,lu]
  dsimp only at atStore
  rw [loc] at atStore
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [firstCountCode,save,setup,body,restore,List.append_assoc,copyBank_length,show firstCountSetup.length=5 from rfl] using
      lemma92FirstCountHeaderInstall_mapped_at pre (setup++body++restore++post) (copyBank 0 96 48)
  · have h:=lemma92FirstCountHeaderInstall_mapped_at (pre++save) (body++restore++post) firstCountSetup
    rw [List.length_append,ls] at h
    simpa only [firstCountCode,save,setup,body,restore,List.append_assoc,copyBank_length,show firstCountSetup.length=5 from rfl] using h
  · simpa only [firstCountCode,save,setup,body,restore,List.append_assoc,copyBank_length,show firstCountSetup.length=5 from rfl] using atStore.1
  · simpa only [firstCountCode,save,setup,body,restore,List.append_assoc,copyBank_length,show firstCountSetup.length=5 from rfl] using atStore.2
  · have h:=lemma92FirstCountHeaderInstall_mapped_at (pre++save++setup++body) post (copyBank 96 0 48)
    have pos : (pre++save++setup++body).length=pre.length+97 := by
      simp only [List.length_append,ls,lu,lb]
    rw [pos] at h
    simpa only [firstCountCode,save,setup,body,restore,List.append_assoc,copyBank_length,show firstCountSetup.length=5 from rfl] using h

attribute [local irreducible] DynBrooks.run

theorem first_count_install_saved {Q : Program} {w entry base j : ℕ}
    (layout : FirstCountAt Q entry) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (count : (c.mem 2).toNat=j) (width : (c.mem 66).toNat=w)
    (heap : (c.mem 67).toNat=base) (depth : (c.mem 76).toNat=Nat.clog 2 (j+2))
    (field : (countHeader j).length ≤ w) (high : 144 ≤ base) (room : base+1 < 2^w)
    (fresh : ∀ i,readBit c.mem base i=false) :
    ∃ t,let d:=run Q ω c t
      d.pc=entry+145 ∧ (∀ tailWidth,HeaderImage d base 0 (countHeader j++List.replicate tailWidth false)) ∧
      (∀ i,(countHeader j).length ≤ i → readBit d.mem base i=false) ∧
      (∀ a,(a < 96 ∨ 144  ≤  a) → a ≠ base → a ≠ base+1 → d.mem a=c.mem a) ∧
      (∀ i, i<48 → d.mem (96+i)=c.mem i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ s ≤ t,(run Q ω c s).written ⊆ c.written ∪ (Finset.range 144 ∪ {base,base+1}) := by
  let a:=run Q ω c 48
  obtain ⟨pa,saved,keepA,ia,oa,ca,wa⟩:=copy_register_bank (src:=0) (dst:=96) (n:=48) ω c
    (Or.inl (by decide)) (pc.symm ▸ layout.save)
  have atA : a.pc=entry+48 := pa.trans (congrArg (·+48) pc)
  let b:=run Q ω a 5
  obtain ⟨pb,view,ib,ob,cb,wb⟩:=reg_circuit Q ω firstCountSetup a (atA.symm ▸ layout.prep)
  change b.mem=regEval firstCountSetup a.mem at view
  change b.written=a.written∪regCells firstCountSetup at wb
  have atB : b.pc=entry+53 := pb.trans (by rw [atA];rfl)
  have keepB (i : ℕ) (hi : 12 < i) : b.mem i=a.mem i := by
    rw [view]; apply regEval_preserves
    simp only [regCells,firstCountSetup,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      Finset.mem_insert,Finset.notMem_empty,or_false];omega
  have argJ : (b.mem 12).toNat=j := by
    rw [view];change (a.mem 2 ||| a.mem 2).toNat=j;rw [BitVec.or_self,keepA 2 (by decide),count]
  have argW : (b.mem 2).toNat=w := by
    rw [view];change (a.mem 66 ||| a.mem 66).toNat=w;rw [BitVec.or_self,keepA 66 (by decide),width]
  have argBase : (b.mem 3).toNat=base := by
    rw [view];change (a.mem 67 ||| a.mem 67).toNat=base;rw [BitVec.or_self,keepA 67 (by decide),heap]
  have argD : (b.mem 10).toNat=Nat.clog 2 (j+2) := by
    rw [view];change (a.mem 76 ||| a.mem 76).toNat=_
    rw [BitVec.or_self,keepA 76 (by decide),depth]
  have arg0 : (b.mem 1).toNat=0 := by
    rw [view];change (a.mem 1-a.mem 1).toNat=0;simp
  obtain ⟨z,pz,img,ext,iz,oz,cz,keepZ,wz⟩ :=
    inline_store_count_header layout.builder layout.store ω b atB argJ argD field arg0 argW argBase
      (by omega) (by simpa using room)
  let h:=run Q ω b z
  have atH : h.pc=entry+97 := pz
  let d:=run Q ω h 48
  obtain ⟨pd,restored,keepD,id,od,cd,wd⟩:=copy_register_bank (src:=96) (dst:=0) (n:=48) ω h
    (Or.inr (by decide)) (atH.symm ▸ layout.restore)
  have away (a : ℕ) (lo : 48 ≤ a) (n1 : a ≠ base) (n2 : a ≠ base+1) :
      a∉buildCountHeaderCells∪putFieldCells base 0 w := by
    simp only [buildCountHeaderCells,putFieldCells,Nat.zero_div,Nat.add_zero,Finset.mem_range,
      Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    omega
  have restoredAll (n : ℕ) (safe : n < 96 ∨ 144  ≤  n) (n1 : n ≠ base) (n2 : n ≠ base+1) : d.mem n=c.mem n := by
    by_cases low : n < 48
    · have bk1 : 96+n ≠ base := by omega
      have bk2 : 96+n ≠ base+1 := by omega
      simpa only [Nat.zero_add] using (restored n low).trans ((keepZ _ (away _ (by omega) bk1 bk2)).trans
        ((keepB (96+n) (by omega)).trans (saved n low)))
    · exact (keepD n (Or.inr (by omega))).trans ((keepZ n (away n (by omega) n1 n2)).trans
        ((keepB n (by omega)).trans (keepA _ safe)))
  have rd (i : ℕ) : readBit d.mem base i=readBit h.mem base i := by
    unfold readBit;rw [keepD _ (.inr (by have le := Nat.le_add_right base (i/w);omega))]
  have blank (i : ℕ) : readBit b.mem base i=false := by
    have le := Nat.le_add_right base (i/w)
    rw [readBit,keepB _ (by omega),keepA _ (.inr (by omega))]
    exact fresh i
  have suffix (i : ℕ) (hi : (countHeader j).length ≤ i) : readBit d.mem base i=false :=
    (rd i).trans ((ext i (.inr (by simpa using hi))).trans (blank i))
  have full (tailWidth : ℕ) : HeaderImage d base 0 (countHeader j++List.replicate tailWidth false) := by
    intro i hi
    by_cases earlier : i < (countHeader j).length
    · rw [List.getElem?_append_left earlier,rd]; exact img i earlier
    · have within : i-(countHeader j).length < tailWidth := by
        simp only [List.length_append,List.length_replicate] at hi;omega
      rw [Nat.zero_add,suffix i (by omega),List.getElem?_append_right (by omega)]
      simp [List.getElem?_eq_getElem (show i-(countHeader j).length < (List.replicate tailWidth false).length by simpa)]
  let R:=c.written ∪ (Finset.range 144 ∪ {base,base+1})
  have lowR {n : ℕ} (hn : n < 144) : n∈R := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hn))
  have aR : a.written ⊆ R := by
    intro n hn
    rcases (wa n).mp hn with prev|slot
    · exact Finset.mem_union_left _ prev
    · exact lowR slot.2
  have bR : b.written ⊆ R := by
    rw [wb]
    apply Finset.union_subset aR
    have fit : regCells firstCountSetup ⊆ Finset.range 144 := by decide
    exact fun _ h=> lowR (Finset.mem_range.mp (fit h))
  have hR : h.written ⊆ R := by
    apply (wz z le_rfl).trans (Finset.union_subset bR ?_)
    intro n hn
    by_cases hn' : n < 144
    · exact lowR hn'
    · have pair : n=base ∨ n=base+1 := by
        by_contra! hb
        exact away n (by omega) hb.1 hb.2 hn
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simpa using pair))
  have dR : d.written ⊆ R := by
    intro n hn
    rcases (wd n).mp hn with prev|slot
    · exact hR prev
    · exact lowR (by omega)
  have shadow (i : ℕ) (hi : i<48) : d.mem (96+i)=c.mem i := by
    exact (keepD _ (.inr (by omega))).trans ((keepZ _ (away _ (by omega) (by omega) (by omega))).trans
      ((keepB _ (by omega)).trans (by simpa only [Nat.zero_add] using saved i hi)))
  have clock : run Q ω c (48+5+z+48)=d := by simp only [run_add];rfl
  refine ⟨48+5+z+48,?_⟩
  dsimp only
  rw [clock]
  exact ⟨pd.trans (by rw [atH]),full,suffix,restoredAll,shadow,id.trans (iz.trans (ib.trans ia)),
    od.trans (oz.trans (ob.trans oa)),cd.trans (cz.trans (cb.trans ca)),
    fun s hs => (run_written_mono Q ω c hs).trans (clock.symm ▸ dR)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.WordWidthRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92WordWidthRAM_moving_bit {j w : ℕ} (h : j< w) :
    (BitVec.ofNat w (2^j)).msb=decide (w-1≤ j) := by
  rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (Nat.pow_le_pow_iff_right (by decide : 1<2) (n:=w-1) (m:=j))

private theorem lemma92WordWidthRAM_width_at {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (j : ℕ) (lower : j< w) : lemma92WordWidthRAM_WidthAt (run widthCode ω c (3+4*j)) j := by
  induction j with
  | zero => simp [lemma92WordWidthRAM_WidthAt,run,Function.iterate_succ_apply',step,widthCode,Config.assign,pc]
  | succ j ih =>
    let d:=run widthCode ω c (3+4*j)
    obtain ⟨entry,bit,counter,unit⟩:=ih (by omega)
    change d.pc=3 at entry
    change d.mem 0=BitVec.ofNat w (2^j) at bit
    change d.mem 1=BitVec.ofNat w (j+1) at counter
    change d.mem 2=1 at unit
    have sign : (d.mem 0).msb=false := by
      rw [bit,lemma92WordWidthRAM_moving_bit (by omega),decide_eq_false (by omega)]
    have nextbit : d.mem 0+d.mem 0=BitVec.ofNat w (2^(j+1)) := by
      rw [bit,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have nextcount : d.mem 1+d.mem 2=BitVec.ofNat w (j+1+1) := by
      rw [counter,unit]; exact (BitVec.ofNat_add (j+1) 1).symm
    rw [show 3+4*(j+1)=(3+4*j)+4 by omega,run_add]
    change lemma92WordWidthRAM_WidthAt (run widthCode ω d 4) (j+1)
    simp [lemma92WordWidthRAM_WidthAt,run,Function.iterate_succ_apply',step,widthCode,Config.assign,entry,sign,
      nextbit,nextcount,unit,counter,BitVec.ofNat_add]

theorem width_read {w : ℕ} (hw : 0< w) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0) :
    let z:=run widthCode ω c ((3+4*(w-1))+1)
    z.pc=7 ∧ (z.mem 1).toNat=w := by
  let j:=w-1
  let d:=run widthCode ω c (3+4*j)
  have hj : j< w := by dsimp [j]; omega
  obtain ⟨entry,bit,counter,_⟩:=lemma92WordWidthRAM_width_at ω c pc j hj
  change d.pc=3 at entry
  change d.mem 0=BitVec.ofNat w (2^j) at bit
  change d.mem 1=BitVec.ofNat w (j+1) at counter
  have sign : (d.mem 0).msb=true := by rw [bit,lemma92WordWidthRAM_moving_bit hj,decide_eq_true (by rfl)]
  have result : (d.mem 1).toNat=w := by
    rw [counter,show j+1=w by dsimp [j]; omega,BitVec.toNat_ofNat,Nat.mod_eq_of_lt Nat.lt_two_pow_self]
  dsimp only
  rw [run_succ]
  change (step widthCode ω d).pc=7 ∧ ((step widthCode ω d).mem 1).toNat=w
  simp [step,widthCode,entry,sign,result]

theorem width_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run widthCode ω c t).written⊆c.written∪Finset.range 3 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I h
  simp only [widthCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.MachineProof
end

/- Stage.HeaderWordWidth -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_header_word_width {Q : Program} {entry w : ℕ} (code : AtBoundary Q widthCode entry 7)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry) (hw : 0 < w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+7 ∧ (d.mem 1).toNat=w ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 2 < i → d.mem i=c.mem i) ∧ d.written ⊆ c.written∪Finset.range 3 := by
  have one (z : Config w) : let d := step widthCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ i, 2 < i → d.mem i=z.mem i) := by
    cases eqn : widthCode[z.pc]? with
    | none => simp [step,eqn]
    | some i =>
      have ins := List.mem_of_getElem? eqn
      simp only [widthCode,List.mem_cons,List.not_mem_nil,or_false] at ins
      rcases ins with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,eqn,Config.assign] <;> first
        | split <;> simp
        | intro i hi; apply Function.update_of_ne; omega
  let c₀ := {c with pc:=0}
  have lifts : atBase entry c₀=c := by cases c; simp_all [c₀,atBase]
  let t := 3+4*(w-1)+1
  let z := run widthCode ω c₀ t
  have frame (j : ℕ) : let y := run widthCode ω c₀ j
      y.input=c₀.input ∧ y.output=c₀.output ∧ y.coinPos=c₀.coinPos ∧
      (∀ i, 2 < i → y.mem i=c₀.mem i) := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨a,b,d,h⟩ := one (run widthCode ω c₀ j)
      rw [run_succ]
      exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2.1,fun i hi => (h i hi).trans (ih.2.2.2 i hi)⟩
  obtain ⟨loc,read⟩ := width_read hw ω c₀ rfl
  obtain ⟨s,done,_⟩ := inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ loc
  rw [lifts] at done
  obtain ⟨ins,outs,cur,keep⟩ := frame t
  exact ⟨atBase entry z,⟨s,done⟩,congrArg (entry+·) loc,read,ins,outs,cur,keep,width_space ω c₀ t⟩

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

/- Stage.SeedFirstAddressLayout -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem first_address_append (pre post : Program) :
    FirstAddressAt (pre++firstAddressCode pre.length++post) pre.length := by
  let Q := pre++firstAddressCode pre.length++post
  have get (j : ℕ) (hj : j < 58) : Q[pre.length+j]?=(firstAddressCode pre.length)[j]? :=
    inline_append pre _ post j (by exact hj)
  change FirstAddressAt Q pre.length
  refine ⟨?_,?_,?_,?_,?_,get 29 (by decide),?_,?_,?_⟩
  · intro i hi
    rw [get i (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl

private theorem lemma92SeedFirstAddressLayout_charge_address {prev next original extra : Finset ℕ}
    (writes : next ⊆ prev∪extra) (prior : prev ⊆ original∪Finset.range 85)
    (inside : extra ⊆ Finset.range 85) : next ⊆ original∪Finset.range 85 :=
  writes.trans (Finset.union_subset prior (inside.trans Finset.subset_union_right))

attribute [local irreducible] DynBrooks.run

theorem first_record_address_from_lock {Q : Program} {entry w m σ j g : ℕ}
    (layout : FirstAddressAt Q entry) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (arity : (c.mem 2).toNat=j) (countdown : (c.mem 172).toNat+j=m)
    (alpha : (c.mem 171).toNat=σ) (group : (c.mem 194).toNat=g)
    (nonempty : 0 < m+σ) (sizeFit : 4*(m+σ) < 2^w) (countFit : 4*(j+2) < 2^w)
    (constantFit : 544 < 2^w) (arenaFit : 512+68*(8*Nat.clog 2 (m+σ))+1 < 2^w)
    (headerFit : 2*Nat.clog 2 (j+2)+1 < 2^w) :
    ∃ t, let d := run Q ω c t
      d.pc=entry+58 ∧ (d.mem 64).toNat=512 ∧ (d.mem 66).toNat=w ∧
      (d.mem 67).toNat=512+68*(8*Nat.clog 2 (m+σ))/g+1 ∧
      (d.mem 68).toNat=2*Nat.clog 2 (j+2)+1 ∧ (d.mem 75).toNat=Nat.clog 2 (m+σ) ∧
      (d.mem 76).toNat=Nat.clog 2 (j+2) ∧ (∀ i, i < 60 ∨ 84 < i → d.mem i=c.mem i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ s≤ t,(run Q ω c s).written ⊆ c.written∪Finset.range 85 := by
  have hw : 0 < w := by by_contra! hz; have zz:=Nat.eq_zero_of_le_zero hz; subst w; norm_num at constantFit
  let a := run Q ω c 5
  obtain ⟨pa,saved,keepA,ia,oa,ka,wa⟩ := copy_register_bank (src:=0) (dst:=80) (n:=5) ω c
    (Or.inl (by decide)) (pc.symm ▸ layout.save)
  have pa' : a.pc=entry+5 := pa.trans (congrArg (·+5) pc)
  let b := run Q ω a 2
  obtain ⟨pb,mb,ib,ob,kb,wb⟩ := reg_circuit Q ω firstAddressSum a (pa'.symm ▸ layout.sum)
  change b.mem=regEval firstAddressSum a.mem at mb
  have pb' : b.pc=entry+7 := pb.trans (by rw [pa']; rfl)
  have sumReg : (b.mem 0).toNat=m+σ := by
    rw [mb]
    change (a.mem 2+a.mem 172+a.mem 171).toNat=_
    have core : (a.mem 2+a.mem 172).toNat=m := by
      rw [BitVec.toNat_add,keepA 2 (by decide),keepA 172 (by decide),arity,Nat.add_comm j,countdown,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add,core,keepA 171 (by decide),alpha,Nat.mod_eq_of_lt (by omega)]
  have keepB (i : ℕ) (hi : 0 < i) : b.mem i=a.mem i := by
    rw [mb]; apply regEval_preserves
    simp [regCells,firstAddressSum,Nat.ne_of_gt hi]
  obtain ⟨z,bz,pz,_,logZ,iz,oz,kz,wz,keepZ⟩ := inline_clog layout.size ω b pb' sumReg nonempty sizeFit
  have pz' : z.pc=entry+16 := pz
  let e := run Q ω z 4
  obtain ⟨pe,me,ie,oe,ke,we⟩ := reg_circuit Q ω firstAddressCount z (pz'.symm ▸ layout.prepare)
  change e.mem=regEval firstAddressCount z.mem at me
  have pe' : e.pc=entry+20 := pe.trans (by rw [pz']; rfl)
  have logSizeE : e.mem 75=BitVec.ofNat w (Nat.clog 2 (m+σ)) := by
    rw [me]; change z.mem 3 ||| z.mem 3=_; simpa only [BitVec.or_self] using logZ
  have countReg : (e.mem 0).toNat=j+2 := by
    rw [me]
    change (z.mem 82+1+1).toNat=_
    have countWord : z.mem 82=c.mem 2 := (keepZ 82 (by decide)).trans ((keepB 82 (by decide)).trans (saved 2 (by decide)))
    have digit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    rw [BitVec.toNat_add,BitVec.toNat_add,countWord,arity,digit,
      Nat.mod_eq_of_lt (by omega : j+1 < 2^w),Nat.mod_eq_of_lt (by omega)]
  have keepE (i : ℕ) (hi : 4 < i) (ne : i≠75) : e.mem i=z.mem i := by
    rw [me];apply regEval_preserves
    simp only [firstAddressCount,regCells,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      Finset.mem_insert,Finset.notMem_empty,or_false]; omega
  obtain ⟨y,ey,py,_,logY,iy,oy,ky,wy,keepY⟩ := inline_clog layout.count ω e pe' countReg (by omega) countFit
  let f := y.assign 76 (y.mem 3)
  have yf : step Q ω y=f := by rw [step,py,layout.cache]; simp [f]
  have pf : f.pc=entry+30 := congrArg (·+1) py
  have keepF (i : ℕ) (ne : i≠76) : f.mem i=y.mem i := Function.update_of_ne ne _ _
  have fs : f.mem 75=BitVec.ofNat w (Nat.clog 2 (m+σ)) :=
    (keepF 75 (by decide)).trans ((keepY 75 (by decide)).trans logSizeE)
  have fc : f.mem 76=BitVec.ofNat w (Nat.clog 2 (j+2)) := by simpa only [f,Config.assign,Function.update_self] using logY
  obtain ⟨h,fh,ph,width,ih,oh,kh,keepH,wh⟩ := inline_header_word_width layout.width ω f pf hw
  have ph' : h.pc=entry+37 := ph
  have sizeH : (h.mem 75).toNat=Nat.clog 2 (m+σ) := by
    rw [keepH 75 (by decide),fs,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have le : Nat.clog 2 (m+σ) ≤ m+σ := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega
  have countH : (h.mem 76).toNat=Nat.clog 2 (j+2) := by
    rw [keepH 76 (by decide),fc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    omega
  have middle (i : ℕ) (hi : 4 < i) (n75 : i≠75) (n76 : i≠76) : h.mem i=a.mem i :=
    (keepH i (by omega)).trans ((keepF i n76).trans ((keepY i hi).trans ((keepE i hi n75).trans
      ((keepZ i hi).trans (keepB i (by omega))))))
  let u := run Q ω h 16
  obtain ⟨pu,addr,word,record,payload,keepU,iu,ou,ku,wu⟩ :=
    first_record_addresses ω h (ph'.symm ▸ layout.addresses) width sizeH countH
      ((congrArg BitVec.toNat ((middle 194 (by decide) (by decide) (by decide)).trans (keepA 194 (by decide)))).trans group)
      constantFit arenaFit headerFit
  have pu' : u.pc=entry+53 := pu.trans (by rw [ph'])
  let d := run Q ω u 5
  obtain ⟨pd,restored,keepD,id,od,kd,wd⟩ := copy_register_bank (src:=80) (dst:=0) (n:=5) ω u
    (Or.inr (by decide)) (pu'.symm ▸ layout.restore)
  have fixed (i : ℕ) (ok : i < 60 ∨ 84 < i) : d.mem i=c.mem i := by
    by_cases low : i < 5
    · have slot : 80+i ∉ ({60,61,64,66,67,68}:Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      simpa only [Nat.zero_add] using (restored i low).trans ((keepU (80+i) slot).trans
        ((middle (80+i) (by omega) (by omega) (by omega)).trans (saved i low)))
    · have slot : i ∉ ({60,61,64,66,67,68}:Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      exact (keepD i (Or.inr (by omega))).trans ((keepU i slot).trans
        ((middle i (by omega) (by omega) (by omega)).trans (keepA i (by omega))))
  have r : Reach Q ω c d :=
    (show Reach Q ω c a from ⟨5,rfl⟩).trans ((show Reach Q ω a b from ⟨2,rfl⟩).trans
      (bz.trans ((show Reach Q ω z e from ⟨4,rfl⟩).trans (ey.trans ((Reach.one yf).trans
        (fh.trans ((show Reach Q ω h u from ⟨16,rfl⟩).trans ⟨5,rfl⟩)))))))
  obtain ⟨t,clock⟩ := r
  refine ⟨t,?_⟩
  dsimp only
  rw [clock]
  refine ⟨pd.trans (by rw [pu']),?_,?_,?_,?_,?_,?_,fixed,
    id.trans (iu.trans (ih.trans (iy.trans (ie.trans (iz.trans (ib.trans ia)))))),
    od.trans (ou.trans (oh.trans (oy.trans (oe.trans (oz.trans (ob.trans oa)))))),
    kd.trans (ku.trans (kh.trans (ky.trans (ke.trans (kz.trans (kb.trans ka)))))),?_⟩
  · rw [keepD 64 (by decide)];exact addr
  · rw [keepD 66 (by decide)];exact word
  · rw [keepD 67 (by decide)];exact record
  · rw [keepD 68 (by decide)];exact payload
  · rw [keepD 75 (by decide),keepU 75 (by decide)];exact sizeH
  · rw [keepD 76 (by decide),keepU 76 (by decide)];exact countH
  · let R:=c.written∪Finset.range 85
    have ba : a.written ⊆ R := by
      intro i hi
      rcases (wa i).mp hi with old|slot
      · exact Finset.mem_union_left _ old
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr slot.2)
    have bb : b.written ⊆ R := lemma92SeedFirstAddressLayout_charge_address wb.le ba (by decide)
    have zz : z.written ⊆ R := lemma92SeedFirstAddressLayout_charge_address wz bb (Finset.range_mono (by decide))
    have ee : e.written ⊆ R := lemma92SeedFirstAddressLayout_charge_address we.le zz (by decide)
    have yy : y.written ⊆ R := lemma92SeedFirstAddressLayout_charge_address wy ee (Finset.range_mono (by decide))
    have ff : f.written ⊆ R := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (by decide : 76∈Finset.range 85),yy⟩
    have hh : h.written ⊆ R := lemma92SeedFirstAddressLayout_charge_address wh ff (Finset.range_mono (by decide))
    have uu : u.written ⊆ R := lemma92SeedFirstAddressLayout_charge_address wu.le hh (by decide)
    have dd : d.written ⊆ R := by
      intro i hi
      rcases (wd i).mp hi with old|slot
      · exact uu old
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    intro s hs
    exact (run_written_mono Q ω c hs).trans (clock.symm ▸ dd)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstTrainedRecordOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem first_trained_record_operands {w σ m count base off : ℕ} {P : Program}
    (ω : Tape w) (a : Config w)
    (site : ∀ j< firstTrainedRecordOps.length,P[a.pc+j]?=firstTrainedRecordOps[j]?.map Assignment.instr)
    (hardware : (a.mem 66).toNat=w) (record : (a.mem 67).toNat=base) (offset : (a.mem 68).toNat=off)
    (raw : (a.mem 46).toNat=levelBits σ m 0) (b : (a.mem 45).toNat=hashB σ m)
    (size : (a.mem 75).toNat=Nat.clog 2 (m+σ)) (arity : (a.mem 76).toNat=Nat.clog 2 (count+2))
    (fit : countHashBits σ m 0 count < 2^w) :
    let d:=run P ω a 21
    d.pc=a.pc+21 ∧ (d.mem 20).toNat=w ∧ (d.mem 21).toNat=base ∧ (d.mem 22).toNat=off ∧
    (d.mem 23).toNat=levelBits σ m 0 ∧ (d.mem 24).toNat=Nat.clog 2 (count+2) ∧
    (d.mem 26).toNat=countHashBits σ m 0 count ∧ d.input=a.input ∧ d.output=a.output ∧
    d.coinPos=a.coinPos ∧ (∀ j, j∉({20,21,22,23,24,26,71,72,73}:Finset ℕ) → d.mem j=a.mem j) ∧
    d.written=a.written∪{20,21,22,23,24,26,71,72,73} := by
  let d:=run P ω a 21
  obtain ⟨pc,mem,ins,out,coin,writes⟩:=reg_circuit P ω firstTrainedRecordOps a site
  change d.mem=regEval firstTrainedRecordOps a.mem at mem
  change d.written=a.written∪regCells firstTrainedRecordOps at writes
  have same : regCells firstTrainedRecordOps=({20,21,22,23,24,26,71,72,73}:Finset ℕ) := by decide
  have view (r : ℕ) : a.mem r=BitVec.ofNat w (a.mem r).toNat := by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have one : (1:BitVec w)=BitVec.ofNat w 1 := rfl
  refine ⟨pc,?_,?_,?_,?_,?_,?_,ins,out,coin,?_,by rw [writes,same]⟩
  · rw [mem];change (a.mem 66 ||| a.mem 66).toNat=w;simpa only [BitVec.or_self] using hardware
  · rw [mem];change (a.mem 67 ||| a.mem 67).toNat=base;simpa only [BitVec.or_self] using record
  · rw [mem];change (a.mem 68 ||| a.mem 68).toNat=off;simpa only [BitVec.or_self] using offset
  · rw [mem];change (a.mem 46 ||| a.mem 46).toNat=_;simpa only [BitVec.or_self] using raw
  · rw [mem];change (a.mem 76 ||| a.mem 76).toNat=_;simpa only [BitVec.or_self] using arity
  · let two:BitVec w:=1+1
    let four:=two*two
    let k:=((four*four+1)*(four+1))*two
    rw [mem]
    change (k*a.mem 45*(a.mem 76+a.mem 76+a.mem 76+(four+four)*a.mem 75)).toNat=_
    have prec : a.mem 45=BitVec.ofNat w (hashB σ m) := (view 45).trans (congrArg (BitVec.ofNat w) b)
    have vv : a.mem 76=BitVec.ofNat w (Nat.clog 2 (count+2)) := (view 76).trans (congrArg (BitVec.ofNat w) arity)
    have ll : a.mem 75=BitVec.ofNat w (Nat.clog 2 (m+σ)) := (view 75).trans (congrArg (BitVec.ofNat w) size)
    rw [prec,vv,ll]
    simp only [k,four,two,one,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,BitVec.toNat_ofNat]
    change (170*hashB σ m*((Nat.clog 2 (count+2))+(Nat.clog 2 (count+2))+(Nat.clog 2 (count+2))+
        8*Nat.clog 2 (m+σ)))%2^w=_
    have sum : Nat.clog 2 (count+2)+Nat.clog 2 (count+2)+Nat.clog 2 (count+2)=3*Nat.clog 2 (count+2) := by omega
    rw [sum]
    exact Nat.mod_eq_of_lt fit
  · intro j hj
    rw [mem];exact regEval_preserves _ _ _ (same ▸ hj)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstRootWriterSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

theorem first_root_writer_layout (pre post : Program) :
    let Q:=pre++firstRootWriterCode++post
    (∀ i < 12,Q[pre.length+i]?=firstCopyCursorOps[i]?.map Assignment.instr) ∧
    (∀ i < 21,Q[pre.length+12+i]?=firstTrainedRecordOps[i]?.map Assignment.instr) := by
  intro Q
  constructor
  · intro i hi
    have eq:=inline_append pre (firstCopyCursorOps.map Assignment.instr) (firstTrainedRecordOps.map Assignment.instr++post)
      i (show i < 12 from hi)
    simpa only [Q,firstRootWriterCode,List.append_assoc,List.getElem?_map] using eq
  · intro i hi
    have eq:=inline_append (pre++firstCopyCursorOps.map Assignment.instr) (firstTrainedRecordOps.map Assignment.instr)
      post i (show i < 21 from hi)
    simpa only [Q,firstRootWriterCode,List.append_assoc,List.getElem?_map,List.length_append,
      show (firstCopyCursorOps.map Assignment.instr).length=12 from rfl] using eq

attribute [local irreducible] DynBrooks.run

theorem first_root_writer_setup {Q : Program} {w σ m count D g addr used base off : ℕ}
    (ω : Tape w) (c : Config w)
    (cursor : ∀ i < 12,Q[c.pc+i]?=firstCopyCursorOps[i]?.map Assignment.instr)
    (writer : ∀ i < 21,Q[c.pc+12+i]?=firstTrainedRecordOps[i]?.map Assignment.instr)
    (prime : (c.mem 192).toNat=hashPrime (hashB σ m)) (factor : (c.mem 194).toNat=g)
    (bits : (c.mem 45).toNat=hashB σ m) (raw : (c.mem 46).toNat=levelBits σ m 0)
    (address : (c.mem 202).toNat=addr) (unused : (c.mem 203).toNat=g-used)
    (start : (c.mem 64).toNat=512) (hardware : (c.mem 66).toNat=w)
    (arena : (c.mem 67).toNat=base) (payload : (c.mem 68).toNat=off)
    (lengthLog : (c.mem 75).toNat=Nat.clog 2 (m+σ)) (depth : (c.mem 76).toNat=Nat.clog 2 (count+2))
    (past : 512≤ addr) (free : used≤ g) (vol : g*addr+used=g*512+D)
    (rooms : D < 2^w) (two : 2 < 2^w) (hashFit : countHashBits σ m 0 count < 2^w) :
    let d:=run Q ω c 33
    d.pc=c.pc+33 ∧
    CopyRegs d.mem 0 D (hashPrime (hashB σ m)) D 512 g base off ((hashB σ m)/2) 0 ∧
    (d.mem 20).toNat=w ∧ (d.mem 21).toNat=base ∧ (d.mem 22).toNat=off ∧
    (d.mem 23).toNat=levelBits σ m 0 ∧ (d.mem 24).toNat=Nat.clog 2 (count+2) ∧
    (d.mem 26).toNat=countHashBits σ m 0 count ∧
    (∀ j, j < 20 ∨ 26 < j ∧ j < 60 ∨ 73 < j → d.mem j=c.mem j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    ∀ s≤33,(run Q ω c s).written ⊆ c.written ∪ Finset.range 74 := by
  let a:=run Q ω c 12
  obtain ⟨pa,regs,ia,oa,ca,keepA,wa⟩ :=
    first_copy_cursor ω c cursor prime factor bits address unused start hardware arena payload past
      (by omega) (by rwa [show g-(g-used)=used by omega]) rooms two
  have pcA : a.pc=c.pc+12:=pa
  let d:=run Q ω a 21
  have atD : ∀ i < firstTrainedRecordOps.length,Q[a.pc+i]?=firstTrainedRecordOps[i]?.map Assignment.instr :=
    pcA.symm ▸ writer
  obtain ⟨pd,ww,bb,oo,rr,cc,hh,id,od,cd,keepD,wd⟩ :=
    first_trained_record_operands ω a atD regs.width regs.record regs.offset
      ((congrArg BitVec.toNat (keepA 46 (by decide))).trans raw)
      ((congrArg BitVec.toNat (keepA 45 (by decide))).trans bits)
      ((congrArg BitVec.toNat (keepA 75 (by decide))).trans lengthLog)
      ((congrArg BitVec.toNat (keepA 76 (by decide))).trans depth) hashFit
  have regD : CopyRegs d.mem 0 D (hashPrime (hashB σ m)) D 512 g base off ((hashB σ m)/2) 0 := by
    apply regs.frame
    intro j lo hi
    apply keepD
    simp only [Finset.mem_insert,Finset.mem_singleton];omega
  have other (j : ℕ) (safe : j < 20 ∨ 26 < j ∧ j < 60 ∨ 73 < j) : d.mem j=c.mem j := by
    apply (keepD _ ?_).trans (keepA _ (by omega))
    simp only [Finset.mem_insert,Finset.mem_singleton];omega
  have bound : d.written ⊆ c.written∪Finset.range 74 := by
    rw [wd]
    apply Finset.union_subset
    · apply wa.trans (Finset.union_subset_union_right ?_)
      intro i hi
      have q:=(Finset.mem_Icc.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · exact (show ({20,21,22,23,24,26,71,72,73}:Finset ℕ) ⊆ Finset.range 74 by decide).trans Finset.subset_union_right
  have clock : run Q ω c 33=d := run_add Q ω c 12 21
  dsimp only
  rw [clock]
  exact ⟨pd.trans (by rw [pcA]),regD,ww,bb,oo,rr,cc,hh,other,id.trans ia,od.trans oa,cd.trans ca,
    fun s hs => (run_written_mono Q ω c hs).trans (clock.symm ▸ bound)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstRootWriterReady -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

theorem first_root_setup_layout (pre post : Program) :
    FirstRootSetupAt (pre++firstRootSetupCode pre.length++post) pre.length := by
  let addr := firstAddressCode pre.length
  let count := firstCountCode (pre.length+58)
  have lengthA : (pre++addr).length=pre.length+58 := by rw [List.length_append];rfl
  have lengthC : (pre++addr++count).length=pre.length+203 := by rw [List.length_append,lengthA,show count.length=145 from first_count_length _]
  have ha:=first_address_append pre (count++firstRootWriterCode++post)
  have hc:=first_count_append (pre++addr) (firstRootWriterCode++post)
  rw [lengthA] at hc
  have hw:=first_root_writer_layout (pre++addr++count) post
  dsimp only at hw
  rw [lengthC] at hw
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [addr,count,firstRootSetupCode,List.append_assoc] using ha
  · simpa only [addr,count,firstRootSetupCode,List.append_assoc] using hc
  · simpa only [addr,count,firstRootSetupCode,List.append_assoc] using hw.1
  · simpa only [addr,count,firstRootSetupCode,List.append_assoc] using hw.2

attribute [local irreducible] DynBrooks.run

theorem prepare_first_root_writer {Q : Program} {entry w σ m j D g addr used : ℕ}
    (layout : FirstRootSetupAt Q entry) (ω : Tape w) (c : Config w) (pc : c.pc=entry)
    (count : (c.mem 2).toNat=j) (countdown : (c.mem 172).toNat+j=m) (alpha : (c.mem 171).toNat=σ)
    (prime : (c.mem 192).toNat=hashPrime (hashB σ m)) (factor : (c.mem 194).toNat=g)
    (bits : (c.mem 45).toNat=hashB σ m) (raw : (c.mem 46).toNat=levelBits σ m 0)
    (address : (c.mem 202).toNat=addr) (unused : (c.mem 203).toNat=g-used)
    (nonempty : 0 < m+σ) (sizeFit : 4*(m+σ) < 2^w) (countFit : 4*(j+2) < 2^w)
    (constantFit : 544 < 2^w) (arenaFit : 512+68*(8*Nat.clog 2 (m+σ))+1 < 2^w)
    (headerFit : 2*Nat.clog 2 (j+2)+1 < 2^w) (field : (countHeader j).length ≤ w)
    (past : 512 ≤ addr) (free : used ≤ g) (volume : g*addr+used=g*512+D) (roundFit : D < 2^w)
    (hashFit : countHashBits σ m 0 j < 2^w) :
    let base:=512+68*(8*Nat.clog 2 (m+σ))/g+1
    let off:=2*Nat.clog 2 (j+2)+1
    base+1 < 2^w → (∀ i,readBit c.mem base i=false) →
    ∃ t,let d:=run Q ω c t
      d.pc=entry+236 ∧ FirstRootWriterReady c d σ m j D g base off ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ s ≤ t,(run Q ω c s).written ⊆ c.written ∪ (Finset.range 144 ∪ {base,base+1}) := by
  intro base off room fresh
  have high : 512 ≤ base := (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  obtain ⟨u,pa,origin,hardware,heap,offset,logM,logJ,keepA,ia,oa,ka,wa⟩ :=
    first_record_address_from_lock layout.address ω c pc count countdown alpha factor nonempty sizeFit
      countFit constantFit arenaFit headerFit
  let a:=run Q ω c u
  have blankA (i : ℕ) : readBit a.mem base i=false := by
    have ge:=Nat.le_add_right base (i/w)
    rw [readBit,keepA _ (.inr (by omega))]
    exact fresh i
  obtain ⟨v,pb,im,suffix,keepB,shadowB,ib,ob,kb,wb⟩ :=
    first_count_install_saved layout.count ω a pa ((congrArg BitVec.toNat (keepA 2 (by decide))).trans count)
      hardware heap logJ field (by omega) room blankA
  let b:=run Q ω a v
  have atB : b.pc=entry+203 := pb
  have slow (i : ℕ) (small : i<96) : b.mem i=a.mem i := keepB i (Or.inl small) (by omega) (by omega)
  have shigh (i : ℕ) (lo : 144 ≤ i) (hi : i< base) : b.mem i=c.mem i :=
    (keepB i (Or.inr lo) (by omega) (by omega)).trans (keepA _ (Or.inr (by omega)))
  have slot (i : ℕ) (lo : i<60) : b.mem i=c.mem i := (slow i (by omega)).trans (keepA _ (.inl lo))
  let d:=run Q ω b 33
  obtain ⟨pd,regs,ww,aa,oo,rr,cc,hh,keepD,id,od,kd,wd⟩ :=
    first_root_writer_setup ω b (atB.symm ▸ layout.cursor) (atB.symm ▸ layout.writer)
      ((congrArg BitVec.toNat (shigh 192 (by decide) (by omega))).trans prime)
      ((congrArg BitVec.toNat (shigh 194 (by decide) (by omega))).trans factor)
      ((congrArg BitVec.toNat (slot 45 (by decide))).trans bits)
      ((congrArg BitVec.toNat (slot 46 (by decide))).trans raw)
      ((congrArg BitVec.toNat (shigh 202 (by decide) (by omega))).trans address)
      ((congrArg BitVec.toNat (shigh 203 (by decide) (by omega))).trans unused)
      ((congrArg BitVec.toNat (slow 64 (by decide))).trans origin)
      ((congrArg BitVec.toNat (slow 66 (by decide))).trans hardware)
      ((congrArg BitVec.toNat (slow 67 (by decide))).trans heap)
      ((congrArg BitVec.toNat (slow 68 (by decide))).trans offset)
      ((congrArg BitVec.toNat (slow 75 (by decide))).trans logM)
      ((congrArg BitVec.toNat (slow 76 (by decide))).trans logJ)
      past free volume roundFit (by omega) hashFit
  have sameBit (i : ℕ) : readBit d.mem base i=readBit b.mem base i := by
    have ge:=Nat.le_add_right base (i/w)
    unfold readBit;rw [keepD _ (by omega)]
  have ready : FirstRootWriterReady c d σ m j D g base off := by
    have shadow (r : ℕ) (hi : r<48) : d.mem (96+r)=c.mem r :=
      (keepD _ (.inr (by omega))).trans ((shadowB r hi).trans (keepA r (.inl (by omega))))
    refine ⟨regs,ww,aa,oo,rr,cc,hh,?_,fun i hi => (sameBit i).trans (suffix i hi),?_,?_,
      (congrArg BitVec.toNat (shadow 45 (by decide))).trans bits,
      (congrArg BitVec.toNat (shadow 46 (by decide))).trans raw⟩
    · intro tailWidth i hi
      rw [sameBit]
      exact im tailWidth i hi
    · intro i hi
      exact (keepD _ (.inl hi)).trans (slot _ (by omega))
    · intro i lo hi
      exact (keepD _ (by omega)).trans (shigh _ lo hi)
  let R:=Finset.range 144 ∪ {base,base+1}
  have rA : a.written ⊆ c.written ∪ R :=
    (wa u le_rfl).trans (Finset.union_subset_union_right ((Finset.range_mono (by decide : 85 ≤ 144)).trans Finset.subset_union_left))
  have rB : b.written ⊆ c.written ∪ R :=
    (wb v le_rfl).trans (Finset.union_subset rA Finset.subset_union_right)
  have lo : Finset.range 74 ⊆ R := (Finset.range_mono (by decide : 74 ≤ 144)).trans Finset.subset_union_left
  have rD : d.written ⊆ c.written ∪ R :=
    (wd 33 le_rfl).trans (Finset.union_subset rB (lo.trans Finset.subset_union_right))
  have clock : run Q ω c (u+v+33)=d := by simp only [run_add];rfl
  refine ⟨u+v+33,?_⟩
  dsimp only
  rw [clock]
  exact ⟨pd.trans (by rw [atB]),ready,id.trans (ib.trans ia),od.trans (ob.trans oa),kd.trans (kb.trans ka),
    fun s hs=>(run_written_mono Q ω c hs).trans (clock.symm ▸ rD)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.StreamFreshHeap -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem stream_unwritten_zero {w σ : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (P T : List (Fin σ)) {j : ℕ} {c : Config w}
    (state : streamState Q P T ω j = some c) (a : ℕ) (unused : a ∉ c.written) : c.mem a = 0 := by
  induction j generalizing c with
  | zero =>
    obtain ⟨t,rfl⟩ := ((complete_iff Q ω _ _).mp state).2
    exact run_mem_of_unwritten _ _ _ _ a unused
  | succ j ih =>
    rw [streamState] at state
    cases prev : streamState Q P T ω j with
    | none => simp [prev] at state
    | some z =>
      simp only [prev,Option.bind_some] at state
      obtain ⟨t,rfl⟩ := ((complete_iff Q ω _ _).mp state).2
      apply (run_mem_of_unwritten _ _ _ _ a unused).trans
      apply ih prev
      exact fun h => unused (run_written_mono Q ω _ (Nat.zero_le t) h)

end ExactPatternStream.PackedRAM
end

/- Stage.SeedSamplerRoom -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_word_interval (base pairs group w : ℕ) (hw : 0 < w) :
    packedArea base ((pairs/group+1)*w) w = Finset.Icc base (base+pairs/group) := by
  let n := pairs/group+1
  have ceil : (n*w+w-1)/w=n := by
    rw [Nat.add_sub_assoc (by omega : 1 ≤ w),Nat.mul_comm n w,Nat.mul_add_div hw,Nat.div_eq_of_lt (by omega)]
  ext a
  rw [packed_area_interval,Finset.mem_Icc]
  change (base ≤ a ∧ a < base+(n*w+w-1)/w) ↔ _
  rw [ceil]
  dsimp only [n]
  omega

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstAdaptiveFreshRecord -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem first_sampled_record_words {w σ j registers pairs g : ℕ}
    (Q : Program) (ω : ℕ → BitVec w) (P T : List (Fin σ)) {c : Config w}
    (boundary : streamState Q P T ω j=some c) (setup ticks : ℕ) :
    let f := feed c [(streamWords P T).getD j 0]
    let d := run Q ω (run Q ω f setup) ticks
    d.written ⊆ Finset.range registers ∪ packedArea registers ((pairs/g+1)*w) w →
    ∀ a, recordsBaseAfterSeeds registers pairs g ≤ a → d.mem a=0 := by
  intro f d bound a past
  by_cases hw : 0 < w
  · have unused : a ∉ d.written := by
      intro h
      have region := bound h
      rw [seed_word_interval registers pairs g w hw] at region
      rcases Finset.mem_union.mp region with low|seed
      · have first : registers ≤ recordsBaseAfterSeeds registers pairs g :=
          (Nat.le_add_right registers (pairs/g)).trans (Nat.le_succ _)
        exact (Nat.not_lt_of_ge (first.trans past)) (Finset.mem_range.mp low)
      · have := (Finset.mem_Icc.mp seed).2
        unfold recordsBaseAfterSeeds at past
        omega
    have join : run Q ω f (setup+ticks)=d := run_add Q ω f setup ticks
    have notWritten : a ∉ (run Q ω f (setup+ticks)).written := join.symm ▸ unused
    rw [←join]
    apply (run_mem_of_unwritten Q ω f (setup+ticks) a notWritten).trans
    apply stream_unwritten_zero Q ω P T boundary a
    exact fun h => notWritten (run_written_mono Q ω f (Nat.zero_le (setup+ticks)) h)
  · obtain rfl : w=0 := by omega
    exact Subsingleton.elim _ _

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstRootWriterFromStream -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof OnlineReport

attribute [local irreducible] DynBrooks.run

theorem prepare_first_stream_record {Q : Program} {entry w σ k j D g addr used : ℕ}
    (layout : FirstRootSetupAt Q entry) (ω : Tape w) (P T : List (Fin σ)) {s : Config w}
    (trigger : streamState Q P T ω j=some s) (setup ticks : ℕ) (head u v : Label)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : 3≤ T.length) (hs : 1≤ σ)
    (alphabet : σ≤ T.length^k) (live : j < P.length) (wide : (2048*(k+1))*ell T.length≤ w) :
    let m:=P.length
    let f:=feed s [(streamWords P T).getD j 0]
    let start:=run Q ω f setup
    let c:=run Q ω start ticks
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
    let off:=(countHeader j).length
    c.pc=entry → trainingProbeRep (packedLabelWord w σ m 0) c (.fixed head u j v) →
    (c.mem 172).toNat=m-j → (c.mem 171).toNat=σ →
    (c.mem 192).toNat=hashPrime (hashB σ m) → (c.mem 194).toNat=g →
    (c.mem 45).toNat=hashB σ m → (c.mem 46).toNat=levelBits σ m 0 →
    (c.mem 202).toNat=addr → (c.mem 203).toNat=g-used →
    512≤ addr → used≤ g → g*addr+used=g*512+D →
    (c.written ⊆ Finset.range 512∪packedArea 512 ((68*bigL σ m/g+1)*w) w) →
    off≤ w → base+1 < 2^w → D < 2^w → countHashBits σ m 0 j < 2^w →
    ∃ z,let d:=run Q ω f (setup+ticks+z)
      d.pc=entry+236 ∧ FirstRootWriterReady c d σ m j D g base off ∧
      trainingProbeRep (packedLabelWord w σ m 0) d (.fixed head u j v) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ r≤ setup+ticks+z,(run Q ω f r).written ⊆
        (Finset.range 512 ∪ packedArea 512 ((68*bigL σ m/g+1)*w) w) ∪ {base,base+1} := by
  intro m f start c base off pc probe remaining alpha prime factor bits raw address unused
    past free vol written field room roundFit hashFit
  obtain ⟨_,cst,nonempty,sizeFit,countFit,arenaFit,headFit⟩ :=
    first_record_address_bounds hm mn hn hs alphabet live.le wide
  have reg : (c.mem 2).toNat=j := by
    rw [probe.2.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have empty (i : ℕ) : readBit c.mem base i=false := by
    have clear:=first_sampled_record_words Q ω P T trigger setup ticks written (base+i/w)
      (show recordsBaseAfterSeeds 512 (68*bigL σ m) g≤ base+i/w from Nat.le_add_right _ _)
    change c.mem (base+i/w)=0 at clear
    simp [readBit,clear]
  obtain ⟨z,pcZ,ready,inp,out,coin,charge⟩ :=
    prepare_first_root_writer layout ω c pc reg (by rw [remaining];dsimp [m];omega) alpha prime
      factor bits raw address unused (by omega) sizeFit countFit cst arenaFit headFit field past
      free vol roundFit hashFit room empty
  let d:=run Q ω c z
  have offE : off=2*Nat.clog 2 (j+2)+1 := countHeader_len _
  have pr : FirstRootWriterReady c d σ m j D g base off := by rw [offE];exact ready
  have lock : trainingProbeRep (packedLabelWord w σ m 0) d (.fixed head u j v) := by
    exact ⟨(pr.learner 6 (by decide)).trans probe.1,(pr.learner 3 (by decide)).trans probe.2.1,
      (pr.learner 1 (by decide)).trans probe.2.2.1,(pr.learner 2 (by decide)).trans probe.2.2.2.1,
      (pr.learner 0 (by decide)).trans probe.2.2.2.2⟩
  have clock : run Q ω f (setup+ticks+z)=d := by simp only [run_add];rfl
  let R:=Finset.range 512∪packedArea 512 ((68*bigL σ m/g+1)*w) w
  have into : Finset.range 144 ⊆ R := (Finset.range_mono (by decide : 144≤512)).trans Finset.subset_union_left
  have safe : d.written ⊆ R ∪ {base,base+1} := by
    apply (charge z le_rfl).trans
    exact Finset.union_subset (written.trans Finset.subset_union_left)
      (Finset.union_subset_union_left into)
  refine ⟨z,?_⟩
  dsimp only
  rw [clock]
  exact ⟨pcZ,pr,lock,inp,out,coin,fun r hr=>(run_written_mono Q ω f hr).trans (clock.symm ▸ safe)⟩

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.CanonicalFirstTrigger -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92CanonicalFirstTrigger_root_of_run (F : GroupHash) (fuel : ℕ) (P T : List ParseTree) (AP AT : List Bool)
    (u v : Label) (j : ℕ) (nontrivial : (labels P).length ≠ 1) (hd : (labels P).getD 1 default=u)
    (run : runLength (labels P) u=j) (short : j ≠ (labels P).length-1)
    (atStop : (labels P).getD (j+1) default=v) :
    let B := buildFrom F (fuel+1) 0 1 P AP T AT [] [] [] []
    let L := lvl B 0
    0 < topIndex B ∧ L.u=u ∧ L.c=j ∧ L.v=v ∧ L.g=j+2 := by
  dsimp only
  rw [buildFrom]
  dsimp only
  rw [if_neg nontrivial,hd,run,if_neg short,atStop]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [topIndex,List.length_cons,Nat.add_sub_cancel]
  apply List.length_pos_iff.mpr
  apply ResidualProof.buildFrom_ne_nil

theorem canonical_first_trigger {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (positive : 0 < j) (live : j < P.length)
    (head : Fin σ) (same : ∀ i (h : i < j), P[i]'(h.trans live)=head) (different : P[j]≠head) :
    let B := seededBuild P T seed
    let L := lvl B 0
    0 < topIndex B ∧ L.u=.raw head.val ∧ L.c=j ∧ L.v=.raw P[j].val ∧ L.g=j+2 := by
  let f := fun x : Fin σ => Label.raw x.val
  let S := ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true)
  have ls : labels S = .guard :: P.map f := by
    simp [S,labels,ParseTree.label,rawStr,List.map_map,Function.comp_def,f]
  have len : (labels S).length=P.length+1 := by simp [ls]
  have rawAt (i : ℕ) (hi : i < P.length) : (labels S).getD (i+1) default=f P[i] := by
    simp [ls,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have leading : P.take j=List.replicate j head := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left live.le]
    · intro i hi hi'
      rw [List.getElem_take,List.getElem_replicate]
      exact same i (by simpa [Nat.min_eq_left live.le] using hi)
  have splitAt : P = List.replicate j head ++ P[j] :: P.drop (j+1) := by
    conv_lhs => rw [←List.take_append_drop j P]
    rw [leading,List.drop_eq_getElem_cons live]
  have diff : f P[j] ≠ f head := fun eq => different (Fin.ext (Label.raw.inj eq))
  have run : runLength (labels S) (f head)=j := by
    simp only [runLength,ls,List.drop_succ_cons,List.drop_zero]
    conv_lhs => arg 1; arg 2; rw [splitAt]
    rw [List.map_append,List.map_replicate,List.map_cons,List.takeWhile_append_of_pos]
    · simp [diff]
    · intro a ha; obtain rfl := List.eq_of_mem_replicate ha; simp
  apply lemma92CanonicalFirstTrigger_root_of_run (seededF seed) ((rawStr P).length+1) S _ _ _ (f head) (f P[j]) j
  · omega
  · simpa only [same 0 positive] using rawAt 0 (positive.trans live)
  · exact run
  · omega
  · exact rawAt j live

end ExactPatternStream.ImplementationProof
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

theorem first_record_bounds (k : ℕ) : ∃ C : ℕ, ∀ {σ w : ℕ}
    (P T : List (Fin σ)) (s : Seeds σ P.length),
    1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
    C*ell T.length ≤ w → ∀ j, j< P.length →
    let B := seededBuild P T s
    0 < topIndex B → (lvl B 0).c=j →
    FirstRecordBounds w σ P.length T.length j (hashRounds (hashInputWidth σ P.length B 0) (hashB σ P.length)) := by
  obtain ⟨A,offsets⟩ := count_records_offsets_fit k
  let M := max A (2048*(k+1))
  refine ⟨M+2,?_⟩
  intro σ w P T s hm mn hn alphabet wide j live B nonterminal count
  let u := M*ell T.length
  have epos : 1 ≤ ell T.length := MainProof.ell_pos _
  have headerWidth : (2048*(k+1))*ell T.length ≤ u :=
    Nat.mul_le_mul_right _ (le_max_right ..)
  have uWide : u+2 ≤ w := by
    change (M+2)*ell T.length ≤ w at wide
    rw [Nat.add_mul] at wide
    dsimp only [u]; omega
  have spare : 4*(2^u) ≤ 2^w := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) uWide
    rw [pow_add] at h
    omega
  have hσ : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have old := offsets P T s hn hm mn alphabet 1 nonterminal
  simp only [Finset.sum_range_one] at old
  change (countHeader (lvl B 0).c).length+countPayloadBits σ P.length T.length 0 (lvl B 0).c < _ at old
  rw [count] at old
  have footprint := old.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_right (ell T.length) (le_max_left A (2048*(k+1)))))
  change (countHeader j).length+countPayloadBits σ P.length T.length 0 j < 2^u at footprint
  have metadata := train_record_width (k:=k) (w:=w) 0 mn alphabet (by omega : j≤ P.length+1)
    ((Nat.mul_le_mul_right (ell T.length) (by omega : 1024*(k+1) ≤ 2048*(k+1))).trans (headerWidth.trans (by omega)))
  have roundBound := retained_rounds_le P T s hm (j:=1) nonterminal
  simp only [Finset.sum_range_one] at roundBound
  change hashRounds (hashInputWidth σ P.length B 0) (hashB σ P.length) ≤ 68*bigL σ P.length at roundBound
  obtain ⟨_,_,_,_,_,reserve,_⟩ := first_record_address_bounds hm mn hn hσ alphabet live.le headerWidth
  change 512+68*bigL σ P.length+1 < 2^u at reserve
  have hashEnd : (countHeader j).length+2*countHashBits σ P.length 0 j < 2^u := by
    dsimp only [countPayloadBits] at footprint
    omega
  have seed := counted_seed_bits_fit hσ hm B 0
  dsimp only at seed
  rw [count] at seed
  refine ⟨?_,metadata,roundBound,?_,seed,?_,?_⟩
  · rw [countHeader_len]; omega
  · omega
  · omega
  · intro g
    have qle := Nat.div_le_self (68*bigL σ P.length) g
    have off := Nat.div_le_self ((countHeader j).length+2*countHashBits σ P.length 0 j) w
    unfold recordsBaseAfterSeeds
    omega

theorem first_record_charge (k cw : ℕ) : ∃ K : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ))
    (s : Seeds σ P.length), 1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    let m := P.length
    let n := T.length
    let w := cw*ell n
    let B := seededBuild P T s
    let g := w/(2*hashQ (hashB σ m))
    let pairs := 68*bigL σ m
    let base := recordsBaseAfterSeeds 512 pairs g
    let bits := (countHeader (lvl B 0).c).length+countPayloadBits σ m n 0 (lvl B 0).c
    0< topIndex B → ∀ c : Config w,
      c.written ⊆ (Finset.range 512 ∪ packedArea 512 ((pairs/g+1)*w) w) ∪ guardedRecordArea base bits w →
      (spaceBits w c:ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨S, reserve⟩ := seed_reservation_rate k cw
  obtain ⟨E, records⟩ := count_records_rate k
  obtain ⟨H, word⟩ := MainProof.one_word_cost
  refine ⟨S+E+516*cw*H,?_⟩
  intro σ P T s hm mn hn alphabet m n w B g pairs base bits live c inside
  have hσ : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have hs := reserve n m σ hn hm mn hσ alphabet
  have hr := records P T s hn hm mn alphabet 1 live
  simp only [Finset.sum_range_one] at hr
  change (bits:ℝ) ≤ _ at hr
  have hw := mul_le_mul_of_nonneg_left (word n hn) (Nat.cast_nonneg (516*cw))
  have hc := guarded_arena_charge (c:=c) inside
  change spaceBits w c ≤ (pairs/g+1)*w+bits+516*w at hc
  calc
    _ ≤ (((pairs/g+1)*w+bits+516*w : ℕ):ℝ) := by exact_mod_cast hc
    _ ≤ _ := by
      change (((pairs/g+1)*w:ℕ):ℝ) ≤ _ at hs
      dsimp only [w,n] at hs hr hw ⊢
      push_cast at hs hr hw ⊢
      linarith only [hs,hr,hw]

end ExactPatternStream.ImplementationProof.SeedRow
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

theorem first_adaptive_continuation_at (finish : ℕ) (post : Program) (i : ℕ) :
    (firstAdaptiveProgram finish post)[511 + i]? = post[i]? := by
  have placed : firstAdaptiveProgram finish post = firstAdaptiveProgram finish [] ++ post := by
    simp only [firstAdaptiveProgram, List.append_nil]
  have reachable : (firstAdaptiveProgram finish []).length ≤ 511+i := by
    rw [first_adaptive_continuation_length]
    omega
  rw [placed, List.getElem?_append_right reachable, first_adaptive_continuation_length] <;> simp

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordCode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport

theorem first_record_code_layout (pre post : Program) :
    let Q := pre++firstRecordCode pre.length++post
    let e := pre.length
    FirstRootSetupAt Q e ∧
    (∀ j<18, Q[e+236+j]?=(copyBank 0 256 18)[j]?.map Assignment.instr) ∧
    (∀ j<58, Q[e+254+j]?=trainLockedCode[j]?) ∧
    AtBoundary Q localCopyCode (e+312) 75 := by
  intro Q e
  let setup := firstRootSetupCode e
  let init := initializeTrainedCode (e+254)
  have ls : setup.length=236 := by
    simp only [setup,firstRootSetupCode,List.length_append,first_count_length]
    rfl
  have lb : firstRecordSave.length=18 := by simp only [firstRecordSave,List.length_map,copyBank_length]
  have atSave : (pre++setup).length=e+236 := by simp only [List.length_append,ls,e]
  have atInit : (pre++setup++firstRecordSave).length=e+254 := by rw [List.length_append,atSave,lb]
  have si := first_root_setup_layout pre (firstRecordSave++init++post)
  have ii := initialize_trained_layout (pre++setup++firstRecordSave) post
  dsimp only at ii
  rw [atInit] at ii
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Q,firstRecordCode,setup,init,e,List.append_assoc] using si
  · intro j hj
    have atJ := inline_append (pre++setup) firstRecordSave (init++post) j (lb ▸ hj)
    rw [atSave] at atJ
    simpa only [Q,firstRecordCode,setup,init,e,firstRecordSave,List.append_assoc,List.getElem?_map] using atJ
  · simpa only [Q,firstRecordCode,setup,init,e,List.append_assoc] using ii.1
  · simpa only [Q,firstRecordCode,setup,init,e,List.append_assoc] using ii.2

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_record_append (finish : ℕ) (post : Program) :
    let Q := firstPublicRecordProgram finish post
    FirstRootSetupAt Q 511 ∧
    (∀ j<18,Q[747+j]?=(copyBank 0 256 18)[j]?.map Assignment.instr) ∧
    (∀ j<58,Q[765+j]?=trainLockedCode[j]?) ∧
    AtBoundary Q localCopyCode 823 75 := by
  let pre := firstAdaptiveProgram finish []
  have length : pre.length=511 := first_adaptive_continuation_length finish
  have sites := first_record_code_layout pre post
  dsimp only at sites
  rw [length] at sites
  simpa only [firstPublicRecordProgram,pre,firstAdaptiveProgram,List.append_nil,List.append_assoc] using sites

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

theorem first_record_return (finish : ℕ) (post : Program) (i : ℕ) :
    (firstPublicRecordProgram finish post)[898+i]?=post[i]? := by
  have size := first_record_code_length
  have target := first_adaptive_continuation_at finish (firstRecordCode 511++post) (387+i)
  rw [List.getElem?_append_right (by rw [size]; omega),size] at target
  rw [show 511+(387+i)=898+i by omega] at target
  simpa only [firstPublicRecordProgram,Nat.add_sub_cancel_left] using target

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport

private theorem lemma92FirstRecordInstall_first_writer_cells {w base off h q D bits : ℕ}
    (hw : 0< w) (offset : off+2*h ≤ bits) (seed : q*(2*D) ≤ h) :
    insert 25 (putFieldCells base (off+2*h) w) ∪ copyCells base off q D w ⊆
      Finset.range 512 ∪ guardedRecordArea base bits w := by
  have word := record_guard_write (base:=base) hw offset
  have endIn := (record_guard_write (base:=base) hw (by omega : off+q*(2*D) ≤ bits)).2
  have small {i : ℕ} (hi : i<512) : i∈Finset.range 512 ∪ guardedRecordArea base bits w :=
    Finset.mem_union_left _ (Finset.mem_range.mpr hi)
  intro i hi
  simp only [putFieldCells,copyCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Icc,Finset.mem_range] at hi
  rcases hi with (rfl|lt|rfl|rfl)|(lt|⟨lo,up⟩)
  · exact small (by decide)
  · exact small (by omega)
  · exact Finset.mem_union_right _ word.1
  · exact Finset.mem_union_right _ word.2
  · exact small (by omega)
  · exact Finset.mem_union_right _ (packed_area_interval.mpr
      ⟨(Nat.le_add_right ..).trans lo,up.trans_lt (packed_area_interval.mp endIn).2⟩)

attribute [local irreducible] DynBrooks.run

theorem install_first_record {Q : Program} {w σ m n j L base g entry : ℕ}
    [NeZero (hashPrime (hashB σ m))] (ω : Tape w) (c a : Config w)
    (u v : Label) (seed : HSeed L (hashB σ m)) (s : Packed)
    (goodU : Coded σ m 0 u) (goodV : Coded σ m 0 v) :
    let D := hashRounds L (hashB σ m)
    let h := countHashBits σ m 0 j
    let q := hashQ (hashB σ m)
    let p := hashPrime (hashB σ m)
    let off := (countHeader j).length
    let bits := off+countPayloadBits σ m n 0 j
    let seedArea := Finset.range 512 ∪ packedArea 512 ((68*bigL σ m/g+1)*w) w
    let arena := seedArea ∪ guardedRecordArea base bits w
    a.pc=entry →
    (∀ i<18,Q[entry+i]?=(copyBank 0 256 18)[i]?.map Assignment.instr) →
    (∀ i<58,Q[entry+18+i]?=trainLockedCode[i]?) →
    AtBoundary Q localCopyCode (entry+76) 75 →
    FirstRootWriterReady c a σ m j D g base off →
    trainingProbeRep (packedLabelWord w σ m 0) a (.fixed .guard u j v) →
    (c.mem 14).toNat=0 → (c.mem 171).toNat=σ →
    FirstRecordBounds w σ m n j D → base=recordsBaseAfterSeeds 512 (68*bigL σ m) g →
    s.addr=512 → s.used=0 → s.value=0 → 0< w → 0< g → 2*g<2^w →
    p*p<2^w → 2*q ≤ w → p ≤ 2^q →
    (let all := (List.ofFn seed).foldl (fun st xy=> st.push g (p*p) (digit xy)) s
     ∀ z,512 ≤ z → z< base → (c.mem z).toNat=all.mem z) →
    a.written⊆arena →
    ∃ t, let d := run Q ω a t
      d.pc=entry+151 ∧ d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      HeaderImage d base 0 (countHeader j ++ firstRecordPayload (w:=w) n j seed u v) ∧
      (∀ z,bits ≤ z → readBit d.mem base z=false) ∧
      (∀ i,i<18 → d.mem (256+i)=c.mem i) ∧
      (∀ i,144 ≤ i → i<256 → d.mem i=c.mem i) ∧
      (∀ i,512 ≤ i → i< base → d.mem i=c.mem i) ∧
      (d.mem 141).toNat=hashB σ m ∧ (d.mem 142).toNat=levelBits σ m 0 ∧
      ∀ r ≤ t,(run Q ω a r).written⊆arena := by
  intro D h q p off bits seedArea arena pc save metadataSite copy ready probe root alpha bounds
    baseEq src used value hw gp gfit pfit qfit pwidth sample prior
  have high : 512 ≤ base := by
    rw [baseEq]
    exact (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  let b := run Q ω a 18
  obtain ⟨pb,bank,same,ib,ob,cb,_⟩ := copy_register_bank (src:=0) (dst:=256) (n:=18)
    ω a (.inl (by decide)) (pc.symm ▸ save)
  have pb' : b.pc=entry+18 := pb.trans (congrArg (·+18) pc)
  have low (r : ℕ) (hr : r<256) : b.mem r=a.mem r := same r (.inl hr)
  have heap (r : ℕ) (hr : 512 ≤ r) : b.mem r=a.mem r := same r (.inr (by omega))
  have rep : trainingProbeRep (packedLabelWord w σ m 0) b (.fixed .guard u j v) :=
    ⟨(low 6 (by decide)).trans probe.1,(low 3 (by decide)).trans probe.2.1,
     (low 1 (by decide)).trans probe.2.2.1,(low 2 (by decide)).trans probe.2.2.2.1,
     (low 0 (by decide)).trans probe.2.2.2.2⟩
  let tail := (Nat.clog 2 (j+2)+1)*slotBits (kCnt σ m) n+3
  let F := 2*levelBits σ m 0+3*Nat.clog 2 (j+2)+1
  have exactSize : bits=off+(h+h+F+(tail+2)) := by
    have d : Nat.clog 2 (2*(j+2))=Nat.clog 2 (j+2)+1 := by
      rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*(j+2))]
      rw [show (2*(j+2)+2-1)/2=j+2 by omega]
    dsimp only [bits,countPayloadBits,h,F,tail]; rw [d]; omega
  have empty (n' : ℕ) : HeaderImage b base 0 (countHeader j ++ List.replicate n' false) := by
    intro z hz
    rw [readBit,heap _ (high.trans (Nat.le_add_right ..))]
    exact ready.blank _ z hz
  have copyB := ready.copy.frame (n:=b.mem) (fun z _ hz => low z (by omega))
  have rootB := (congrArg BitVec.toNat ((low 14 (by decide)).trans (ready.learner 14 (by decide)))).trans root
  have sigmaB := (congrArg BitVec.toNat ((low 171 (by decide)).trans
    (ready.retained 171 (by decide) (by omega)))).trans alpha
  have readSrc (z : ℕ) (lo : s.addr ≤ z) (hi : z< base) :
      (b.mem z).toNat=((List.ofFn seed).foldl (fun st xy=> st.push g (p*p) (digit xy)) s).mem z := by
    rw [src] at lo
    rw [heap _ lo,ready.retained _ (by omega) hi]
    exact sample z lo hi
  have srcCap (r : Fin D) : s.addr+(0+r.val)/g < base := by
    have le := Nat.div_le_div_right (c:=g) (r.isLt.le.trans bounds.rounds)
    rw [src,baseEq,Nat.zero_add]
    exact Nat.lt_succ_of_le (Nat.add_le_add_left le 512)
  have ptr := bounds.bitEnd
  have endFit := bounds.wordEnd g
  rw [←baseEq] at endFit
  have pBound : off+q*(2*D) ≤ off+2*h := by have z := bounds.seedBits; change q*(2*D) ≤ h at z; omega
  have addrBound := Nat.add_le_add_left (Nat.div_le_div_right (c:=w) pBound) base
  have cap : base+(off+q*(2*D))/w+1<2^w := (Nat.succ_le_succ addrBound).trans_lt endFit
  have smallval (r : ℕ) (lr : r<256) := congrArg BitVec.toNat (low r lr)
  have copySite : AtBoundary Q localCopyCode (b.pc+58) 75 := by rw [pb']; exact copy
  have metaSite : ∀ z<58, Q[b.pc+z]?=trainLockedCode[z]? := pb'.symm ▸ metadataSite
  have op := initialize_trained_record (tailWidth:=tail+2) (h:=h) ω b .guard u v (countHeader j) s seed [] []
    rep goodU goodV metaSite copySite (empty _) ((smallval 20 (by decide)).trans ready.hardware)
    ((smallval 21 (by decide)).trans ready.record) ((smallval 22 (by decide)).trans ready.payload)
    ((smallval 23 (by decide)).trans ready.raw) ((smallval 24 (by decide)).trans ready.countWidth)
    ((smallval 26 (by decide)).trans ready.capacity) rootB sigmaB bounds.metadata
    ptr endFit (by simpa [src] using copyB) used value (by omega) (by simpa using srcCap)
    gp gfit pfit bounds.twice (pBound.trans_lt ptr) qfit pwidth bounds.seedBits (by omega) cap
    (by simpa only [List.nil_append,List.append_nil] using readSrc)
  obtain ⟨t,exit,finIn,finOut,finCoin,image,exterior,keepSeeds,frame,writes⟩ := op
  let d := run Q ω b t
  have outside (i : ℕ) (lo : 71 ≤ i) (hi : i< base) :
      i ∉ insert 25 (putFieldCells base (off+2*h) w) ∪ copyCells base off q D w := by
    have aa := Nat.le_add_right base ((off+2*h)/w)
    have bb := Nat.le_add_right base (off/w)
    simp only [putFieldCells,copyCells,Finset.mem_union,Finset.mem_insert,Finset.mem_range,
      Finset.mem_singleton,Finset.mem_Icc]; omega
  have keep (i : ℕ) (hi : i<18) : d.mem (256+i)=c.mem i :=
    (frame _ (outside _ (by omega) (by omega))).trans
      ((by simpa only [Nat.zero_add] using bank i hi : b.mem (256+i)=a.mem i).trans (ready.learner i (by omega)))
  have params (i : ℕ) (lo : 144 ≤ i) (hi : i<256) : d.mem i=c.mem i :=
    (frame _ (outside _ (by omega) (by omega))).trans ((low i hi).trans (ready.retained _ lo (by omega)))
  have cacheEq (i : ℕ) (lo : 71 ≤ i) (hi : i<256) : d.mem i=a.mem i :=
    (frame _ (outside _ lo (by omega))).trans (low i hi)
  have small : Finset.range 512 ⊆ arena :=
    (show Finset.range 512 ⊆ seedArea from Finset.subset_union_left).trans Finset.subset_union_left
  have bankSite : ∀ i<(copyBank 0 256 18).length,
      Q[a.pc+i]?=(copyBank 0 256 18)[i]?.map Assignment.instr := by
    intro i hi
    rw [pc]
    exact save i (by simpa only [copyBank_length] using hi)
  obtain ⟨_,_,_,_,_,bankWrites⟩ := reg_circuit Q ω (copyBank 0 256 18) a bankSite
  change b.written=a.written∪regCells (copyBank 0 256 18) at bankWrites
  have bankRange : regCells (copyBank 0 256 18) ⊆ Finset.range 512 := by
    intro i hi
    have range := (copyBank_cells 0 256 18 i).mp hi
    exact Finset.mem_range.mpr (by omega)
  have wb' : b.written ⊆ arena := by
    rw [bankWrites]
    exact Finset.union_subset prior (bankRange.trans small)
  have within := lemma92FirstRecordInstall_first_writer_cells (base:=base) (q:=q) (D:=D) hw
    (show off+2*h ≤ bits by rw [exactSize]; omega) bounds.seedBits
  have wd : d.written ⊆ arena := (writes t le_rfl).trans
    (Finset.union_subset wb' (within.trans (Finset.union_subset small Finset.subset_union_right)))
  have atClock : run Q ω a (18+t)=d := run_add ..
  refine ⟨18+t,?_⟩
  dsimp only
  rw [atClock]
  refine ⟨exit.trans (by rw [pb']),finIn.trans ib,finOut.trans ob,finCoin.trans cb,?_,?_,keep,params,?_,
    (congrArg BitVec.toNat (cacheEq 141 (by decide) (by decide))).trans ready.savedHashWidth,
    (congrArg BitVec.toNat (cacheEq 142 (by decide) (by decide))).trans ready.savedLabelWidth,
    fun r hr=>(run_written_mono Q ω a hr).trans (atClock.symm ▸ wd)⟩
  · simpa only [firstRecordPayload,learned_callback_image_eq,List.append_assoc,tail] using image
  · intro z hz
    have far : off+2*h+F ≤ z := by rw [exactSize] at hz; omega
    rw [exterior z (.inr far),readBit,heap _ (high.trans (Nat.le_add_right ..))]
    exact ready.suffix z (by change off ≤ z; omega)
  · intro z hz hz'
    exact (keepSeeds z (src.symm ▸ hz) hz').trans ((heap z hz).trans (ready.retained z (by omega) hz'))

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.FirstPublicRecordComplete -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

attribute [local irreducible] DynBrooks.run

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in

theorem first_public_record_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth ≤ cw ∧ FirstPublicRecordAt k cw K := by
  obtain ⟨A,sample⟩ := first_adaptive_promotion_header k
  obtain ⟨W,fieldFits⟩ := first_record_bounds k
  let cw := max A (max (max W minWidth) (2048*(k+1)))
  obtain ⟨K,charge⟩ := first_record_charge k cw
  refine ⟨cw,K,(le_max_right W minWidth).trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro σ P T finish post hm mn twice hn alphabet m n w pr g base Q head
  let p := hashPrime (hashB σ m)
  let continuation := firstRecordCode 511 ++ post
  have wA : A*ell n ≤ w := Nat.mul_le_mul_right _ (le_max_left ..)
  have wW : W*ell n ≤ w := Nat.mul_le_mul_right _ ((le_max_left W minWidth).trans ((le_max_left ..).trans (le_max_right ..)))
  have wide : (2048*(k+1))*ell n ≤ w := Nat.mul_le_mul_right _ ((le_max_right ..).trans (le_max_right ..))
  have hσ : 1 ≤ σ := (Nat.zero_le _).trans_lt head.isLt
  obtain ⟨_,_,_,_,_,_,hw,_,_,qfit,gp,gfit,pfit,_⟩ := parameter_bounds hm mn hn hσ alphabet
    ((Nat.mul_le_mul_right (ell n) (by omega : 8*(64*(k+2)+2) ≤ 2048*(k+1))).trans wide)
  have big := Nat.clog_pos (by decide : 1<2) (by dsimp only [m];omega : 1< m+σ)
  have ll : 1 < bigL σ m := by unfold bigL;omega
  have lb := Nat.clog_pos (by decide : 1<2) ll
  have ordinary : 4≤ hashB σ m := by unfold hashB;omega
  have pWidth := (prime_interval (hashB σ m) ordinary).2
  obtain ⟨hf,rf,law,good⟩ := sample P T finish continuation hm mn twice hn alphabet wA
  let Φ := fun ω => ((filledSeedDraw σ m pr w hf rf).run ω).1
  refine ⟨Φ,⟨hf,rf,rfl⟩,law,?_⟩
  filter_upwards [good] with ω ok
  intro nonconstant j seed B L row u v bits
  obtain ⟨live,pos,different,same,_⟩ := canonical_first_change P hm nonconstant
  obtain ⟨nonterminal,uEq,cj,vEq,_⟩ := canonical_first_trigger P T seed j pos live head same different
  change u=.raw head.val at uEq
  change v=.raw P[j].val at vEq
  obtain ⟨kR,readR,go⟩ := ok
  obtain ⟨c,setup,ticks,kRow,vRow,atC,_,exit,consumed,silent,readRow,coinRow,probe,residual,header,
    remain,alpha,textLen,bw,rw',prime,rowLength,group,addr,free,active,heap,past,unused,activeFits,volume,sampled⟩ :=
    go j pos live same different
  let f := feed c [(streamWords P T).getD j 0]
  change streamState Q P T ω j=some c at atC
  let start := run Q ω f setup
  let d := run Q ω start ticks
  let initial : Packed := ⟨512,0,0,fun i=>((run Q ω start 18).mem i).toNat⟩
  let next := (List.ofFn row).foldl (fun st xy => st.push g (p*p) (digit xy)) initial
  change d.coinPos=kR+kRow at coinRow
  change (d.mem 202).toNat=next.addr at addr
  change (d.mem 203).toNat=g-next.used at free
  change (d.mem 205).toNat=next.value at active
  change next.used< g at unused
  change next.value<(p*p)^next.used at activeFits
  change g*next.addr+next.used=g*512+hashRounds L (hashB σ m) at volume
  have fits : FirstRecordBounds w σ m n j (hashRounds L (hashB σ m)) := fieldFits P T seed hm mn hn alphabet wW j live nonterminal cj
  have baseFit : base+1<2^w :=
    (Nat.succ_le_succ (Nat.le_add_right base _)).trans_lt (fits.wordEnd g)
  have belowTwice (x cap : ℕ) (h : 2*x< cap) : x< cap := by omega
  have belowEnd (x off cap : ℕ) (h : off+2*x< cap) : x< cap := by omega
  have diffCount := belowTwice (hashRounds L (hashB σ m)) _ fits.twice
  have hashFit := belowEnd (countHashBits σ m 0 j) _ _ fits.bitEnd
  have footprint := sampled (setup+ticks) le_rfl
  change (run Q ω f (setup+ticks)).written ⊆ Finset.range 512 ∪
    packedArea 512 ((68*bigL σ m/g+1)*w) w at footprint
  rw [run_add] at footprint
  obtain ⟨layout,save,metadataSite,copy⟩ := first_record_append finish post
  obtain ⟨t,atWriter,ready,locked,inp,out,coins,charged⟩ :=
    prepare_first_stream_record layout ω P T atC setup ticks .guard (.raw head.val) (.raw P[j].val)
      hm mn hn hσ alphabet live wide exit probe remain alpha prime group bw rw' addr free
      past unused.le volume footprint fits.header baseFit diffCount hashFit
  let a := run Q ω f (setup+ticks+t)
  change a.pc=747 at atWriter
  let seedArea := Finset.range 512 ∪ packedArea 512 ((68*bigL σ m/g+1)*w) w
  let arena := seedArea ∪ guardedRecordArea base bits w
  have rate (cfg : Config w) (inside : cfg.written ⊆ arena) :
      (spaceBits w cfg : ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
    have hr := charge P T seed hm mn hn alphabet nonterminal cfg
    change (cfg.written ⊆ seedArea ∪ guardedRecordArea base
      ((countHeader (lvl B 0).c).length+countPayloadBits σ m n 0 (lvl B 0).c) w) → _ at hr
    rw [cj] at hr
    exact hr inside
  have guards := record_guard_write (base:=base) hw (Nat.zero_le bits)
  have aw : a.written⊆arena := by
    apply (charged _ le_rfl).trans
    apply Finset.union_subset_union_right
    simpa only [Nat.zero_div,Nat.add_zero,Finset.insert_subset_iff,Finset.singleton_subset_iff] using guards
  obtain ⟨t',atEnd,inE,outE,coinsE,image,clean,kept,params,keptSeeds,hWidth,lWidth,space⟩ :=
    install_first_record (n:=n) ω d a (.raw head.val) (.raw P[j].val) row initial
      (.raw head.isLt) (.raw P[j].isLt) atWriter save metadataSite copy ready locked
      (show (d.mem 14).toNat=0 from congrArg BitVec.toNat (show d.mem 14=0 from header.root)) alpha fits rfl rfl rfl rfl hw gp gfit pfit qfit.le pWidth
      (fun z lo _=> heap z (by omega)) aw
  let total := setup+ticks+t+t'
  have clock : run Q ω f total=run Q ω a t' := run_add ..
  let z := run Q ω a t'
  have endPC : z.pc=898 := atEnd
  have empty : z.input=[] := inE.trans (inp.trans consumed)
  have num (i : ℕ) (lo : 144 ≤ i) (hi : i<256) := congrArg BitVec.toNat (params i lo hi)
  have az := (num 202 (by decide) (by decide)).trans addr
  have fr := (num 203 (by decide) (by decide)).trans free
  have ac := (num 205 (by decide) (by decide)).trans active
  have usedEq : g-(g-next.used)=next.used := by omega
  have stored : FirstPromotionStorage P T seed z := by
    constructor
    · apply root_heap_image P T seed z j cj
      · rw [show (lvl B 0).u=_ from uEq,show (lvl B 0).v=_ from vEq]
        exact image
      · exact clean
    · refine ⟨initial.mem,⟨?_,?_,?_,?_⟩,(num 170 (by decide) (by decide)).trans textLen⟩
      · exact az
      · exact fr
      · exact ac
      · intro r lo hi
        exact (congrArg BitVec.toNat (keptSeeds r lo hi)).trans (heap r (by omega))
  have chargeFinal := space t' le_rfl
  refine ⟨c,total,atC,?_⟩
  dsimp only
  rw [clock]
  refine ⟨endPC,empty,outE.trans (out.trans silent),?_,clean,?_,?_,?_,?_,?_,?_,?_,?_,stored,chargeFinal,?_,?_⟩
  · rw [uEq,vEq]; exact image
  · rw [uEq]; exact (kept 1 (by decide)).trans probe.2.2.1
  · exact (kept 2 (by decide)).trans probe.2.2.2.1
  · rw [vEq]; exact (kept 0 (by decide)).trans probe.2.2.2.2
  · exact (kept 6 (by decide)).trans probe.1
  · exact (congrArg BitVec.toNat (kept 16 (by decide))).trans residual
  · exact (congrArg BitVec.toNat (kept 17 (by decide))).trans header.modulus
  · exact ⟨hf,rf,kR,vRow,kRow,readR,readRow,coinsE.trans (coins.trans coinRow)⟩
  · refine ⟨(num 171 (by decide) (by decide)).trans alpha,
      (num 172 (by decide) (by decide)).trans remain,
      (num 192 (by decide) (by decide)).trans prime,
      (num 193 (by decide) (by decide)).trans rowLength,
      (num 194 (by decide) (by decide)).trans group,?_,?_,?_,?_,?_,hWidth,lWidth⟩
    · rw [az]; exact past
    · rw [fr]; omega
    · rw [fr]; exact Nat.sub_le _ _
    · rw [ac,fr,usedEq]; exact activeFits
    · rw [az,fr,usedEq]; exact volume
  · intro r read
    have here : Q[z.pc]?=some (.read r) := by
      rw [endPC]; exact (first_record_return finish post 0).trans read
    rw [streamState,atC,Option.bind_some]
    exact (complete_iff Q ω f z).mpr ⟨⟨⟨r,here⟩,empty⟩,total,clock⟩
  · intro s hs
    have bound : (run Q ω f s).written⊆arena :=
      (run_written_mono Q ω f hs).trans (clock.symm ▸ chargeFinal)
    exact rate (run Q ω f s) bound

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem solution (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth ≤ cw ∧ FirstPublicRecordAt k cw K :=
  @ExactPatternStream.ImplementationProof.first_public_record_at_least k minWidth
