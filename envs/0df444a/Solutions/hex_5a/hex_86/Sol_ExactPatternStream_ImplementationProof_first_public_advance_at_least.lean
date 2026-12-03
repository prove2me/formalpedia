-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_public_advance_at_least
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:51:56.672742+00:00
-- url     : https://prove2.me/submissions/225957b3-f1c2-485a-8300-56dfdf78a48c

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
import Theorems.hex_6c.hex_88.Thm_ExactPatternStream_ImplementationProof_first_public_digest_at_least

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

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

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

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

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

end ExactPatternStream.PackedRAM
end

/- Stage.PromotionHeapImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM CounterProof HashProof

namespace PromotionHeapImage
variable {σ w : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {j : ℕ}
    {z d : Config w} {payload : ℕ → List Bool}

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

end PromotionHeapImage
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

theorem first_parent_counter_and_flag {σ m : ℕ} (seed : Seeds σ m) (j a d : ℕ) :
    let u:=Label.raw a
    let v:=Label.raw d
    let k:=kCnt σ m
    let r:=seededF seed 0 u v j (.guard::(List.replicate j u++[v]))
    r.2.1=evalParentCounter k (Nat.clog 2 (j+2)-1) j (roundK k 0) (roundK k 1) (roundK k 1) ∧
      r.2.2=true := by
  intro u v k r
  constructor
  · change sumK k ((.guard::(List.replicate j u++[v])).map (cntOf σ m))=_
    simpa only [List.map_cons,List.map_append,List.map_replicate,List.map_nil,u,v,cntOf,k] using
      sumK_counter_run k j (roundK k 0) (roundK k 1) (roundK k 1)
  · change alphaGroup 0 u v j (.guard::(List.replicate j u++[v]))=true
    simp [alphaGroup,alphaOf]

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

theorem first_counter_run {e w σ m j : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (entry : ∀ i<9,Q[e+i]?=parentStartOps[i]?.map Assignment.instr) (body : ParentLoopAt Q (e+9))
    (width : (c.mem 141).toNat=hashB σ m) (count : (c.mem 258).toNat=j)
    (positive : 0 < bigL σ m) (space : 4*(j+2)<2^w) (sixteen : 16<2^w) :
    ∃ z,ParentSegment Q ω c z ∧ z.pc=e+87 ∧ (z.mem 5).toNat=kCnt σ m ∧
      ((z.mem 8).toNat,(z.mem 9).toNat)=evalParentCounter (kCnt σ m) (Nat.clog 2 (j+2)-1) j
        (roundK (kCnt σ m) 0) (roundK (kCnt σ m) 1) (roundK (kCnt σ m) 1) := by
  let k:=kCnt σ m
  let h:=Nat.clog 2 (j+2)
  let t:=h-1
  let d:=run Q ω c 9
  obtain ⟨cd,dp,mem⟩:=parent_register_ops ω c pc parentStartOps entry (by decide)
  change d.mem=regEval parentStartOps c.mem at mem
  have krel : hashB σ m/16+2=k := parent_precision_of_width σ m positive
  have bcap := (c.mem 141).isLt
  rw [width] at bcap
  have kfit : k+1<2^w := by omega
  have hw : 0 < w := by cases w <;> simp_all
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
  have two : ((1+1 : BitVec w)).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have four : ((1+1+(1+1) : BitVec w)).toNat=4 := by rw [BitVec.toNat_add,two,Nat.mod_eq_of_lt (by omega)]
  have prec : (d.mem 5).toNat=k := by
    rw [mem];change ((c.mem 141 >>> (1+1+(1+1) : BitVec w).toNat)+(1+1)).toNat=_
    rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,width,four,Nat.shiftRight_eq_div_pow,two]
    exact (Nat.mod_eq_of_lt (by change hashB σ m/16+2<2^w;omega)).trans krel
  have R : ParentRow d k j (roundK k 0) (roundK k 1) (roundK k 1) := by
    refine ⟨prec,?_,?_,?_,?_⟩
    all_goals rw [mem]
    all_goals simp [parentStartOps,regEval,Assignment.apply,RegOp.eval,roundK,val,count,one,hw]
  have hp : 0< h := Nat.clog_pos (by decide) (by omega)
  have ht : t+1=h := by dsimp only [t];omega
  have lo : 2^t< j+2 := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp (by change t< h;omega)
  have hi : j+2≤2^(t+1) := ht.symm ▸ Nat.le_pow_clog (by decide : 1<2) (j+2)
  have safe : 2^(t+1)*1<2^w := by rw [pow_succ];omega
  obtain ⟨z,dz,endPC,pair,precision⟩:=parent_counter_loop body ω kfit t j 1 _ _ _ d dp R lo hi
    (by omega) safe (by simp [roundK,val]) (by simp [roundK,val]) (by simp [roundK,val])
  exact ⟨z,cd.trans dz,endPC,precision,pair⟩

end ExactPatternStream.ImplementationProof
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

/- Stage.FirstCounterPack -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem first_counter_fields {e w σ m j : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (site : ∀ i<11,Q[e+i]?=parentFieldOps[i]?.map Assignment.instr)
    (count : (c.mem 258).toNat=j) (remaining : (c.mem 172).toNat=m-j) (jm : j≤ m)
    (size : (c.mem 193).toNat=blockLen σ m) (raw : (c.mem 142).toNat=levelBits σ m 0)
    (hash : (c.mem 141).toNat=hashB σ m) (prec : (c.mem 5).toNat=kCnt σ m)
    (room : m+3<2^w) :
    let p:=run Q ω c 11
    ParentSegment Q ω c p ∧ p.pc=e+11 ∧ (p.mem 0).toNat=kCnt σ m+1 ∧
      (p.mem 10).toNat=expBits σ m ∧ p.mem 6=1 ∧ p.mem 41=c.mem 41 ∧ p.mem 8=c.mem 8 ∧ p.mem 9=c.mem 9 := by
  intro p
  obtain ⟨seg,loc,mem⟩:=parent_register_ops ω c pc parentFieldOps site (by decide)
  change p.mem=regEval parentFieldOps c.mem at mem
  let R:=levelBits σ m 0
  let Y:=hashB σ m
  let M:=kCnt σ m+1
  let E:=expBits σ m
  let S:=2+R+Y+M
  let F:=S+E
  have sizeF : blockLen σ m=(m+3)*F := by
    unfold blockLen bCnt
    dsimp [F,S,E,R,Y,M,levelBits]
    congr 1 <;> omega
  have capF : F<2^w := (Nat.le_mul_of_pos_left F (by omega : 0< m+3)).trans_lt
    (sizeF ▸ (size ▸ (c.mem 193).isLt))
  have capS : S<2^w := by dsimp only [F] at capF;omega
  have capM : M<2^w := by dsimp only [S] at capS;omega
  have capE : E<2^w := by dsimp only [F] at capF;omega
  have word (i : ℕ) {n : ℕ} (h : (c.mem i).toNat=n) : c.mem i=BitVec.ofNat w n := by
    rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  let den:=(c.mem 172+c.mem 258+(1+1))+1
  have denNat : den.toNat=m+3 := by
    dsimp only [den]
    rw [word 172 remaining,word 258 count,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl]
    simp only [←BitVec.ofNat_add,BitVec.toNat_ofNat]
    rw [show m-j+j+(1+1)+1=m+3 by omega,Nat.mod_eq_of_lt room]
  have field : ((c.mem 193)/den).toNat=F := by
    rw [BitVec.toNat_udiv,size,denNat,sizeF,Nat.mul_div_cancel_left _ (by omega : 0< m+3)]
  have widthWord : c.mem 5+1=BitVec.ofNat w M := by rw [word 5 prec,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add]
  have subtract : (1+1+c.mem 142+c.mem 141+(c.mem 5+1))=BitVec.ofNat w S := by
    rw [word 142 raw,word 141 hash,widthWord,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl]
    simp only [←BitVec.ofNat_add];rfl
  have quotient : c.mem 193/den=BitVec.ofNat w F := by rw [←field,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨seg,loc,?_,?_,?_,?_,?_,?_⟩
  · rw [mem];change (c.mem 5+1).toNat=_
    rw [widthWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt capM]
  · rw [mem];change (c.mem 193/den-(1+1+c.mem 142+c.mem 141+(c.mem 5+1))).toNat=_
    rw [quotient,subtract,BitVec.ofNat_sub_ofNat_of_le F S capS (by dsimp only [F];omega),
      BitVec.toNat_ofNat,show F-S=E by dsimp only [F];omega,Nat.mod_eq_of_lt capE]
  all_goals rw [mem];rfl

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

/- Stage.PromotionPublicState -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SeedRow

theorem FirstPromotionStorage.transport {σ w : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length}
    {c z : Config w} (h : FirstPromotionStorage P T seed c)
    (saved : ∀ r, (r=170 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 512≤ r) → r< promotionHeapBase w σ P.length →
      z.mem r=c.mem r)
    (exterior : ∀ a, let B:=seededBuild P T seed
      let off:=trainedPayloadStart σ P.length T.length B 0
      let cap:=countHashBits σ P.length 0 (trainedCounts B 0)
      a< off+cap ∨ off+2*cap≤ a →
        readBit z.mem (promotionHeapBase w σ P.length) a=readBit c.mem (promotionHeapBase w σ P.length) a) :
    FirstPromotionStorage P T seed z := by
  obtain ⟨stack,initial,source,textLen⟩:=h
  have lower : 512 ≤ promotionHeapBase w σ P.length :=
    (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  refine ⟨stack.transport exterior,initial,?_,(congrArg BitVec.toNat (saved 170 (by simp) (by omega))).trans textLen⟩
  constructor
  · rw [saved 202 (by simp) (by omega),source.addr]
  · rw [saved 203 (by simp) (by omega),source.free]
  · rw [saved 205 (by simp) (by omega),source.active]
  · intro r lo hi
    rw [saved r (by simp [lo]) hi,source.memory r lo hi]

theorem FirstPromotionStorage.frame {σ w : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length}
    {c z : Config w} (h : FirstPromotionStorage P T seed c)
    (same : ∀ r, r=170 ∨ 202≤ r → z.mem r=c.mem r) : FirstPromotionStorage P T seed z := by
  apply h.transport (fun r lo _=> same r (by omega))
  intro a B off cap _
  unfold readBit
  have le : 512 ≤ promotionHeapBase w σ P.length :=
    (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  rw [same _ (Or.inr ((by omega : 202≤ promotionHeapBase w σ P.length).trans (Nat.le_add_right ..)))]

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

/- Stage.PatternPhaseRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem pattern_phase_dispatch {w base again finish : ℕ} {Q : Program}
    (code : ∀ i < 4, Q[base+i]? = (patternPhaseCode again finish)[i]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc = base)
    (unit : (c.mem 8).toNat = 1) (remaining : ℕ) (count : (c.mem 172).toNat = remaining)
    (positive : 0 < remaining) (cap : 2*remaining < 2^w) :
    let t := if remaining = 1 then 3 else 4
    let d := run Q ω c t
    d.pc = (if remaining = 1 then finish else again) ∧
    (d.mem 172).toNat = remaining-1 ∧ d.input = c.input ∧
    d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (∀ r, r ≠ 172 → r ≠ 173 → d.mem r = c.mem r) ∧
    d.written = insert 173 (insert 172 c.written) := by
  have fetch0 : Q[base]? = some (.sub 172 172 8) := by simpa [patternPhaseCode] using code 0 (by decide)
  have fetch1 : Q[base+1]? = some (.sub 173 172 8) := code 1 (by decide)
  have fetch2 : Q[base+2]? = some (.bltz 173 finish) := code 2 (by decide)
  have fetch3 : Q[base+3]? = some (.jmp again) := code 3 (by decide)
  let x := c.mem 172-c.mem 8
  have xval : x.toNat = remaining-1 := by
    change (c.mem 172-c.mem 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,unit]; omega),count,unit]
  have sign : (x-c.mem 8).msb = decide (remaining=1) := by
    rw [signed_compare _ _ (by omega) (by omega),xval,unit]
    have eq : remaining-1 < 1 ↔ remaining = 1 := by omega
    simp only [eq]
  let a := c.assign 172 x
  let b := a.assign 173 (x-c.mem 8)
  have first : step Q ω c = a := by simp [step,pc,fetch0,a,x]
  have apc : a.pc = base+1 := by simp [a,Config.assign,pc]
  have second : step Q ω a = b := by
    rw [step,apc,fetch1]
    simp [a,b,Config.assign]
  have bpc : b.pc = base+2 := by simp [a,b,Config.assign,pc,Nat.add_assoc]
  have test : (b.mem 173).msb = decide (remaining=1) := by
    simpa [a,b,Config.assign] using sign
  have pair : run Q ω c 2 = b := by
    change run Q ω c (1+1) = _
    rw [run_succ,run_succ,run_zero,first,second]
  have writes (r : ℕ) (h₁ : r ≠ 172) (h₂ : r ≠ 173) : b.mem r=c.mem r := by
    simp [a,b,Config.assign,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have val : (b.mem 172).toNat = remaining-1 := by simpa [a,b,Config.assign] using xval
  dsimp only
  by_cases last : remaining=1
  · rw [if_pos last,if_pos last,show (3:ℕ)=2+1 from rfl,run_succ,pair]
    simp [step,bpc,fetch2,test,last]
    exact ⟨by simpa [last] using val,rfl,rfl,rfl,writes,rfl⟩
  · let e := {b with pc := base+3}
    have third : step Q ω b = e := by
      simp [step,bpc,fetch2,test,last,e,Nat.add_assoc]
    have fourth : step Q ω e = {b with pc := again} := by
      simp [step,e,fetch3]
    rw [if_neg last,if_neg last,show (4:ℕ)=(2+1)+1 from rfl,run_succ,run_succ,pair,third,fourth]
    exact ⟨rfl,val,rfl,rfl,rfl,writes,rfl⟩

end ExactPatternStream.MachineProof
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

/- Stage.FirstPublicReadback -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem FirstRecordSampler.of_frame {w σ m j g D : ℕ} {c z : Config w}
    (state : FirstRecordSampler c σ m j g D) (frame : ∀ i,85 ≤ i → z.mem i=c.mem i) :
    FirstRecordSampler z σ m j g D := by
  obtain ⟨a,b,c',d,e,f,h,i,t,u,bits,raw⟩ := state
  constructor <;>
    simp only [frame 171 (by decide),frame 172 (by decide),frame 192 (by decide),
      frame 193 (by decide),frame 194 (by decide),frame 202 (by decide),
      frame 203 (by decide),frame 205 (by decide),frame 141 (by decide),frame 142 (by decide)] <;> assumption

attribute [local irreducible] DynBrooks.run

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

set_option maxHeartbeats 2400000 in
theorem first_public_parent_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth≤ cw ∧ FirstPublicParentAt k cw K := by
  obtain ⟨cw,_,floor,previous⟩:=first_public_digest_at_least k (max minWidth (2048*(k+1)))
  obtain ⟨K,charge⟩:=first_record_charge k cw
  refine ⟨cw,K,(le_max_left ..).trans floor,?_⟩
  intro σ P T finish post hm mn twice hn alphabet m n w pr g Q head
  have wide : 2048*(k+1)*ell n≤ w := Nat.mul_le_mul_right _ ((le_max_right ..).trans floor)
  have hs : 1≤ σ := (Nat.zero_le _).trans_lt head.isLt
  obtain ⟨Φ,canonical,law,aeRun⟩:=previous P T finish (firstParentCode 3180++post) hm mn twice hn alphabet
  refine ⟨Φ,canonical,law,?_⟩
  filter_upwards [aeRun] with ω event
  intro nonconstant j B u v r
  obtain ⟨live,pos,different,same,_⟩:=canonical_first_change P hm nonconstant
  obtain ⟨active,ue,cj,ve,_⟩:=canonical_first_trigger P T (Φ ω).1 j pos live head same different
  change u=.raw head.val at ue
  change v=.raw P[j].val at ve
  change (lvl B 0).c=j at cj
  obtain ⟨_,constCap,sumPos,sumCap,countCap,_,_⟩:=first_record_address_bounds hm mn hn hs alphabet live.le wide
  have Lpos : 0 < bigL σ m := by
    have l:=Nat.clog_pos (by decide : 1<2) (by omega : 1< m+σ)
    unfold bigL;omega
  have fit : levelBits σ m 1≤ w := (seeded_label_word_fits k n m σ 1 mn hn twice hs alphabet).trans
    ((Nat.mul_le_mul_right _ (by omega : 2*(64*(k+1)+33)≤2048*(k+1))).trans wide)
  obtain ⟨c,τ,atC,pc,empty,quiet,parent,digest,count,res,prime,cursor,samp,storage,foot,_,_⟩:=event nonconstant
  change streamState Q P T ω j=some c at atC
  let f:=feed c [(streamWords P T).getD j 0]
  let d:=run Q ω f τ
  change (lvl B 1).P.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) at parent
  have parts : r.2.1=evalParentCounter (kCnt σ m) (Nat.clog 2 (j+2)-1) j
      (roundK (kCnt σ m) 0) (roundK (kCnt σ m) 1) (roundK (kCnt σ m) 1) ∧ r.2.2=true := by
    dsimp only [r,rootGroup]
    rw [ue,ve]
    exact first_parent_counter_and_flag (Φ ω).1 j head.val P[j].val
  rw [parts.2] at parent
  have coded : Coded σ m 1 (.node r.1 r.2.1 true) := by
    have allNodes:=(levels_coded P T (Φ ω).1 hm 1 active).1
    change ∀ t∈(lvl B 1).P,Coded σ m 1 t.label at allNodes
    cases eqn : (lvl B 1).P with
    | nil => simp [eqn] at parent
    | cons t ts =>
      have h : t.label=.node r.1 r.2.1 true := by simpa [eqn] using parent
      exact h ▸ allNodes t (by simp [eqn])
  obtain ⟨site,back⟩:=first_public_parent_layout finish post
  obtain ⟨a,da,atA,prec,pair⟩:=first_counter_run ω d pc site.start site.body samp.hashWidth count Lpos countCap (by omega)
  rw [←parts.1] at pair
  have sameReg (i : ℕ) (hi : 85 ≤ i) : a.mem i=d.mem i :=
    da.frame i (by simp [firstCounterScratch];omega)
  have sa:=samp.of_frame sameReg
  let p:=run Q ω a 11
  obtain ⟨ap,atP,mw,ew,unit,keepHash,keepM,keepE⟩:=first_counter_fields ω a atA site.fields
    ((congrArg BitVec.toNat (sameReg 258 (by decide))).trans count) sa.remaining live.le sa.rowLength
    sa.labelWidth sa.hashWidth prec (by omega : m+3<2^w)
  have pHash : (p.mem 41).toNat=(BitVec.ofBoolListBE r.1).toNat :=
    (congrArg BitVec.toNat (keepHash.trans (da.frame 41 (by decide)))).trans digest
  have pPair : ((p.mem 8).toNat,(p.mem 9).toNat)=r.2.1 := by
    rw [show p.mem 8=a.mem 8 from keepM,show p.mem 9=a.mem 9 from keepE];exact pair
  let z:=run Q ω p 6
  obtain ⟨pz,endPC,word⟩:=first_counter_pack ω p atP site.pack r.1 r.2.1 coded fit pHash pPair mw ew unit
  have dz : ParentSegment Q ω d z := (da.trans ap).trans pz
  have frame (i : ℕ) (hi : 85 ≤ i) : z.mem i=d.mem i := dz.frame i (by simp [firstCounterScratch];omega)
  obtain ⟨s,steps⟩:=dz.reach
  have clock : run Q ω f (τ+s)=z := (run_add ..).trans steps
  have zPair : ((z.mem 8).toNat,(z.mem 9).toNat)=r.2.1 := by
    obtain ⟨_,mem,_,_,_,_⟩:=reg_circuit Q ω parentPackOps p (atP.symm ▸ site.pack)
    change z.mem=regEval parentPackOps p.mem at mem
    rw [mem];exact pPair
  have inside : firstCounterScratch⊆Finset.range 512 := by
    intro i hi
    simp only [firstCounterScratch,Finset.mem_union,Finset.mem_Icc,Finset.mem_range,Finset.mem_singleton] at hi ⊢
    omega
  have arena : z.written⊆firstRecordArena σ m n j w g := dz.writes.trans (Finset.union_subset foot
    ((inside.trans Finset.subset_union_left).trans Finset.subset_union_left))
  have rate (t : ℕ) (ht : t≤ τ+s) : (spaceBits w (run Q ω f t):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
    apply charge P T (Φ ω).1 hm mn hn alphabet active
    change (run Q ω f t).written⊆firstRecordArena σ m n (lvl B 0).c w g
    rw [cj];exact (run_written_mono Q ω f ht).trans (clock.symm ▸ arena)
  have noInput : z.input=[] := dz.input.trans empty
  refine ⟨c,τ+s,atC,?_⟩
  dsimp only
  rw [clock]
  refine ⟨endPC,noInput,dz.output.trans quiet,parent,parts.2,word,
    (congrArg BitVec.toNat (dz.frame 41 (by decide))).trans digest,zPair,
    (congrArg BitVec.toNat (frame 258 (by decide))).trans count,
    (congrArg BitVec.toNat (frame 272 (by decide))).trans res,
    (congrArg BitVec.toNat (frame 273 (by decide))).trans prime,dz.coins.symm ▸ cursor,
    samp.of_frame frame,storage.frame (fun i hi=> frame i (by omega)),arena,?_,rate⟩
  intro addr read
  have atRead : Q[z.pc]?=some (.read addr) := by rw [show z.pc=3284 from endPC];exact (back 0).trans read
  rw [streamState,atC,Option.bind_some]
  exact (complete_iff Q ω f z).mpr ⟨⟨⟨addr,atRead⟩,noInput⟩,τ+s,clock⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem first_training_reset {w e σ m j a prime : ℕ} {Q : Program} (ω : ℕ→BitVec w)
    (c : Config w) (pc : c.pc=e) (head : Label)
    (site : ∀ i<22,Q[e+i]?=firstTrainingReset[i]?.map Assignment.instr)
    (parent : c.mem 37=packedLabelWord w σ m 1 head)
    (size : (c.mem 172).toNat=m-j) (count : (c.mem 258).toNat=j)
    (res : (c.mem 272).toNat=a) (pr : (c.mem 273).toNat=prime) (jm : j< m) (room : m+3<2^w) :
    let z:=run Q ω c 22
    z.pc=e+22 ∧ FirstTrainingTop z σ m (j+2) a prime head ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    z.written⊆c.written∪Finset.range 33 ∧ ∀ i : ℕ, 33 ≤ i → z.mem i=c.mem i := by
  intro z
  obtain ⟨loc,mem,ins,outs,coins,wr⟩:=reg_circuit Q ω firstTrainingReset c (pc.symm ▸ site)
  change z.mem=regEval firstTrainingReset c.mem at mem
  have cells : regCells firstTrainingReset⊆Finset.range 33 := by decide
  have word (i : ℕ) {n : ℕ} (h : (c.mem i).toNat=n) : c.mem i=BitVec.ofNat w n := by
    rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have one : (1 : BitVec w).toNat=1 := Nat.mod_eq_of_lt (by omega : 1<2^w)
  have sum : c.mem 172+c.mem 258=BitVec.ofNat w m := by
    rw [word 172 size,word 258 count,←BitVec.ofNat_add,show m-j+j=m by omega]
  have next : ((c.mem 258+1+1):BitVec w).toNat=j+2 := by
    rw [word 258 count,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1+1<2^w)]
  have fuel : ((c.mem 172+c.mem 258+1+1-1):BitVec w).toNat=m+1 := by
    rw [BitVec.add_sub_cancel,sum,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : m+1<2^w)]
  have deadline : ((c.mem 172+c.mem 258-1):BitVec w).toNat=m-1 := by
    rw [sum,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_sub_ofNat_of_le m 1 (by omega) (by omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : m-1<2^w)]
  refine ⟨loc.trans (congrArg (·+22) pc),?_,ins,outs,coins,?_,?_⟩
  · have hw : 0 < w := by
      by_contra h
      have zero : w=0 := by omega
      rw [zero] at room
      norm_num at room
    constructor <;> simp only [trainingProbeRep,mem] <;> first
      | exact fuel
      | exact deadline
      |
          simp [firstTrainingReset,firstTrainingPrepare,trainingPromoteOps,regEval,Assignment.apply,RegOp.eval,
        parent,next,fuel,res,pr,one,deadline,hw,count,Nat.mod_eq_of_lt (show j+1+1<2^w by omega)]
  · rw [show z.written=_ from wr];exact Finset.union_subset_union_right cells
  · intro i hi
    rw [mem];exact regEval_preserves _ _ i (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp (cells h)))

theorem FirstTrainingTop.phase {w σ m group a prime : ℕ} {c d : Config w} {head : Label}
    (s : FirstTrainingTop c σ m group a prime head)
    (f : ∀ r,r ≠ 172 → r ≠ 173 → d.mem r=c.mem r) : FirstTrainingTop d σ m group a prime head := by
  obtain ⟨probe,wd,ix,fu,co,dl,dv,lk,one,base,modu,clock⟩:=s
  obtain ⟨hd,mode⟩:=probe
  constructor <;> simp only [trainingProbeRep,f 6 (by decide) (by decide),f 3 (by decide) (by decide),
    f 13 (by decide) (by decide),f 14 (by decide) (by decide),f 15 (by decide) (by decide),
    f 2 (by decide) (by decide),f 4 (by decide) (by decide),f 5 (by decide) (by decide),
    f 10 (by decide) (by decide),f 8 (by decide) (by decide),f 16 (by decide) (by decide),
    f 17 (by decide) (by decide),f 32 (by decide) (by decide)] <;> first | exact ⟨hd,mode⟩ | assumption

theorem FirstRecordSampler.advance {w σ m j g D : ℕ} {c d : Config w} (s : FirstRecordSampler c σ m j g D)
    (rest : (d.mem 172).toNat=m-(j+1)) (f : ∀ i,i ≠ 172 → i ≠ 173 → d.mem i=c.mem i) :
    FirstRecordSampler d σ m (j+1) g D := by
  obtain ⟨aa,_,p,b,h,x,y,z,v,r,bits,raw⟩:=s
  constructor <;> (try simp only [f 171 (by decide) (by decide),f 192 (by decide) (by decide),
    f 193 (by decide) (by decide),f 194 (by decide) (by decide),f 202 (by decide) (by decide),
    f 203 (by decide) (by decide),f 205 (by decide) (by decide),f 141 (by decide) (by decide),
    f 142 (by decide) (by decide)]) <;> assumption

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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem first_public_advance_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ,minWidth≤ cw ∧ FirstPublicAdvanceAt k cw K := by
  obtain ⟨cw,_,floor,previous⟩:=first_public_parent_at_least k (max minWidth (2048*(k+1)))
  obtain ⟨K,charge⟩:=first_record_charge k cw
  refine ⟨cw,K,(le_max_left ..).trans floor,?_⟩
  intro σ P T noChange nextPattern trained post hm mn twice hn alphabet m n w pr g Q head
  have wide : 2048*(k+1)*ell n≤ w := Nat.mul_le_mul_right _ ((le_max_right ..).trans floor)
  have hs : 1≤ σ := (Nat.zero_le _).trans_lt head.isLt
  let tail:=firstTrainingReset.map Assignment.instr ++ patternPhaseCode nextPattern trained ++ post
  obtain ⟨Φ,canonical,law,aeRun⟩:=previous P T noChange tail hm mn twice hn alphabet
  refine ⟨Φ,canonical,law,?_⟩
  filter_upwards [aeRun] with ω event
  intro nonconstant j B L
  obtain ⟨live,pos,different,same,_⟩:=canonical_first_change P hm nonconstant
  obtain ⟨active,_,cj,_,groupSize⟩:=canonical_first_trigger P T (Φ ω).1 j pos live head same different
  change (lvl B 0).c=j at cj
  change (lvl B 0).g=j+2 at groupSize
  have group : L.w=j+2 := by
    have prod:=trained_width_product P T (Φ ω).1 1 active
    change L.w=∏ i ∈ Finset.range 1,(lvl B i).g at prod
    simpa [Finset.prod_range_succ,groupSize] using prod
  obtain ⟨hw,_,_,sumCap,_,_,_⟩:=first_record_address_bounds hm mn hn hs alphabet live.le wide
  obtain ⟨c,τ,atC,pc,empty,quiet,parent,_,word,_,_,count,res,prime,cursor,samp,storage,foot,_,_⟩:=event nonconstant
  change streamState Q P T ω j=some c at atC
  let f:=feed c [(streamWords P T).getD j 0]
  let d:=run Q ω f τ
  have headWord : d.mem 37=packedLabelWord w σ m 1 (patternHead L) := by
    let r:=seededF (Φ ω).1 0 (lvl B 0).u (lvl B 0).v j (rootGroup j (lvl B 0).u (lvl B 0).v)
    change L.P.head?.map ParseTree.label=some (.node r.1 r.2.1 true) at parent
    change d.mem 37=packedLabelWord w σ m 1 (.node r.1 r.2.1 true) at word
    cases eqn : L.P with
    | nil => simp [eqn] at parent
    | cons x xs =>
      have hx : x.label=.node r.1 r.2.1 true := by simpa [eqn] using parent
      simpa [patternHead,labels,eqn,hx] using word
  obtain ⟨reset,dispatch,_⟩:=first_public_advance_layout noChange nextPattern trained post
  let p:=run Q ω d 22
  obtain ⟨atP,top,pi,po,pcoins,pcost,keep⟩:=first_training_reset ω d pc (patternHead L) reset headWord
    samp.remaining count res prime live (by omega : m+3<2^w)
  change j< m at live
  change 4*(m+σ)<2^w at sumCap
  have sp:=samp.of_frame (fun i hi=> keep i (by omega))
  let s:=if m-j=1 then 3 else 4
  let z:=run Q ω p s
  obtain ⟨atZ,zrem,zi,zo,zcoins,zkeep,zcost⟩:=pattern_phase_dispatch dispatch ω p atP
    (top.unit ▸ (show (1 : BitVec w).toNat=1 from BitVec.toNat_one hw)) (m-j) sp.remaining
    (by omega) (by omega)
  have atEnd : z.pc=(if j+1=m then trained else nextPattern) := by
    change z.pc=(if m-j=1 then trained else nextPattern) at atZ
    by_cases h : j+1=m
    · simpa only [if_pos h,if_pos (by omega : m-j=1)] using atZ
    · simpa only [if_neg h,if_neg (by omega : m-j≠1)] using atZ
  have trainedTop : FirstTrainingTop z σ m L.w (Φ ω).2.val pr (patternHead L) := group.symm ▸ top.phase zkeep
  have zsampler := sp.advance (show (z.mem 172).toNat=m-(j+1) from zrem.trans (by omega)) zkeep
  have keepLast (i : ℕ) (hi : 33 ≤ i) (h1 : i≠172) (h2 : i≠173) : z.mem i=d.mem i :=
    (zkeep i h1 h2).trans (keep i hi)
  have clock : run Q ω f ((τ+22)+s)=z := by rw [run_add,run_add]
  have cheap : Finset.range 512⊆firstRecordArena σ m n j w g := Finset.subset_union_left.trans Finset.subset_union_left
  have pBound : p.written⊆firstRecordArena σ m n j w g := pcost.trans
    (Finset.union_subset foot ((Finset.range_mono (by decide : 33≤512)).trans cheap))
  have zBound : z.written⊆firstRecordArena σ m n j w g := by
    rw [show z.written=_ from zcost]
    exact Finset.insert_subset_iff.mpr ⟨cheap (Finset.mem_range.mpr (by decide)),
      Finset.insert_subset_iff.mpr ⟨cheap (Finset.mem_range.mpr (by decide)),pBound⟩⟩
  have rate (t : ℕ) (ht : t≤(τ+22)+s) : (spaceBits w (run Q ω f t):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
    apply charge P T (Φ ω).1 hm mn hn alphabet active
    change (run Q ω f t).written⊆firstRecordArena σ m n (lvl B 0).c w g
    rw [cj];exact (run_written_mono Q ω f ht).trans (clock.symm ▸ zBound)
  have noInput : z.input=[] := zi.trans (pi.trans empty)
  have coins : z.coinPos=d.coinPos := zcoins.trans pcoins
  refine ⟨c,(τ+22)+s,atC,?_⟩
  dsimp only
  rw [clock]
  refine ⟨atEnd,noInput,zo.trans (po.trans quiet),trainedTop,(keepLast 37 (by decide) (by decide) (by decide)).trans headWord,
    (congrArg BitVec.toNat (keepLast 258 (by decide) (by decide) (by decide))).trans count,
    (congrArg BitVec.toNat (keepLast 272 (by decide) (by decide) (by decide))).trans res,
    (congrArg BitVec.toNat (keepLast 273 (by decide) (by decide) (by decide))).trans prime,
    coins.symm ▸ cursor,zsampler,storage.frame (fun r hr=> keepLast r (by omega) (by omega) (by omega)),zBound,?_,rate⟩
  intro a read
  rw [streamState,atC,Option.bind_some]
  exact (complete_iff Q ω f z).mpr ⟨⟨⟨a,read⟩,noInput⟩,(τ+22)+s,clock⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem solution (k minWidth : ℕ) :
    ∃ cw K : ℕ,minWidth≤ cw ∧ FirstPublicAdvanceAt k cw K :=
  @ExactPatternStream.ImplementationProof.first_public_advance_at_least k minWidth
