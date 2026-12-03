-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_adaptive_promotion_header
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:37:41.493473+00:00
-- url     : https://prove2.me/submissions/bd31fbfa-ef34-4ca8-b788-f1dc6714eedf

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

theorem Reach.complete {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Reach Q ω a b) (hb : IsCompleted Q b) : DynBrooks.complete Q ω a = some b :=
  (complete_iff Q ω a b).2 ⟨hb,h⟩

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

end ExactPatternStream.PackedRAM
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

theorem packed_raw_label (w σ m a : ℕ) (ha : a < σ) :
    packedLabelWord w σ m 0 (.raw a) = BitVec.ofNat w a := by
  have fit : a < 2^levelBits σ m 0 :=
    ha.trans_le ((Nat.le_add_right σ 2).trans (Nat.le_pow_clog (by decide) (σ+2)))
  apply BitVec.eq_of_toNat_eq
  rw [packedLabelWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (BitVec.ofBoolListBE ((List.range (levelBits σ m 0)).reverse.map fun j => a.testBit j)).toNat % 2^w = a % 2^w
  rw [PackedRAM.decode_reversed_test_bits fit]

theorem packed_guard_label (w σ m : ℕ) :
    packedLabelWord w σ m 0 .guard = BitVec.ofNat w σ := by
  have fit : σ < 2^levelBits σ m 0 :=
    (show σ< σ+2 by omega).trans_le (Nat.le_pow_clog (by decide) (σ+2))
  apply BitVec.eq_of_toNat_eq
  rw [packedLabelWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (BitVec.ofBoolListBE ((List.range (levelBits σ m 0)).reverse.map fun j => σ.testBit j)).toNat % 2^w = σ % 2^w
  rw [PackedRAM.decode_reversed_test_bits fit]

end ExactPatternStream.MachineProof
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

/- Stage.SamplerRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92SamplerRAM_quotient_test {w : ℕ} (x p : BitVec w) (hp : 2≤ p.toNat) :
    ((x/p)-1).msb=decide (x.toNat < p.toNat) := by
  let q:=x.toNat/p.toNat
  have qdef : x/p=BitVec.ofNat w q := by apply BitVec.eq_of_toNat_eq; simp [q,BitVec.toNat_udiv,Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt x.isLt)]
  have hw : 0< w := by
    cases w with
    | zero => have h':=p.isLt; norm_num at h'; omega
    | succ w => omega
  have one : 1<2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [qdef]
  by_cases small : x.toNat < p.toNat
  · have z : q=0:=Nat.div_eq_of_lt small
    simp [z,small,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · have hq : 1≤ q :=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_not_gt small)
    have lim : 2*q≤ x.toNat := (Nat.mul_le_mul_right q hp).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    rw [decide_eq_false small]
    change (BitVec.ofNat w q-BitVec.ofNat w 1).msb=false
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ one hq]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have cap := x.isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega

theorem word_attempt {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1) :
    let x:=ω c.coinPos
    let ok:=decide (x.toNat<(c.mem 1).toNat)
    run sampleWord ω c 4=afterAttempt c x (if ok then 5 else 4) := by
  have test:=lemma92SamplerRAM_quotient_test (ω c.coinPos) (c.mem 1) hp
  by_cases h : (ω c.coinPos).toNat < (c.mem 1).toNat
  · rw [decide_eq_true h] at test
    simp [run,Function.iterate_succ_apply',step,sampleWord,pc,Config.assign,Function.update,afterAttempt,unit,BitVec.udiv_eq,test,h]
    exact test
  · rw [decide_eq_false h] at test
    simp [run,Function.iterate_succ_apply',step,sampleWord,pc,Config.assign,Function.update,afterAttempt,unit,BitVec.udiv_eq,test,h]
    exact test

theorem sampler_registers {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run sampleWord ω c t).written⊆c.written∪{3,4,5} := by
  apply run_within <;> first | exact Finset.subset_union_left | skip
  intro I hi
  simp only [sampleWord,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.ImplementationProof
end

/- Stage.FieldSampler -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory DynBrooks MachineProof
open scoped ENNReal

theorem field_range (p w : ℕ) [NeZero p] (fit : p≤2^w) :
    Set.range (fieldWord p w fit)={x : BitVec w | x.toNat < p} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change (BitVec.ofNat w z.val).toNat < p
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((ZMod.val_lt z).trans_le fit)]; exact ZMod.val_lt _
  · intro hx; refine ⟨(x.toNat:ZMod p),?_⟩
    change BitVec.ofNat w _=x; rw [ZMod.val_natCast_of_lt hx,BitVec.ofNat_toNat]; simp

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal
namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

theorem ae_success (a : TapeDraw w S) : ∀ᵐ ω ∂DynBrooks.coinMeasure w, ω∈a.successes Set.univ := by
  let : IsProbabilityMeasure (DynBrooks.coinMeasure w) := by unfold DynBrooks.coinMeasure; infer_instance
  apply (mem_ae_iff_prob_eq_one (a.successes_law Set.univ).1).mpr
  rw [(a.successes_law Set.univ).2]
  simp [unifProb,Fintype.card_ne_zero]

theorem value_law (a : TapeDraw w S) (E : Set S) :
    MeasurableSet (a.value ⁻¹' E) ∧ DynBrooks.coinMeasure w (a.value ⁻¹' E)=
      ENNReal.ofReal (unifProb (fun x => x∈E)) := by
  classical
  have heq (ω : Tape w) (h : ω ∈ a.successes Set.univ) : a.value ω ∈ E ↔ ω ∈ a.successes E := by
    obtain ⟨x,_,k,done⟩ := (mem_successes a _ _).mp h
    simp [mem_successes,value,done]
  have none (ω : Tape w) (h : ω ∉ a.successes Set.univ) : a.read ω=none := by
    obtain g | ⟨⟨x,k⟩,g⟩:=Option.eq_none_or_eq_some (a.read ω)
    · exact g
    · exact False.elim (h ((mem_successes a _ _).mpr ⟨x,Set.mem_univ _,k,g⟩))
  have fail (ω : Tape w) (h : ω∉a.successes Set.univ) : ω ∉ a.successes E := by
    simp [mem_successes,none ω h]
  have ms : MeasurableSet (a.value ⁻¹' E) := by
    by_cases hd : default∈E
    · have eqn : a.value ⁻¹' E=a.successes E∪(a.successes Set.univ)ᶜ := by
        ext ω; by_cases h : ω∈a.successes Set.univ
        · simpa [h] using heq ω h
        · simp [h,value,none ω h,hd]
      rw [eqn]; exact (a.successes_law E).1.union (a.successes_law _).1.compl
    · have eqn : a.value ⁻¹' E=a.successes E := by
        ext ω; by_cases h : ω∈a.successes Set.univ
        · exact heq _ h
        · simp [value,none ω h,hd,fail ω h]
      rw [eqn]; exact (a.successes_law E).1
  refine ⟨ms,Eq.trans (measure_congr ?_) (a.successes_law E).2⟩
  filter_upwards [a.ae_success] with ω h
  exact propext (heq ω h)

end TapeDraw
end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof.TapeDraw

variable {w : ℕ} {S : Type*} [Fintype S]

theorem vector_read_succ (a : TapeDraw w S) (n : ℕ) (ω : Tape w) :
    (a.vector (n+1)).read ω = match a.read ω with
    | none => none
    | some (s,k) => ((a.vector n).read (afterWords k ω)).map
        (fun (v,l) => (Fin.cons s v,k+l)) := by
  obtain h | ⟨⟨s,k⟩,h⟩ := Option.eq_none_or_eq_some (a.read ω)
  · simp [vector,prod,prodRead,recode,h]
  · obtain g | ⟨⟨v,l⟩,g⟩ := Option.eq_none_or_eq_some ((a.vector n).read (afterWords k ω))
    · simp [vector,prod,prodRead,recode,h,g]
    · simp [vector,prod,prodRead,recode,h,g]
      rfl

end ExactPatternStream.ImplementationProof.TapeDraw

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

/- Stage.SeedVectorInline -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92SeedVectorInline_test_prefix {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (j : ℕ) (hj : j≤4) :
    run P ω (atBase b c) j = atBase b (run sampleWord ω c j) := by
  have h0 : P[b]?=some (.coin 3) := code 0 (by decide)
  have h1 : P[b+1]?=some (.udiv 4 3 1) := code 1 (by decide)
  have h2 : P[b+2]?=some (.sub 4 4 2) := code 2 (by decide)
  have h3 : P[b+3]?=some (.bltz 4 (b+5)) := code 3 (by decide)
  interval_cases j <;>
    simp [run,Function.iterate_succ_apply',step,atBase,Config.assign,sampleWord,pc,h0,h1,h2,h3,
      Nat.add_assoc]
  split <;> rfl

private theorem lemma92SeedVectorInline_field_attempt_inline {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1) :
    run P ω c 4=afterAttempt c (ω c.coinPos) (if (ω c.coinPos).toNat<(c.mem 1).toNat then b+5 else b+4) := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have eqn := lemma92SeedVectorInline_test_prefix code ω c₀ rfl 4 le_rfl
  rw [lift,word_attempt ω c₀ rfl hp unit] at eqn
  rw [eqn]
  by_cases h : (ω c.coinPos).toNat<(c.mem 1).toNat <;>
    simp [c₀,atBase,afterAttempt,Config.assign,h]

private theorem lemma92SeedVectorInline_field_reject_inline {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1)
    (reject : (c.mem 1).toNat≤(ω c.coinPos).toNat) :
    run P ω c 5=afterAttempt c (ω c.coinPos) b := by
  have jump : P[b+4]?=some (.jmp b) := code 4 (by decide)
  rw [show 5=4+1 by rfl,run_succ,lemma92SeedVectorInline_field_attempt_inline code ω c pc hp unit,if_neg (Nat.not_lt_of_ge reject)]
  simp [step,afterAttempt,Config.assign,jump]

private theorem lemma92SeedVectorInline_attempt_foot {w b : ℕ} (c : Config w) (x : BitVec w) :
    (afterAttempt c x b).written ∪ {3,4,5} ⊆ c.written∪{3,4,5} := by
  intro a ha
  simpa [afterAttempt,Config.assign,Finset.mem_union,or_assoc,or_left_comm,or_comm] using ha

private theorem lemma92SeedVectorInline_within_attempt {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (j : ℕ) (hj : j≤4) :
    (run P ω c j).written ⊆ c.written ∪ {3,4,5} := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have h := lemma92SeedVectorInline_test_prefix code ω c₀ rfl j hj
  rw [lift] at h
  rw [h]
  exact sampler_registers ω c₀ j

private theorem lemma92SeedVectorInline_run_field_until {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (t : ℕ) (c : Config w) (pc : c.pc=b)
    (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1)
    (no : ∀ j< t, (c.mem 1).toNat≤(ω (c.coinPos+j)).toNat)
    (yes : (ω (c.coinPos+t)).toNat<(c.mem 1).toNat) :
    let d:=run P ω c (5*t+4)
    d.pc=b+5 ∧ d.mem 3=ω (c.coinPos+t) ∧ d.coinPos=c.coinPos+t+1 ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → d.mem a=c.mem a) ∧
      ∀ j≤5*t+4, (run P ω c j).written ⊆ c.written ∪ {3,4,5} := by
  induction t generalizing c with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at yes ⊢
    rw [lemma92SeedVectorInline_field_attempt_inline code ω c pc hp unit,if_pos yes]
    refine ⟨rfl,?_,rfl,rfl,rfl,?_,lemma92SeedVectorInline_within_attempt code ω c pc⟩
    · simp [afterAttempt,Config.assign]
    · intro a h3 h4; simp [afterAttempt,Config.assign,Function.update_of_ne,h3,h4]
  | succ t ih =>
    let c' := afterAttempt c (ω c.coinPos) b
    have step5 : run P ω c 5=c' :=
      lemma92SeedVectorInline_field_reject_inline code ω c pc hp unit (by simpa using no 0 (Nat.zero_lt_succ _))
    have one : c'.mem 1=c.mem 1 := by simp [c',afterAttempt,Config.assign]
    have two : c'.mem 2=1 := by simp [c',afterAttempt,Config.assign,unit]
    have idx (j : ℕ) : c'.coinPos+j=c.coinPos+(j+1) := by change c.coinPos+1+j=_; omega
    obtain ⟨q,val,pos,inn,out,mem,foot⟩:=ih c' rfl (one ▸ hp) two
      (fun j hj => by rw [idx,one]; exact no (j+1) (by omega)) (by rw [idx,one]; exact yes)
    have len : 5*(t+1)+4=5+(5*t+4) := by omega
    have main : run P ω c (5*(t+1)+4)=run P ω c' (5*t+4) := by rw [len,run_add,step5]
    simp only [main]
    refine ⟨q,?_,?_,inn,out,?_,?_⟩
    · simpa only [idx] using val
    · rw [pos,idx]
    · intro a h3 h4; rw [mem a h3 h4]
      simp [c',afterAttempt,Config.assign,Function.update_of_ne,h3,h4]
    · intro j hj
      by_cases small : j≤4
      · exact lemma92SeedVectorInline_within_attempt code ω c pc j small
      · have bound : c'.written∪{3,4,5} ⊆ c.written∪{3,4,5} := lemma92SeedVectorInline_attempt_foot c _
        rw [show j=5+(j-5) by omega,run_add,step5]
        exact (foot (j-5) (by omega)).trans bound

theorem inline_field_read {P : Program} {b p w : ℕ} [NeZero p] (code : HasFieldCode P b)
    (fit : p≤2^w) (hp : 2≤ p) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (modulus : (c.mem 1).toNat=p) (unit : c.mem 2=1)
    (x : ZMod p) (k : ℕ) (done : TapeDraw.readWord (fieldWord p w fit) (afterWords c.coinPos ω)=some (x,k)) :
    let steps:=5*(k-1)+4
    let d:=run P ω c steps
    d.pc=b+5 ∧ (d.mem 3).toNat=x.val ∧ d.coinPos=c.coinPos+k ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → d.mem a=c.mem a) ∧
      ∀ j ≤ steps, (run P ω c j).written ⊆ c.written∪{3,4,5} := by
  obtain ⟨t,rfl,early,got⟩:=(TapeDraw.readWord_iff _ _ _ _).mp done
  rw [field_range] at early
  change ω (c.coinPos+t)=fieldWord p w fit x at got
  have value : (ω (c.coinPos+t)).toNat=x.val := by
    rw [got]; exact Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le fit)
  obtain ⟨q,hv,hpos,inn,out,mem,foot⟩:=lemma92SeedVectorInline_run_field_until code ω t c pc (modulus ▸ hp) unit
    (fun j hj => by rw [modulus]; exact Nat.le_of_not_gt (early j hj))
    (by rw [modulus,value]; exact ZMod.val_lt _)
  simp only [Nat.add_sub_cancel] 
  exact ⟨q,hv ▸ value,by omega,inn,out,mem,foot⟩

end ExactPatternStream.ImplementationProof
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
  | zero => simp
  | succ t ih => rw [run_succ]; exact (lemma92PartialCompletion_cursor_step Q ω _).trans (by omega)

theorem run_coin_prefix {w : ℕ} (Q : Program) (ω η : ℕ → BitVec w) (c : Config w)
    (t : ℕ) (same : ∀ i< c.coinPos+t, η i=ω i) : run Q η c t=run Q ω c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,run_succ,ih (fun i hi => same i (by omega))]
    exact lemma92PartialCompletion_step_coin_stable Q ω η _ (same _ (by have := lemma92PartialCompletion_cursor_run Q ω c t; omega))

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

end ExactPatternStream.MachineProof
end

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem fieldPair_iff {p w : ℕ} [NeZero p] (fit : p≤2^w) (ω : Tape w)
    (x y : ZMod p) (k : ℕ) :
    (fieldPair p w fit).read ω=some ((x,y),k) ↔ ∃ l m,
      TapeDraw.readWord (fieldWord p w fit) ω=some (x,l) ∧
      TapeDraw.readWord (fieldWord p w fit) (afterWords l ω)=some (y,m) ∧ k=l+m := by
  let read:=TapeDraw.readWord (fieldWord p w fit)
  obtain h | ⟨⟨a,l⟩,h⟩ := Option.eq_none_or_eq_some (read ω)
  · simp [fieldPair,TapeDraw.prod,TapeDraw.prodRead,TapeDraw.word,←show read=TapeDraw.readWord _ from rfl,h]
  obtain g | ⟨⟨b,m⟩,g⟩ := Option.eq_none_or_eq_some (read (afterWords l ω))
  · simp [fieldPair,TapeDraw.prod,TapeDraw.prodRead,TapeDraw.word,←show read=TapeDraw.readWord _ from rfl,h,g]
  · simp [fieldPair,TapeDraw.prod,TapeDraw.prodRead,TapeDraw.word,←show read=TapeDraw.readWord _ from rfl,h,g,and_assoc,eq_comm]

theorem pair_run {P : Program} {p w b : ℕ} [NeZero p] (code : HasPairCode P b)
    (fit : p≤2^w) (hp : 2≤ p) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (modulus : (c.mem 1).toNat=p) (unit : c.mem 2=1) (zero : c.mem 11=0)
    (x y : ZMod p) (k : ℕ)
    (done : (fieldPair p w fit).read (afterWords c.coinPos ω)=some ((x,y),k)) :
    ∃ d, Reach P ω c d ∧ d.pc=b+11 ∧ (d.mem 12).toNat=x.val ∧ (d.mem 3).toNat=y.val ∧
      d.coinPos=c.coinPos+k ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → a≠12 → d.mem a=c.mem a) ∧
      d.written⊆c.written∪{3,4,5,12} := by
  obtain ⟨l,m,hl,hm,rfl⟩ := (fieldPair_iff fit _ _ _ _).mp done
  let t:=5*(l-1)+4
  let f:=run P ω c t
  obtain ⟨fpc,fval,fpos,fin,fout,frame,foot⟩ := inline_field_read code.first fit hp ω c pc modulus unit x l hl
  change f.pc=b+5 at fpc
  change (f.mem 3).toNat=x.val at fval
  change f.coinPos=c.coinPos+l at fpos
  change ∀ a, a≠3 → a≠4 → f.mem a=c.mem a at frame
  have copy : f.mem 11=0 := (frame 11 (by decide) (by decide)).trans zero
  let g:=f.assign 12 (f.mem 3)
  have next : step P ω f=g := by simp [step,fpc,code.save,copy,g]
  have gpc : g.pc=b+6 := by change f.pc+1=_; rw [fpc]
  have gframe (a : ℕ) (h3 : a≠3) (h4 : a≠4) (h12 : a≠12) : g.mem a=c.mem a := by
    simp [g,Config.assign,Function.update_of_ne,h12,frame a h3 h4]
  have hmod : (g.mem 1).toNat=p := by rw [gframe 1 (by decide) (by decide) (by decide),modulus]
  have shift : afterWords g.coinPos ω=afterWords l (afterWords c.coinPos ω) := by
    change afterWords f.coinPos ω=_
    rw [fpos]
    ext i; simp [afterWords,Nat.add_assoc]
  rw [←shift] at hm
  let s:=5*(m-1)+4
  let d:=run P ω g s
  obtain ⟨q,val,pos,inn,out,keep,bound⟩:=inline_field_read code.second fit hp ω g gpc hmod
    ((gframe 2 (by decide) (by decide) (by decide)).trans unit) y m hm
  have c2g : Reach P ω c g := (show Reach P ω c f from ⟨t,rfl⟩).trans (Reach.one next)
  refine ⟨d,c2g.trans ⟨s,rfl⟩,by simpa [Nat.add_assoc] using q,?_,val,?_,inn.trans fin,out.trans fout,?_,?_⟩
  · rw [show d.mem 12=g.mem 12 from keep 12 (by decide) (by decide)]
    simpa [g,Config.assign] using fval
  · change d.coinPos=g.coinPos+m at pos
    change d.coinPos=c.coinPos+(l+m)
    rw [pos,show g.coinPos=c.coinPos+l from fpos,Nat.add_assoc]
  · intro a h3 h4 h12; exact (keep a h3 h4).trans (gframe a h3 h4 h12)
  · have left : f.written⊆c.written∪{3,4,5} := foot t le_rfl
    have right : d.written⊆g.written∪{3,4,5} := bound s le_rfl
    intro a ha; specialize right ha
    change a∈insert 12 f.written ∪ {3,4,5} at right
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at right ⊢
    rcases right with (h|h)|h
    · tauto
    · have z:=left h
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at z
      tauto
    · tauto

end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof.SeedRow

theorem digit_lt {p : ℕ} [NeZero p] (xy : ZMod p × ZMod p) : digit xy< p*p := by
  have a:=ZMod.val_lt xy.1
  have b:= Nat.mul_le_mul_right p (show xy.2.val+1≤ p from ZMod.val_lt _)
  dsimp [digit]; nlinarith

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

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem View.frame {w p g n k : ℕ} {s : Packed} {c d : Config w} (h : View c p g n k s)
    (same : ∀ a, a≠3 → a≠4 → a≠12 → a≠17 → d.mem a=c.mem a) : View d p g n k s := by
  constructor
  all_goals first
    | rw [same _ (by decide) (by decide) (by decide) (by decide)]; first
        | exact h.modulus | exact h.unit | exact h.todo | exact h.save | exact h.addr
        | exact h.left | exact h.group | exact h.active | exact h.zero | exact h.radix
    | intro a ha; rw [same _ (by omega) (by omega) (by omega) (by omega)]; exact h.heap _ ha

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

theorem test_count {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w)
    (pc : c.pc=0) (h : View c p g n k s) (hw : 0< w) (cap : 2*n<2^w) :
    run code ω c 2=tested c 5 (if n=0 then 31 else 2) := by
  have flag:=signed_zero (c.mem 5) hw (h.todo ▸ cap)
  by_cases z : n=0 <;> simp [tested,run,Function.iterate_succ_apply',step,Config.assign,code,
      pc,h.unit,flag,h.todo,z]

theorem test_keep {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w)
    (pc : c.pc=13) (h : View c p g n k s) (hw : 0< w) (cap : 2*k<2^w) :
    run code ω c 2=tested c 6 (if k=0 then 29 else 15) := by
  have flag:=signed_zero (c.mem 6) hw (h.save ▸ cap)
  by_cases z : k=0 <;> simp [tested,run,Function.iterate_succ_apply',step,Config.assign,code,
      pc,h.unit,flag,h.save,z]

theorem tested_view {w p g n k : ℕ} {s : Packed} (c : Config w) (r target : ℕ)
    (h : View c p g n k s) : View (tested c r target) p g n k s := by
  apply h.frame
  intro a _ _ _ neq; simp [tested,Config.assign,Function.update_of_ne,neq]

theorem count_down {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w)
    (pc : c.pc=29) (h : View c p g (n+1) k s) (hw : 0< w) :
    run code ω c 2=decremented c ∧ View (decremented c) p g n k s := by
  constructor
  · simp [decremented,run,Function.iterate_succ_apply',step,Config.assign,code,pc]
  · obtain ⟨modulus,unit,todo,save,addr,left,group,active,zero,radix,heap⟩:=h
    have one : (c.mem 2).toNat=1 := by simp [unit,BitVec.toNat_one hw]
    have lower : c.mem 2≤ c.mem 5 := by rw [BitVec.le_def,one,todo]; omega
    have down : (c.mem 5-c.mem 2).toNat=n := by rw [BitVec.toNat_sub_of_le lower,todo,one]; omega
    constructor
    · simpa [decremented,Config.assign] using modulus
    · simpa [decremented,Config.assign] using unit
    · simpa only [decremented,Config.assign,Function.update_self] using down
    · simpa [decremented,Config.assign] using save
    · simpa [decremented,Config.assign] using addr
    · simpa [decremented,Config.assign] using left
    · simpa [decremented,Config.assign] using group
    · simpa [decremented,Config.assign] using active
    · simpa [decremented,Config.assign] using zero
    · simpa [decremented,Config.assign] using radix
    · intro a ha; simpa [decremented,Config.assign,Function.update_of_ne (by omega : a≠5)] using heap a ha

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem store_steps {w : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=15) (ha : 18≤(c.mem 7).toNat) :
    run code ω c 7=committed c := by
  have h2 : 2≠(c.mem 7).toNat := by omega
  have h6 : 6≠(c.mem 7).toNat := by omega
  have h8 : 8≠(c.mem 7).toNat := by omega
  simp [run,Function.iterate_succ_apply',step,code,Config.assign,committed,pc,h2,h6,h8]

private theorem lemma92SeedRow_nat_mul_add {w : ℕ} (a b d : BitVec w) (cap : a.toNat*b.toNat+d.toNat<2^w) :
    (a*b+d).toNat=a.toNat*b.toNat+d.toNat := by
  simp [BitVec.toNat_add,BitVec.toNat_mul,Nat.mod_eq_of_lt cap,
    Nat.mod_eq_of_lt (by omega : a.toNat*b.toNat<2^w)]

theorem stored_view {w p g n k : ℕ} [NeZero p] {s : Packed} (c : Config w)
    (h : View c p g n (k+1) s) (x y : ZMod p) (hx : (c.mem 12).toNat=x.val)
    (hy : (c.mem 3).toNat=y.val) (ha : 18≤ s.addr) (hw : 0< w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (cap : (p*p)^g≤2^w) :
    View (committed c) p g n k (mid s (p*p) (digit (x,y))) := by
  have radixPos : 0< p*p := Nat.mul_pos (NeZero.pos p) (NeZero.pos p)
  have dig := digit_lt (x,y)
  have rle : p*p≤2^w := calc
    p*p ≤ (p*p)^g := Nat.le_self_pow (by omega) _
    _ ≤ _ := cap
  have newSmall := (s.push_value hu hv dig).1.trans_le
    ((Nat.pow_le_pow_right radixPos hu).trans cap)
  let d:=c.mem 3*c.mem 1+c.mem 12
  let v:=c.mem 10*c.mem 16+d
  have dv : d.toNat=digit (x,y) := by
    change (c.mem 3*c.mem 1+c.mem 12).toNat=_
    rw [lemma92SeedRow_nat_mul_add _ _ _ (by rw [hy,h.modulus,hx]; exact dig.trans_le rle),hy,h.modulus,hx]
    rfl
  have vv : v.toNat=s.value*(p*p)+digit (x,y) := by
    change (c.mem 10*c.mem 16+d).toNat=_
    rw [lemma92SeedRow_nat_mul_add _ _ _ (by rw [h.active,h.radix,dv]; exact newSmall),h.active,h.radix,dv]
  have one : (c.mem 2).toNat=1 := by simp [h.unit,BitVec.toNat_one hw]
  have dec (a : BitVec w) (lo : 0< a.toNat) : (a-c.mem 2).toNat=a.toNat-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one]; omega),one]
  have addrNe (a : ℕ) (lo : a<18) : a≠(c.mem 7).toNat := by rw [h.addr]; omega
  have h5:=addrNe 5 (by decide); have h1:=addrNe 1 (by decide); have h2:=addrNe 2 (by decide)
  have h7:=addrNe 7 (by decide); have h9:=addrNe 9 (by decide); have h10:=addrNe 10 (by decide)
  have h11:=addrNe 11 (by decide); have h16:=addrNe 16 (by decide)
  have ds := dec (c.mem 6) (by rw [h.save]; omega)
  have dl := dec (c.mem 8) (by rw [h.left]; omega)
  have value : (c.mem 10*c.mem 16+(c.mem 3*c.mem 1+c.mem 12)).toNat=s.value*(p*p)+digit (x,y) := vv
  constructor
  · simpa [committed,h1] using h.modulus
  · simpa [committed,h2] using h.unit
  · simpa [committed,h5] using h.todo
  · simp [committed,ds,h.save]
  · simpa [committed,h7,mid] using h.addr
  · simp [committed,dl,h.left,mid]; omega
  · simpa [committed,h9] using h.group
  · simp [committed,h10,value,mid]
  · simpa [committed,h11] using h.zero
  · simpa [committed,h16] using h.radix
  · intro a big
    have a8 : a≠8 := by omega
    have a6 : a≠6 := by omega
    have a10 : a≠10 := by omega
    have a15 : a≠15 := by omega
    by_cases eqn : a=(c.mem 7).toNat
    · subst a
      have n8 : s.addr≠8 := by omega
      have n6 : s.addr≠6 := by omega
      simp [committed,mid,value,h.addr,n8,n6]
    · have ne : a≠s.addr := h.addr ▸ eqn
      simp [committed,a8,a6,mid,Function.update_of_ne,eqn,ne,a10,a15,h.heap _ big]

theorem post_store {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w) (d : ℕ)
    (h : View c p g n k (mid s (p*p) d)) (pc : c.pc=22) (hw : 0< w) (hu : s.used< g)
    (size : 2*g<2^w) (addrCap : s.addr+1<2^w) :
    ∃ e, Reach code ω c e ∧ e.pc=29 ∧ View e p g n k (s.push g (p*p) d) ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      e.written⊆c.written∪Finset.range 18 := by
  have left : (c.mem 8).toNat=g-(s.used+1) := h.left
  have test:=signed_zero (c.mem 8) hw (by omega)
  by_cases full : s.used+1=g
  · let e:=reset (tested c 8 25) 29
    have z : (c.mem 8).toNat=0 := by omega
    have endAt : run code ω c 6=e := by
      simp [e,reset,tested,run,Function.iterate_succ_apply',step,code,Config.assign,pc,h.unit,test,z]
    have st : s.push g (p*p) d =
        {mid s (p*p) d with addr:=s.addr+1,used:=0,value:=0} := by simp [Packed.push,mid,full]
    refine ⟨e,⟨6,endAt⟩,rfl,?_,rfl,rfl,rfl,?_⟩
    · rw [st]
      obtain ⟨modulus,unit,todo,save,addr,l,group,active,zero,radix,heap⟩:=h
      have addr0 : (c.mem 7).toNat=s.addr:=addr
      constructor <;> simp [e,reset,tested,Config.assign,modulus,unit,todo,save,addr0,l,group,active,zero,
        radix,mid,BitVec.toNat_add,BitVec.toNat_one hw,Nat.mod_eq_of_lt addrCap]
      intro a ha
      simp [Function.update_of_ne (by omega : a≠10),Function.update_of_ne (by omega : a≠8),
        Function.update_of_ne (by omega : a≠7),Function.update_of_ne (by omega : a≠17)]
      exact heap _ ha
    · simp [e,reset,tested,Config.assign,Finset.insert_subset_iff]
  · let e:=tested c 8 29
    have z : (c.mem 8).toNat≠0 := by omega
    have endAt : run code ω c 3=e := by
      simp [e,tested,run,Function.iterate_succ_apply',step,code,Config.assign,pc,h.unit,test,z]
    have st : s.push g (p*p) d=mid s (p*p) d := by simp [Packed.push,mid,full]
    refine ⟨e,⟨3,endAt⟩,rfl,st ▸ tested_view c 8 29 h,rfl,rfl,rfl,?_⟩
    simp [e,tested,Config.assign,Finset.insert_subset_iff]

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof MeasureTheory
open scoped ENNReal

private theorem lemma92SeedRow_pair_code : HasPairCode code 2 := by
  refine ⟨?_,rfl,?_⟩ <;> intro i hi <;> interval_cases i <;> rfl

private theorem lemma92SeedRow_round {w p g n k : ℕ} [NeZero p] (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (s : Packed) (h : View c p g (n+1) k s)
    (keep : k≤ n+1) (cnt : 2*(n+1)<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr) (acap : s.addr+1<2^w)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R) (dest : s.addr∈R) (old : c.written⊆R)
    (xy : ZMod p×ZMod p) (l : ℕ) (read : (fieldPair p w fit).read (afterWords c.coinPos ω)=some (xy,l)) :
    ∃ e, Reach code ω c e ∧ e.pc=0 ∧ View e p g n (k-1) (advance s k g (p*p) (digit xy)) ∧
      e.coinPos=c.coinPos+l ∧ e.input=c.input ∧ e.output=c.output ∧ e.written⊆R := by
  obtain ⟨x,y⟩:=xy
  have hw : 0< w := by by_contra! hz; rw [show w=0 by omega,pow_zero] at cnt; omega
  let h0:=tested c 5 2
  have run0 : Reach code ω c h0 := ⟨2,by simpa [h0] using test_count ω c pc h hw cnt⟩
  have v0:=tested_view c 5 2 h
  obtain ⟨f,first,fpc,xval,yval,fpos,fin,fout,frame,charged⟩:=pair_run lemma92SeedRow_pair_code fit hp ω h0 rfl
    v0.modulus v0.unit v0.zero x y l read
  have vf : View f p g (n+1) k s := v0.frame (fun a h3 h4 h12 _ => frame a h3 h4 h12)
  have fwi : f.written⊆R := charged.trans (Finset.union_subset
    (Finset.insert_subset (fixed 17 (by decide)) old)
    (by simp [Finset.insert_subset_iff,fixed 3 (by decide),fixed 4 (by decide),fixed 5 (by decide),fixed 12 (by decide)]))
  have toF:=run0.trans first
  obtain ⟨z,toZ,zpc,vz,zpos,zin,zout,zwi⟩ : ∃ z, Reach code ω f z ∧ z.pc=29 ∧
      View z p g (n+1) (k-1) (advance s k g (p*p) (digit (x,y))) ∧
        z.coinPos=f.coinPos ∧ z.input=f.input ∧ z.output=f.output ∧ z.written⊆R := by
    cases k with
    | zero =>
      let z:=tested f 6 29
      exact ⟨z,⟨2,by simpa [z] using test_keep ω f fpc vf hw (by omega)⟩,rfl,
        tested_view _ _ _ vf,rfl,rfl,rfl,Finset.insert_subset (fixed 17 (by decide)) fwi⟩
    | succ k =>
      let z:=tested f 6 15
      have reach : Reach code ω f z := ⟨2,by simpa [z] using test_keep ω f fpc vf hw (by omega)⟩
      have view:=tested_view f 6 15 vf
      have z12 : (z.mem 12).toNat=x.val := by simpa [z,tested,Config.assign] using xval
      have z3 : (z.mem 3).toNat=y.val := by simpa [z,tested,Config.assign] using yval
      have stored : Reach code ω z (committed z) := ⟨7,store_steps ω z rfl (by rw [view.addr]; exact ha)⟩
      have midView:=stored_view z view x y z12 z3 ha hw hu hv cap
      obtain ⟨e,post,ePC,eView,ii,oo,cc,bound⟩:=post_store ω (committed z) (digit (x,y)) midView rfl hw hu hg acap
      refine ⟨e,(reach.trans stored).trans post,ePC,by simpa [advance] using eView,cc,ii,oo,?_⟩
      apply bound.trans (Finset.union_subset ?_ (fun a ha => fixed a (Finset.mem_range.mp ha)))
      have zw : z.written⊆R:=Finset.insert_subset (fixed 17 (by decide)) fwi
      have storeAddr : (z.mem 7).toNat=s.addr := view.addr
      simpa [committed,Finset.insert_subset_iff,storeAddr,dest,fixed 8 (by decide),fixed 6 (by decide),
        fixed 10 (by decide),fixed 15 (by decide)] using zw
  obtain ⟨last,view⟩:=count_down ω z zpc vz hw
  exact ⟨decremented z,((toF.trans toZ).trans ⟨2,last⟩),rfl,view,zpos.trans fpos,zin.trans fin,
    zout.trans fout,Finset.insert_subset (fixed 5 (by decide)) zwi⟩

theorem continue_row {w p g : ℕ} [NeZero p] (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (n k : ℕ) (c : Config w) (pc : c.pc=0) (s : Packed) (h : View c p g n k s)
    (keep : k≤ n) (cnt : 2*n<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R)
    (room : ∀ a, s.addr≤ a → g*a≤ g*s.addr+s.used+k → a∈R ∧ a+1<2^w)
    (old : c.written⊆R) (v : Fin n→ZMod p×ZMod p) (l : ℕ)
    (done : ((fieldPair p w fit).vector n).read (afterWords c.coinPos ω)=some (v,l)) :
    ∃ d, Reach code ω c d ∧ d.pc=31 ∧ View d p g 0 0 (kept s g k (List.ofFn v)) ∧
      d.coinPos=c.coinPos+l ∧ d.input=c.input ∧ d.output=c.output ∧ d.written⊆R := by
  induction n generalizing k c s l with
  | zero =>
    obtain rfl : k=0 := by omega
    have hw : 0< w := by by_contra! hz; rw [show w=0 by omega,pow_zero] at hg; omega
    have val : l=0 := by simpa [TapeDraw.vector,TapeDraw.unique] using congrArg (Option.map Prod.snd) done.symm
    subst l
    exact ⟨tested c 5 31,⟨2,by simpa using test_count ω c pc h hw cnt⟩,rfl,
      by simpa [kept] using tested_view c 5 31 h,by simp [tested,Config.assign],rfl,rfl,
      Finset.insert_subset (fixed 17 (by decide)) old⟩
  | succ n ih =>
    let a:=fieldPair p w fit
    rw [TapeDraw.vector_read_succ] at done
    cases first : a.read (afterWords c.coinPos ω) with
    | none => simp [a] at first; simp [first] at done
    | some u =>
      obtain ⟨xy,l1⟩:=u
      change (fieldPair p w fit).read _=_ at first
      simp only [first] at done
      cases tail : (a.vector n).read (afterWords l1 (afterWords c.coinPos ω)) with
      | none => change ((fieldPair p w fit).vector n).read _=_ at tail; simp [tail] at done
      | some zz =>
        obtain ⟨vs,l2⟩:=zz
        change ((fieldPair p w fit).vector n).read _=_ at tail
        simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at done
        obtain ⟨rfl,rfl⟩:=done
        let s':=advance s k g (p*p) (digit xy)
        have cur:=room s.addr le_rfl (by omega)
        obtain ⟨e,re,pe,ve,pcursor,inp,out,wr⟩:=lemma92SeedRow_round fit hp ω c pc s h keep cnt hg cap hu hv ha cur.2 R fixed cur.1 old xy l1 first
        have next : s'.used< g ∧ s'.value<(p*p)^s'.used ∧ s.addr≤ s'.addr ∧
            g*s'.addr+s'.used+(k-1)≤ g*s.addr+s.used+k := by
          by_cases hk : k=0
          · simp [s',advance,hk,hu,hv]
          · have vv:=s.push_value hu hv (digit_lt xy)
            have pp:=s.push_pos (R:=p*p) (d:=digit xy) hu
            simp only [s',advance,if_neg hk]
            exact ⟨vv.2.1,vv.2.2,pp.2,by omega⟩
        have ts : afterWords e.coinPos ω=afterWords l1 (afterWords c.coinPos ω) := by
          rw [pcursor]; ext i; simp [afterWords,Nat.add_assoc]
        rw [←ts] at tail
        obtain ⟨d,ed,pd,vd,last,i,o,r⟩:=ih (k-1) e pe s' ve (by omega) (by omega) next.1 next.2.1
          (ha.trans next.2.2.1) (fun j hj bound => room j (next.2.2.1.trans hj) (bound.trans next.2.2.2)) wr vs l2 tail
        have eqn : kept s g k (List.ofFn (Fin.cons xy vs))=kept s' g (k-1) (List.ofFn vs) := by
          cases k <;> simp [s',advance,kept,List.ofFn_succ]
        exact ⟨d,re.trans ed,pd,eqn ▸ vd,by rw [last,pcursor,Nat.add_assoc],i.trans inp,o.trans out,r⟩

theorem completion_extension {w p n : ℕ} [NeZero p] (fit : p≤2^w) (P : Program)
    (ω : Tape w) (c : Config w) (t : ℕ) :
    ∃ (η : Tape w) (v : Fin n→ZMod p×ZMod p) (l : ℕ),
      ((fieldPair p w fit).vector n).read (afterWords c.coinPos η)=some (v,l) ∧
      ∀ j≤ t,run P η c j=run P ω c j := by
  let draw:=(fieldPair p w fit).vector n
  let E:=draw.successes Set.univ
  let μ:=DynBrooks.coinMeasure w
  let : IsProbabilityMeasure μ := by unfold μ DynBrooks.coinMeasure; infer_instance
  have full : μ E=1 := (mem_ae_iff_prob_eq_one (draw.successes_law Set.univ).1).mp draw.ae_success
  obtain ⟨tail,hE,same⟩:=extend_full_measure (afterWords c.coinPos ω) t E
    ⟨E,(draw.successes_law _).1,fun _ q => q,full.ge⟩
  obtain ⟨v,_,l,returned⟩:=(draw.mem_successes _ _).mp hE
  let η : Tape w:=fun j => if j< c.coinPos then ω j else tail (j-c.coinPos)
  have etail : afterWords c.coinPos η=tail := by ext j; simp [afterWords,η]
  refine ⟨η,v,l,by rw [etail]; exact returned,?_⟩
  intro j hj
  apply run_coin_prefix
  intro i hi; by_cases small : i< c.coinPos
  · simp [η,small]
  · have v:=same (i-c.coinPos) (by omega)
    simpa [η,small,afterWords,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using v

private theorem lemma92SeedRow_footprint_of_return {w p n : ℕ} [NeZero p] (fit : p≤2^w)
    (ω : Tape w) (c : Config w) (R : Finset ℕ)
    (finish : ∀ (η : Tape w) (v : Fin n→ZMod p×ZMod p) (l : ℕ),
      ((fieldPair p w fit).vector n).read (afterWords c.coinPos η)=some (v,l) →
      ∃ d, Reach code η c d ∧ d.pc=31 ∧ d.written⊆R) (t : ℕ) :
    (run code ω c t).written⊆R := by
  obtain ⟨η,v,l,done,eqn⟩:=completion_extension (n:=n) fit code ω c t
  obtain ⟨d,⟨u,atU⟩,exitPC,bound⟩:=finish η v l done
  rw [←eqn t le_rfl]
  rcases le_total t u with small|large
  · exact (PackedRAM.run_written_mono _ _ _ small).trans (atU ▸ bound)
  · have hold (j : ℕ) : run code η d j=d := by
      induction j with
      | zero => rfl
      | succ j ih => rw [run_succ,ih]; simp [step,exitPC,code]
    rw [show t=u+(t-u) by omega,run_add,atU,hold]; exact bound

theorem continue_all_clock {w p g n k : ℕ} [NeZero p] (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (s : Packed) (h : View c p g n k s)
    (keep : k≤ n) (cnt : 2*n<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R)
    (room : ∀ a, s.addr≤ a → g*a≤ g*s.addr+s.used+k → a∈R ∧ a+1<2^w)
    (old : c.written⊆R) (t : ℕ) :
    (run code ω c t).written⊆R := by
  apply lemma92SeedRow_footprint_of_return (n:=n) fit ω c _ _ t
  intro η v l done
  obtain ⟨d,r,pc,_,_,_,_,bound⟩:=continue_row fit hp η n k c pc s h keep cnt hg cap hu hv ha R fixed room old v l done
  exact ⟨d,r,pc,bound⟩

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

theorem seed_record_separation {base pairs group bits w : ℕ} :
    Disjoint (Finset.Icc base (base+pairs/group))
      (guardedRecordArea (recordsBaseAfterSeeds base pairs group) bits w) := by
  rw [Finset.disjoint_left]
  intro a seed record
  have le := (Finset.mem_Icc.mp seed).2
  have ge := (packed_area_interval.mp record).1
  unfold recordsBaseAfterSeeds at ge
  omega

end ExactPatternStream.PackedRAM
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

/- Stage.HashRoundCount -/
section
namespace ExactPatternStream.HashProof

theorem roundsD_two : roundsD 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le (s := {r | dNext^[r] 2 = 2})
  rfl

theorem roundsD_succ_step {d : ℕ} (h : 2 < d) :
    roundsD d = roundsD (dNext d) + 1 := by
  have hn : 2 ≤ dNext d := by unfold dNext; omega
  have witness : dNext^[roundsD (dNext d) + 1] d = 2 := by
    rw [Function.iterate_succ_apply, rounds_reach _ hn]
  have upper : roundsD d ≤ roundsD (dNext d) + 1 :=
    Nat.sInf_le (s := {r | dNext^[r] d = 2}) witness
  have atD := rounds_reach d (by omega)
  cases k : roundsD d with
  | zero => rw [k] at atD; change d = 2 at atD; omega
  | succ j =>
    rw [k, Function.iterate_succ_apply] at atD
    have lower : roundsD (dNext d) ≤ j :=
      Nat.sInf_le (s := {r | dNext^[r] (dNext d) = 2}) atD
    omega

end ExactPatternStream.HashProof
end

/- Stage.HashRoundCountRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks HashProof

private theorem lemma92HashRoundCountRAM_round_loop {w : ℕ} (ω : ℕ → BitVec w) (d : ℕ) (hd : 2 ≤ d)
    (cap : 2*d < 2^w) (three : 6 < 2^w) (j : ℕ) (c : Config w) (pc : c.pc=15)
    (dim : (c.mem 0).toNat=d) (unit : c.mem 1=1) (divisor : (c.mem 5).toNat=3)
    (cnt : c.mem 6=BitVec.ofNat w j) :
    let y := run hashRoundCountCode ω c (6*roundsD d+2)
    y.pc=21 ∧ y.mem 6=BitVec.ofNat w (j+roundsD d) := by
  induction d using Nat.strong_induction_on generalizing j c with
  | h d ih =>
    by_cases base : d=2
    · have sign : (c.mem 0-c.mem 5).msb=true := by
        rw [signed_compare _ _ (by omega) (by omega),dim,divisor,base]; decide
      simp [base,roundsD_two,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,sign,cnt]
    · have shrink : dNext d < d := by unfold dNext; omega
      have nextlo : 2 ≤ dNext d := by unfold dNext; omega
      have eqRound := roundsD_succ_step (show 2 < d by omega)
      have sign : (c.mem 0-c.mem 5).msb=false := by
        rw [signed_compare _ _ (by omega) (by omega),dim,divisor,decide_eq_false (by omega)]
      have quo : (c.mem 0/c.mem 5).toNat=d/3 := by rw [BitVec.toNat_udiv,dim,divisor]
      have red : (c.mem 0-(c.mem 0/c.mem 5)).toNat=dNext d := by
        rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,dim,quo]; omega),dim,quo]
        unfold dNext; omega
      let y := run hashRoundCountCode ω c 6
      have hstep : y.pc=15 ∧ (y.mem 0).toNat=dNext d ∧ y.mem 1=1 ∧
          (y.mem 5).toNat=3 ∧ y.mem 6=BitVec.ofNat w (j+1) := by
        simp [y,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,sign,red,unit,divisor,cnt,BitVec.ofNat_add]
      obtain ⟨pc',n',u',f',j'⟩ := hstep
      have finish := ih (dNext d) shrink nextlo (by omega) (j+1) y pc' n' u' f' j'
      dsimp only
      rw [show 6*roundsD d+2=6+(6*roundsD (dNext d)+2) by omega,run_add]
      exact ⟨finish.1,finish.2.trans (congrArg (BitVec.ofNat w) (by omega))⟩

theorem hash_round_count_machine {w L b : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=0) (len : (c.mem 0).toNat=L) (width : (c.mem 2).toNat=b)
    (room : 2*(L+b+4) < 2^w) :
    ∃ t, (run hashRoundCountCode ω c t).pc=21 ∧
      (run hashRoundCountCode ω c t).mem 6=BitVec.ofNat w (hashRounds L b) := by
  let a := run hashRoundCountCode ω c 4
  have setup : a.pc=4 ∧ (a.mem 0).toNat=L ∧ (a.mem 2).toNat=b ∧ a.mem 1=1 ∧
      a.mem 3=BitVec.ofNat w 2 ∧ a.mem 5=BitVec.ofNat w 3 ∧ a.mem 6=0 := by
    simp [a,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,len,width]
    exact ⟨(BitVec.ofNat_add 1 1).symm,by rw [← BitVec.ofNat_add 1 1]; exact (BitVec.ofNat_add 2 1).symm⟩
  obtain ⟨ap,alen,awid,au,atwo,athree,az⟩ := setup
  have two : (a.mem 3).toNat=2 := by rw [atwo,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have three : (a.mem 5).toNat=3 := by rw [athree,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  by_cases hl : L ≤ b
  · have sign : (a.mem 2-a.mem 0).msb=false := by
      rw [signed_compare _ _ (by omega) (by omega),awid,alen,decide_eq_false (by omega)]
    refine ⟨4+3,?_⟩
    rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
    simp [run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,ap,sign,az,hashRounds,hl]
  have sign : (a.mem 2-a.mem 0).msb=true := by
    rw [signed_compare _ _ (by omega) (by omega),awid,alen,decide_eq_true (by omega)]
  let y := run hashRoundCountCode ω a 2
  have prefixState : y.pc=7 ∧ (y.mem 0).toNat=L ∧ (y.mem 2).toNat=b ∧ y.mem 1=1 ∧
      (y.mem 3).toNat=2 ∧ (y.mem 5).toNat=3 ∧ y.mem 6=0 := by
    simp [y,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,ap,sign,alen,awid,au,two,three,az]
  obtain ⟨yp,ylen,ywid,yu,ytwo,ythree,yz⟩ := prefixState
  by_cases hb : b ≤ 3
  · have small : (y.mem 5-y.mem 2).msb=false := by
      rw [signed_compare _ _ (by omega) (by omega),ythree,ywid,decide_eq_false (by omega)]
    refine ⟨4+(2+3),?_⟩
    rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
    rw [run_add, ←show y=run hashRoundCountCode ω a 2 from rfl]
    simp [run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,yp,small,yz,hashRounds,hb]
  have large : (y.mem 5-y.mem 2).msb=true := by
    rw [signed_compare _ _ (by omega) (by omega),ythree,ywid,decide_eq_true (by omega)]
  let z := run hashRoundCountCode ω y 2
  have dispatch : z.pc=10 ∧ (z.mem 0).toNat=L ∧ (z.mem 2).toNat=b ∧ z.mem 1=1 ∧
      (z.mem 3).toNat=2 ∧ (z.mem 5).toNat=3 ∧ z.mem 6=0 := by
    simp [z,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,yp,large,ylen,ywid,yu,ytwo,ythree,yz]
  obtain ⟨zp,zlen,zwid,zu,ztwo,zthree,zz⟩ := dispatch
  let q := z.mem 2/z.mem 3
  let k := q-z.mem 1
  let u := z.mem 0+k
  have one : (z.mem 1).toNat=1 := by
    rw [zu]; change 1 % 2^w=1; apply Nat.mod_eq_of_lt; omega
  have hq : q.toNat=b/2 := by dsimp only [q]; rw [BitVec.toNat_udiv,zwid,ztwo]
  have hk : k.toNat=b/2-1 := by
    dsimp only [k]
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,hq,one]; omega),hq,one]
  have hu : u.toNat=L+(b/2-1) := by
    dsimp only [u]
    rw [BitVec.toNat_add,zlen,hk,Nat.mod_eq_of_lt (by omega)]
  have num : (u-z.mem 1).toNat=L+(b/2-1)-1 := by
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,hu,one]; omega),hu,one]
  have blocks : ((u-z.mem 1)/k).toNat=hashBlocks L b := by
    rw [BitVec.toNat_udiv,num,hk]; rfl
  let v := run hashRoundCountCode ω z 5
  have vStart : v.pc=15 ∧ (v.mem 0).toNat=hashBlocks L b ∧ v.mem 1=1 ∧
      (v.mem 5).toNat=3 ∧ v.mem 6=0 := by
    dsimp [u,k,q] at blocks
    rw [zu] at blocks
    simp [v,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,zp,zu,zthree,zz]
    simpa using blocks
  obtain ⟨vp,vD,vu,vthree,vz⟩ := vStart
  have blo := at_least_three_blocks (L:=L) (b:=b) (by omega) (by omega)
  have bound : hashBlocks L b ≤ L+(b/2-1)-1 := Nat.div_le_self _ _
  have finish := lemma92HashRoundCountRAM_round_loop ω (hashBlocks L b) (by omega) (by omega) (by omega) 0 v vp vD vu vthree vz
  refine ⟨4+(2+(2+(5+(6*roundsD (hashBlocks L b)+2)))),?_⟩
  rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
  rw [run_add, ←show y=run hashRoundCountCode ω a 2 from rfl]
  rw [run_add, ←show z=run hashRoundCountCode ω y 2 from rfl]
  rw [run_add]
  exact ⟨finish.1,by simpa [hashRounds,hl,hb] using finish.2⟩

end ExactPatternStream.MachineProof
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

theorem rounds_le_blocks {d : ℕ} (hd : 2≤ d) : roundsD d≤ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d=2
    · subst d
      exact (Nat.sInf_le (show (0:ℕ)∈{t | dNext^[t] 2=2} from rfl)).trans (by decide)
    have small : dNext d< d := by unfold dNext; omega
    have two : 2≤ dNext d := by unfold dNext; omega
    have hit:=HashProof.rounds_reach _ two
    have mem : roundsD (dNext d)+1∈{t | dNext^[t] d=2} := by
      change dNext^[roundsD (dNext d)+1] d=2; rwa [Function.iterate_succ_apply]
    exact (Nat.sInf_le mem).trans (by have:=ih _ small two; omega)

theorem hashRounds_le_length (L b : ℕ) : hashRounds L b≤ L := by
  unfold hashRounds
  split_ifs with h
  · omega
  · have hL : b< L := by omega
    have hb : 4≤ b := by omega
    have hr:=rounds_le_blocks (d:=hashBlocks L b) (by have:=HashProof.at_least_three_blocks hL hb; omega)
    apply hr.trans
    let w:=hashQ b-1
    have hw : 1≤ w := by dsimp [w,hashQ]; omega
    change (L+w-1)/w≤ L
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    have hh:=Nat.le_mul_of_pos_right L hw
    rw [Nat.succ_mul]; omega

theorem seed_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) {i : ℕ}
    (hi : i< topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) i
    L.i< P.length+2 ∧ hashRounds (L.g*levelBits σ P.length L.i) (hashB σ P.length)≤ blockLen σ P.length := by
  let L:=lvl (seededBuild P T ω) i
  have dim:=dimensions (seededF ω) (rawStr P) (rawStr T) i hi.le
  have hg:=(adjacent (seededF ω) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have hs : L.g≤ P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have hbits : levelBits σ P.length L.i≤ Nat.clog 2 (σ+2)+hashB σ P.length+bCnt σ P.length+2 := by
    unfold levelBits; split <;> omega
  refine ⟨?_,(hashRounds_le_length _ _).trans (Nat.mul_le_mul (show L.g≤ P.length+3 by omega) hbits)⟩
  change L.i< P.length+2
  rw [show L.i=i from dim.1]
  simpa [rawStr] using hi.trans_le dim.2.1

end ExactPatternStream.SoundProof
end

/- Stage.HashRoundCountPlaced -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92HashRoundCountPlaced_hash_count_frame {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    let d := run hashRoundCountCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 7 ≤ i → d.mem i=c.mem i) := by
  have one (z : Config w) : let a := step hashRoundCountCode ω z
      a.input=z.input ∧ a.output=z.output ∧ a.coinPos=z.coinPos ∧
      ∀ i, 7 ≤ i → a.mem i=z.mem i := by
    cases h : hashRoundCountCode[z.pc]? with
    | none => simp [step,h]
    | some ins =>
      have hx := List.mem_of_getElem? h
      simp only [hashRoundCountCode,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,h,Config.assign] <;> first
        | split <;> simp
        | intro i hi; apply Function.update_of_ne; omega
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨a,b,e,f⟩ := one (run hashRoundCountCode ω c t)
    rw [run_succ]
    exact ⟨a.trans ih.1,b.trans ih.2.1,e.trans ih.2.2.1,fun i h => (f i h).trans (ih.2.2.2 i h)⟩

private theorem lemma92HashRoundCountPlaced_hash_count_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run hashRoundCountCode ω c t).written ⊆ c.written∪Finset.range 7 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [hashRoundCountCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

theorem inline_hash_round_count {Q : Program} {entry w L b : ℕ}
    (code : AtBoundary Q hashRoundCountCode entry 21) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (len : (c.mem 0).toNat=L) (width : (c.mem 2).toNat=b)
    (room : 2*(L+b+4) < 2^w) :
    ∃ t, let z := run Q ω c t
      z.pc=entry+21 ∧ (z.mem 6).toNat=hashRounds L b ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ i, 7 ≤ i → z.mem i=c.mem i) ∧
      ∀ j ≤ t,(run Q ω c j).written ⊆ c.written∪Finset.range 7 := by
  let a := {c with pc:=0}
  have start : atBase entry a=c := by cases c; simp_all [a,atBase]
  obtain ⟨t,loc,count⟩ := hash_round_count_machine ω a rfl len width room
  let y := run hashRoundCountCode ω a t
  obtain ⟨s,finish,trace⟩ := inline_to_halt code (by decide) (by decide) ω a y ⟨t,rfl⟩ loc
  rw [start] at finish trace
  obtain ⟨input,output,cursor,frame⟩ := lemma92HashRoundCountPlaced_hash_count_frame ω a t
  have bound := SoundProof.hashRounds_le_length L b
  have small : (y.mem 6).toNat=hashRounds L b := by
    change ((run hashRoundCountCode ω a t).mem 6).toNat=_
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨s,?_⟩
  dsimp only
  rw [finish]
  refine ⟨congrArg (entry+·) loc,small,input,output,cursor,frame,?_⟩
  intro j hj
  rw [trace j hj]
  exact lemma92HashRoundCountPlaced_hash_count_writes ω a j

end ExactPatternStream.MachineProof
end

/- Stage.ProbeCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

private theorem lemma92ProbeCircuit_probe_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval probeOps m
    let eq:=eqWord (m 0) (m 1)
    z 10=m 3*(1-eq) ∧ z 1=m 1+(1-m 3)*(m 0-m 1) ∧ z 2=1+m 3*(m 2+eq-1) ∧ z 3=1 := by
  let eq := m 8 - ((m 0 ^^^ m 1)/(m 0 ^^^ m 1))
  have h10 : regEval probeOps m 10 = m 3*(m 8-eq) := rfl
  have h1 : regEval probeOps m 1 = m 1+(m 8-m 3)*(m 0-m 1) := rfl
  have h2 : regEval probeOps m 2 = m 8+m 3*(m 2+eq-m 8) := rfl
  have h3 : regEval probeOps m 3 = 1 := rfl
  simpa only [eq,one,eqWord] using And.intro h10 (And.intro h1 (And.intro h2 h3))

theorem probe_block {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (z : Config w)
    (code : ∀ i< probeOps.length,Q[z.pc+i]?=probeOps[i]?.map Assignment.instr)
    (enc : Label→BitVec w) (head u a : Label) (n : ℕ) (counting : Bool)
    (incoming : z.mem 0=enc a)
    (runSymbol : counting=true → z.mem 1=enc u) (cmp : counting=true → (enc a=enc u ↔ a=u))
    (count : counting=true → z.mem 2=BitVec.ofNat w n)
    (flag : z.mem 3=bitWord w counting) (one : z.mem 8=1) :
    let d:=run Q ω z probeOps.length
    let q:=if counting then Probe.counting head u n else .symbol head
    d.pc=z.pc+probeOps.length ∧ d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      d.written=z.written∪regCells probeOps ∧ d.mem 3=1 ∧
      match probeRead q a with
      | .counting _ s k => d.mem 10=0 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k
      | .fixed _ s k v => d.mem 10=1 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k ∧ z.mem 0=enc v
      | _ => False := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω probeOps z code
  obtain ⟨prom,sym,num,on⟩:=lemma92ProbeCircuit_probe_eval z.mem one
  dsimp only at prom sym num on ⊢
  refine ⟨pc,inp,out,coin,wr,by rw [mem];exact on,?_⟩
  rw [mem]
  have restore (x y : BitVec w) : y + (x-y) = x := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  cases counting with
  | false => simp [probeRead,prom,sym,num,incoming,flag,bitWord,restore]
  | true =>
    by_cases e : a=u <;>
      simp [probeRead,e,prom,sym,num,eqWord_correct,incoming,runSymbol rfl,cmp rfl,
        flag,bitWord,count rfl,BitVec.ofNat_add,restore] <;>
      exact BitVec.add_comm _ _

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_done_charge :
    regCells trainingDoneOps = ({1, 2, 3, 4, 5, 9, 10, 11, 12} : Finset ℕ) := by decide

private theorem lemma92TrainingProbeRAM_circuit_keep {w : ℕ} (ops : List Assignment) (m : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops m i = m i := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    have avoid : i ≠ op.dst ∧ i ∉ regCells ops := by
      simpa [regCells] using outside
    change regEval ops (op.apply m) i = m i
    rw [ih _ avoid.2]
    simp [Assignment.apply, avoid.1]

theorem training_done_inline {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (digest : ℕ × ZMod p) (oldLocked : Bool)
    (enc : Label → BitVec w) (head u incomingLabel : Label) (count : ℕ) (counting : Bool)
    (code : ∀ j < trainingDoneOps.length,
      Q[z.pc + j]? = trainingDoneOps[j]?.map Assignment.instr)
    (incoming : z.mem 0 = enc incomingLabel)
    (runSymbol : counting = true → z.mem 1 = enc u)
    (cmp : counting = true → (enc incomingLabel = enc u ↔ incomingLabel = u))
    (num : counting = true → z.mem 2 = BitVec.ofNat w count) (flag : z.mem 3 = bitWord w counting)
    (savedHead : z.mem 6 = enc head) (one : z.mem 8 = 1) :
    let d := run Q coins z trainingDoneOps.length
    let q := if counting then Probe.counting head u count else .symbol head
    let r := trainSink a (q, digest, oldLocked) (.done incomingLabel)
    d.pc = z.pc + trainingDoneOps.length ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      d.written = z.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = z.mem j) ∧
      d.mem 6 = enc head ∧ d.mem 3 = 1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 ∧
      match r.1 with
      | .counting g s n => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n
      | .fixed g s n v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n ∧ d.mem 0 = enc v
      | _ => False := by
  let mid := run Q coins z probeOps.length
  have pre : ∀ j < probeOps.length, Q[z.pc + j]? = probeOps[j]?.map Assignment.instr := by
    intro j hj
    rw [code j (by simp [trainingDoneOps]; omega)]
    simp [trainingDoneOps, List.getElem?_append_left hj]
  obtain ⟨_, _, _, _, _, setFlag, law⟩ :=
    probe_block Q coins z pre enc head u incomingLabel count counting incoming runSymbol cmp num flag one
  change mid.mem 3 = 1 at setFlag
  obtain ⟨pc, mem, inp, out, coin, written⟩ := reg_circuit Q coins trainingDoneOps z code
  obtain ⟨_, midMem, _, _, _, _⟩ := reg_circuit Q coins probeOps z pre
  let d := run Q coins z trainingDoneOps.length
  have keep (j : ℕ) (hj : j ∉ regCells trainingDoneOps) : d.mem j = z.mem j :=
    congrFun mem j |>.trans (lemma92TrainingProbeRAM_circuit_keep _ _ _ hj)
  have progressed (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) : d.mem j = mid.mem j := by
    rw [mem, midMem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval,
      Function.update_of_ne h4, Function.update_of_ne h5]
  have clear4 : d.mem 4 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have clear5 : d.mem 5 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have h6 : d.mem 6 = enc head := (keep 6 (by decide)).trans savedHead
  have h3 : d.mem 3 = 1 := (progressed 3 (by decide) (by decide)).trans setFlag
  dsimp only
  refine ⟨pc, inp, out, coin, written, keep, h6, h3, ?_⟩
  simp only [trainSink]
  refine ⟨clear4, by rw [ZMod.val_zero]; exact clear5, ?_⟩
  have dq : probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel =
      if counting then
        if incomingLabel = u then .counting head u (count+1) else .fixed head u count incomingLabel
      else .counting head incomingLabel 1 := by
    cases counting <;> simp [probeRead]
  change (match probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel with
    | .counting _ s k => mid.mem 10 = 0 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k
    | .fixed _ s k v => mid.mem 10 = 1 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k ∧ z.mem 0 = enc v
    | _ => False) at law
  rw [dq] at law ⊢
  have h10 := progressed 10 (by decide) (by decide)
  have h1 := progressed 1 (by decide) (by decide)
  have h2 := progressed 2 (by decide) (by decide)
  have h0 := keep 0 (by decide)
  cases counting with
  | false =>
    obtain ⟨off, symbol, n⟩ := law
    exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
  | true =>
    by_cases e : incomingLabel = u
    · simp only [if_true, if_pos e] at law ⊢
      obtain ⟨off, symbol, n⟩ := law
      exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
    · simp only [if_true, if_neg e] at law ⊢
      obtain ⟨on, symbol, n, v⟩ := law
      exact ⟨h10.trans on, h6, h1.trans symbol, h2.trans n, h0.trans v⟩

end ExactPatternStream.MachineProof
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

private theorem lemma92TrainingProbeState_active_training_probe {w : ℕ} (enc : Label → BitVec w) (c : Config w)
    (q : Probe) (incoming : Label) (active : q.locked = false)
    (rep : trainingProbeRep enc c q) (cmp : trainingProbeComparison enc incoming q) :
    ∃ (head u : Label) (n : ℕ) (counting : Bool),
      q = (if counting then .counting head u n else .symbol head) ∧
      c.mem 6 = enc head ∧ c.mem 3 = bitWord w counting ∧
      (counting = true → c.mem 1 = enc u) ∧
      (counting = true → c.mem 2 = BitVec.ofNat w n) ∧
      (counting = true → (enc incoming = enc u ↔ incoming = u)) := by
  cases q with
  | first => exact False.elim rep
  | symbol head =>
    refine ⟨head,default,0,false,rfl,rep.1,rep.2,?_,?_,?_⟩ <;> intro h <;> cases h
  | counting head u n =>
    exact ⟨head,u,n,true,rfl,rep.1,rep.2.1,fun _ => rep.2.2.1,fun _ => rep.2.2.2,fun _ => cmp⟩
  | fixed h u n v =>
    simp [Probe.locked] at active

theorem training_probe_transition {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (a : ZMod p) (q : ProbeAcc p) (enc : Label → BitVec w) (incoming : Label)
    (code : ∀ j < trainingDoneOps.length, Q[c.pc+j]? = trainingDoneOps[j]?.map Assignment.instr)
    (label : c.mem 0 = enc incoming) (unit : c.mem 8 = 1) (active : q.1.locked = false)
    (rep : trainingProbeRep enc c q.1) (cmp : trainingProbeComparison enc incoming q.1) :
    let d := run Q coins c trainingDoneOps.length
    let r := trainSink a q (.done incoming)
    d.pc = c.pc + trainingDoneOps.length ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      d.written = c.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = c.mem j) ∧
      trainingProbeRep enc d r.1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 := by
  obtain ⟨head,u,n,counting,eq,hd,flag,symbol,count,compare⟩ :=
    lemma92TrainingProbeState_active_training_probe enc c q.1 incoming active rep cmp
  obtain ⟨q₀,digest,locked⟩ := q
  change q₀ = (if counting then .counting head u n else .symbol head) at eq
  subst q₀
  let next := trainSink a ((if counting then Probe.counting head u n else .symbol head), digest, locked)
    (.done incoming)
  let d := run Q coins c trainingDoneOps.length
  obtain ⟨pc,inp,out,coin,writes,frame,_,setFlag,clear4,clear5,promote,result⟩ :=
    training_done_inline Q coins c a digest locked enc head u incoming n counting code label
      symbol compare count flag hd unit
  refine ⟨pc,inp,out,coin,writes,frame,?_,clear4,clear5,promote⟩
  change trainingProbeRep enc d next.1
  change (match next.1 with
    | .counting g s k => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k
    | .fixed g s k v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k ∧ d.mem 0 = enc v
    | _ => False) at result
  cases eqn : next.1 with
  | first => rw [eqn] at result; exact False.elim result
  | symbol h => rw [eqn] at result; exact False.elim result
  | counting h s k =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩
  | fixed h s k v =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩

end ExactPatternStream.MachineProof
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

theorem seed_sampler_room {σ w registers g : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1 ≤ P.length)
    (i : ℕ) (live : i < topIndex (seededBuild P T seed)) (s : Packed)
    (hw : 0 < w) (positive : 0 < g) (above : registers ≤ s.addr) :
    let B := seededBuild P T seed
    let rounds := fun j => hashRounds (hashInputWidth σ P.length B j) (hashB σ P.length)
    let pairs := 68*bigL σ P.length
    let bits := (pairs/g+1)*w
    let base := recordsBaseAfterSeeds registers pairs g
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i, rounds j →
    base < 2^w →
    ∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+rounds i →
      a ∈ packedArea registers bits w ∧ a+1 < 2^w ∧
      ∀ recordBits, a ∉ guardedRecordArea base recordBits w := by
  intro B rounds pairs bits base position fits a ha pos
  have count : (∑ j ∈ Finset.range (i+1), rounds j) ≤ pairs :=
    retained_rounds_le P T seed hm (Nat.succ_le_of_lt live)
  rw [Finset.sum_range_succ] at count
  have endPos : g*s.addr+s.used+rounds i ≤ g*registers+pairs := by
    rw [position,Nat.add_assoc]
    exact Nat.add_le_add_left count _
  have scaled : (a-registers)*g ≤ pairs := by
    rw [Nat.sub_mul,Nat.mul_comm a g,Nat.mul_comm registers g]
    have lim := pos.trans endPos
    omega
  have rel := (Nat.le_div_iff_mul_le positive).mpr scaled
  have lower := above.trans ha
  have member : a ∈ Finset.Icc registers (registers+pairs/g) := Finset.mem_Icc.mpr ⟨lower,by omega⟩
  refine ⟨?_,?_,fun recordBits => Finset.disjoint_left.mp (seed_record_separation
    (base:=registers) (pairs:=pairs) (group:=g) (bits:=recordBits) (w:=w)) member⟩
  · rwa [show bits=(pairs/g+1)*w by rfl,seed_word_interval registers pairs g w hw]
  · change registers+pairs/g+1 < 2^w at fits
    omega

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PrimeSearchRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

namespace PrimeSearch
private theorem lemma92PrimeSearchRAM_zero_test {w : ℕ} (hw : 0< w) (v : BitVec w) (cap : 2*v.toNat<2^w) :
    (v-1).msb=decide (v.toNat=0) := by
  by_cases h : v.toNat=0
  · have ez : v=0 := BitVec.eq_of_toNat_eq (by simpa using h)
    simp [ez,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero h
    have ev : v=BitVec.ofNat w (k+1) := calc
      v = BitVec.ofNat w v.toNat := by rw [BitVec.ofNat_toNat]; simp
      _ = _ := congrArg (BitVec.ofNat w) ek
    have sub : v-1=BitVec.ofNat w k := by rw [ev,BitVec.ofNat_add]; simp
    rw [sub,decide_eq_false h]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^w)] <;> omega

private theorem lemma92PrimeSearchRAM_start {w x : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (reg : (c.mem 1).toNat=x) (hw : 0< w) (cap : x+1<2^w) :
    lemma92PrimeSearchRAM_Candidate (run primeSearchCode ω c 2) (x+1) := by
  simp [lemma92PrimeSearchRAM_Candidate,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,
    BitVec.toNat_add,BitVec.toNat_one hw,reg,Nat.mod_eq_of_lt cap]

private theorem lemma92PrimeSearchRAM_beginTrial {w z : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Candidate c z)
    (hw : 0< w) (cap : 2<2^w) : lemma92PrimeSearchRAM_Trial (run primeSearchCode ω c 1) z 2 := by
  obtain ⟨pc,unit,val⟩:=h
  simp [lemma92PrimeSearchRAM_Trial,run,step,Config.assign,primeSearchCode,pc,unit,val,BitVec.toNat_add,BitVec.toNat_one hw,
    Nat.mod_eq_of_lt cap]

private theorem lemma92PrimeSearchRAM_branchTests {w z d : ℕ} (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (hd : 2≤ d) (le : d≤ z) (cap : 2*z<2^w) :
    ((c.mem 3-c.mem 4)-1).msb=decide (z=d) ∧ ((c.mem 3 % c.mem 4)-1).msb=decide (d∣z) := by
  obtain ⟨_,_,hz,hv⟩:=h
  have sub : (c.mem 3-c.mem 4).toNat = z-d := by
    have ord : c.mem 4≤ c.mem 3 := by rw [BitVec.le_def,hz,hv]; exact le
    rw [BitVec.toNat_sub_of_le ord,hz,hv]
  have md : (c.mem 3%c.mem 4).toNat = z%d := by simp [BitVec.toNat_umod,hz,hv]
  have modle := Nat.mod_le z d
  rw [lemma92PrimeSearchRAM_zero_test hw (c.mem 3-c.mem 4) (by omega),lemma92PrimeSearchRAM_zero_test hw (c.mem 3%c.mem 4) (by omega),sub,md]
  simp only [show z-d=0 ↔ z=d by omega,Nat.dvd_iff_mod_eq_zero,true_and]

private theorem lemma92PrimeSearchRAM_at_end {w z : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z z)
    (hw : 0< w) (lo : 2≤ z) (cap : 2*z<2^w) : lemma92PrimeSearchRAM_Found (run primeSearchCode ω c 3) z := by
  have stop := (lemma92PrimeSearchRAM_branchTests c h hw lo le_rfl cap).1
  simp only [BitVec.ofNat_eq_ofNat,decide_true] at stop
  obtain ⟨pc,unit,val,_⟩:=h
  simp [lemma92PrimeSearchRAM_Found,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,unit,val,stop]

private theorem lemma92PrimeSearchRAM_divides {w z d : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (lo : 2≤ d) (small : d< z) (cap : 2*z<2^w) (dv : d∣z) :
    lemma92PrimeSearchRAM_Candidate (run primeSearchCode ω c 8) (z+1) := by
  obtain ⟨stop,div⟩:=lemma92PrimeSearchRAM_branchTests c h hw lo small.le cap
  simp only [BitVec.ofNat_eq_ofNat,decide_eq_false (Nat.ne_of_gt small)] at stop
  simp only [BitVec.ofNat_eq_ofNat] at div
  obtain ⟨pc,unit,val,_⟩:=h
  simp [lemma92PrimeSearchRAM_Candidate,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,unit,val,stop,BitVec.umod_eq,div,
    Nat.ne_of_gt small,dv,BitVec.toNat_add,BitVec.toNat_one hw,Nat.mod_eq_of_lt (by omega : z+1<2^w)]

private theorem lemma92PrimeSearchRAM_passes {w z d : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (lo : 2≤ d) (small : d< z) (cap : 2*z<2^w) (dv : ¬d∣z) :
    lemma92PrimeSearchRAM_Trial (run primeSearchCode ω c 8) z (d+1) := by
  obtain ⟨stop,div⟩:=lemma92PrimeSearchRAM_branchTests c h hw lo small.le cap
  simp only [BitVec.ofNat_eq_ofNat,decide_eq_false (Nat.ne_of_gt small)] at stop
  simp only [BitVec.ofNat_eq_ofNat] at div
  obtain ⟨pc,unit,val,divisor⟩:=h
  simp [lemma92PrimeSearchRAM_Trial,run,Function.iterate_succ_apply',step,Config.assign,primeSearchCode,pc,unit,val,divisor,stop,
    BitVec.umod_eq,div,Nat.ne_of_gt small,dv,BitVec.toNat_add,BitVec.toNat_one hw,Nat.mod_eq_of_lt (by omega : d+1<2^w)]

private theorem lemma92PrimeSearchRAM_scan {w z d : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Trial c z d)
    (hw : 0< w) (lo : 2≤ d) (le : d≤ z) (cap : 2*z<2^w) (before : ∀ j,2≤ j → j< d → ¬j∣z) :
    ∃ e, Reach primeSearchCode ω c e ∧
       ((z.Prime ∧ lemma92PrimeSearchRAM_Found e z) ∨ (¬z.Prime ∧ lemma92PrimeSearchRAM_Candidate e (z+1))) := by
  by_cases eq : d=z
  · subst d
    exact ⟨_,⟨3,rfl⟩,Or.inl ⟨Nat.prime_def_lt'.mpr ⟨lo,before⟩,lemma92PrimeSearchRAM_at_end ω c h hw lo cap⟩⟩
  by_cases dv : d∣z
  · exact ⟨_,⟨8,rfl⟩,Or.inr ⟨fun prime => (Nat.prime_def_lt'.mp prime).2 d lo (by omega) dv,
      lemma92PrimeSearchRAM_divides ω c h hw lo (by omega) cap dv⟩⟩
  · have step:=lemma92PrimeSearchRAM_passes ω c h hw lo (by omega) cap dv
    have next (j : ℕ) (hj : 2≤ j) (hlt : j< d+1) : ¬j∣z := by
      by_cases e : j=d
      · simpa [e] using dv
      · exact before _ hj (by omega)
    obtain ⟨e,reach,result⟩:=lemma92PrimeSearchRAM_scan ω _ step hw (by omega) (by omega) cap next
    exact ⟨e,(show Reach primeSearchCode ω c _ from ⟨8,rfl⟩).trans reach,result⟩
termination_by z-d
decreasing_by omega

private theorem lemma92PrimeSearchRAM_search {w z p : ℕ} (ω : Tape w) (c : Config w) (h : lemma92PrimeSearchRAM_Candidate c z)
    (hw : 0< w) (lo : 2≤ z) (le : z≤ p) (cap : 2*p<2^w)
    (prime : p.Prime) (minimal : ∀ j,z≤ j → j< p → ¬j.Prime) :
    ∃ e, Reach primeSearchCode ω c e ∧ lemma92PrimeSearchRAM_Found e p := by
  have init:=lemma92PrimeSearchRAM_beginTrial ω c h hw (by omega)
  obtain ⟨e,toE,status⟩:=lemma92PrimeSearchRAM_scan ω _ init hw le_rfl lo (by omega) (by intro j hj hlt; omega)
  have reach := (show Reach primeSearchCode ω c _ from ⟨1,rfl⟩).trans toE
  rcases status with ⟨hz,found⟩|⟨composite,next⟩
  · have eq : z=p := by by_contra! ne; exact minimal z le_rfl (by omega) hz
    exact ⟨e,reach,eq ▸ found⟩
  · have lt : z< p := by
      by_contra! no
      have ez : z=p := by omega
      exact composite (ez ▸ prime)
    obtain ⟨f,toF,done⟩:=lemma92PrimeSearchRAM_search ω e next hw (by omega) (by omega) cap prime (fun j hj => minimal _ (by omega))
    exact ⟨f,reach.trans toF,done⟩
termination_by p-z
decreasing_by omega

theorem least_prime {w x p : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (reg : (c.mem 1).toNat=x) (lo : 1≤ x) (lt : x< p) (prime : p.Prime)
    (minimal : ∀ j,x< j → j< p → ¬j.Prime) (cap : 2*p<2^w) :
    ∃ e, Reach primeSearchCode ω c e ∧ e.pc=13 ∧ (e.mem 3).toNat=p := by
  have hw : 0< w := by
    by_contra! hz
    rw [show w=0 by omega,pow_zero] at cap
    omega
  have h:=lemma92PrimeSearchRAM_start ω c pc reg hw (by omega)
  obtain ⟨e,reach,done⟩:=lemma92PrimeSearchRAM_search ω _ h hw (by omega) lt cap prime (fun j hj => minimal _ (by omega))
  exact ⟨e,(show Reach primeSearchCode ω c _ from ⟨2,rfl⟩).trans reach,done⟩

theorem footprint {w : ℕ} (ω : Tape w) (c : Config w) (t : ℕ) :
    (run primeSearchCode ω c t).written ⊆ c.written∪{2,3,4,5} := by
  apply run_within
  · intro I hI
    simp only [primeSearchCode,List.mem_cons,List.not_mem_nil,or_false] at hI
    rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
  · exact Finset.subset_union_left

theorem preserves_io {w : ℕ} (ω : Tape w) (c : Config w) (t : ℕ) :
    let d:=run primeSearchCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have one (z : Config w) : let d:=step primeSearchCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : primeSearchCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [primeSearchCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have ⟨a,b,d⟩:=one (run primeSearchCode ω c t)
    rw [run_succ]; exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem preserves_register {w : ℕ} (ω : Tape w) (c : Config w) (t a : ℕ)
    (outside : a∉({2,3,4,5} : Finset ℕ)) : (run primeSearchCode ω c t).mem a=c.mem a := by
  have h2 : a≠2 := by rintro rfl; simp at outside
  have h3 : a≠3 := by rintro rfl; simp at outside
  have h4 : a≠4 := by rintro rfl; simp at outside
  have h5 : a≠5 := by rintro rfl; simp at outside
  have one (z : Config w) : (step primeSearchCode ω z).mem a=z.mem a := by
    cases e : primeSearchCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem:=List.mem_of_getElem? e
      simp only [primeSearchCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign,Function.update_of_ne,h2,h3,h4,h5] <;> split <;> rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,one,ih]

theorem firstPrimeAbove_min {x j : ℕ} (hx : x≠0) (lo : x< j) (hi : j< firstPrimeAbove x) : ¬j.Prime := by
  unfold firstPrimeAbove at hi
  cases eqn : (List.range (2*x+1)).find? (fun a => decide (x< a ∧ a.Prime)) with
  | some p =>
    rw [eqn] at hi
    have m := (List.find?_range_eq_some.mp eqn).2.2 j hi
    simpa [lo] using m
  | none =>
    obtain ⟨p,hp,hxp,upper⟩:=Nat.exists_prime_lt_and_le_two_mul x hx
    have no:=List.find?_eq_none.mp eqn p (List.mem_range.mpr (by omega))
    simp [hxp,hp] at no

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

/- Stage.PrimeSearchInline -/
section
namespace ExactPatternStream.ImplementationProof.PrimeSearch
open DynBrooks MachineProof

theorem inline_least_prime {P : Program} {b w x p : ℕ}
    (code : AtBoundary P primeSearchCode b 13) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (reg : (c.mem 1).toNat=x) (lo : 1≤ x) (lt : x< p) (prime : p.Prime)
    (minimal : ∀ j,x< j → j< p → ¬j.Prime) (cap : 2*p<2^w) :
    ∃ t, (run P ω c t).pc=b+13 ∧ ((run P ω c t).mem 3).toNat=p ∧
      ∀ j≤ t, let d:=run P ω c j
             d.written⊆c.written∪{2,3,4,5} ∧ d.input=c.input ∧ d.output=c.output ∧
               d.coinPos=c.coinPos ∧ ∀ a∉({2,3,4,5} : Finset ℕ),d.mem a=c.mem a := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  obtain ⟨d,hd,hpc,hreg⟩:=least_prime ω c₀ rfl reg lo lt prime minimal cap
  obtain ⟨t,finish,trace⟩:=inline_to_halt code (by decide) (by decide) ω c₀ d hd hpc
  rw [lift] at finish trace
  refine ⟨t,?_,?_,?_⟩
  · rw [finish]; exact congrArg (b+·) hpc
  · rw [finish]; exact hreg
  · intro j hj; rw [trace j hj]
    obtain ⟨inn,out,coin⟩:=preserves_io ω c₀ j
    exact ⟨footprint ω c₀ j,inn,out,coin,preserves_register ω c₀ j⟩

end ExactPatternStream.ImplementationProof.PrimeSearch
end

/- Stage.ResidualPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92ResidualPrimeBoot_power_value {w : ℕ} (mem : ℕ → BitVec w) (m σ : ℕ)
    (reg : mem 2=BitVec.ofNat w (2^Nat.clog 2 (m+σ))) :
    regEval residualPowerOps mem 1=BitVec.ofNat w (2^(4*bigL σ m)) := by
  simp only [residualPowerOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,
    Function.update_self,RegOp.eval,reg,BitVec.ofNat_mul_ofNat,←pow_add]
  unfold bigL
  congr 2 <;> ring

theorem residual_prime_boot_append (pre post : Program) :
    ResidualPrimeBootAt (pre ++ residualPrimeBootCode pre.length ++ post) pre.length := by
  have fetch := inline_append pre (residualPrimeBootCode pre.length) post
  refine ⟨fetch 0 (by change 0 < 31; decide),?_,?_,?_,?_⟩
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 1+j < 31; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 5 at hj
    rw [Nat.add_assoc,fetch _ (by change 10+j < 31; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 15+j < 31; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 3 at hj
    rw [Nat.add_assoc,fetch _ (by change 28+j < 31; omega)]
    interval_cases j <;> rfl

theorem residual_prime_boot {Q : Program} {w entry : ℕ} (code : ResidualPrimeBootAt Q entry)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (m σ n : ℕ)
    (len : (c.mem 172).toNat=m) (alphabet : (c.mem 171).toNat=σ)
    (pos : 0 < m+σ) (fit : 4*(m+σ) < 2^w) (primeFit : 2*(residualPrime n m σ : ℕ) < 2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+31 ∧ (d.mem 17).toNat=(residualPrime n m σ : ℕ) ∧
      d.mem 1=d.mem 17 ∧ d.mem 2=1 ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ (∀ i, 17 < i → d.mem i=c.mem i) ∧
      d.written ⊆ c.written∪(Finset.range 6∪{17}) := by
  let a := c.assign 0 (c.mem 172+c.mem 171)
  have single : step Q ω c=a := by rw [step,pc,code.add]
  have sum : (a.mem 0).toNat=m+σ := by
    simp [a,Config.assign,BitVec.toNat_add,len,alphabet,Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨b,ab,pcB,cover,_,inB,outB,coinB,wrB,keepB⟩ :=
    inline_clog code.logarithm ω a (by simp [a,Config.assign,pc]) sum pos fit
  let x := run Q ω b 5
  have pcode : ∀ i < residualPowerOps.length,Q[b.pc+i]?=residualPowerOps[i]?.map Assignment.instr :=
    pcB.symm ▸ code.power
  obtain ⟨pcX,memX,inX,outX,coinX,wrX⟩ := reg_circuit Q ω residualPowerOps b pcode
  have xloc : x.pc=entry+15 := by change x.pc=b.pc+5 at pcX; rw [pcX,pcB]
  let limit := 2^(4*bigL σ m)
  let p : ℕ := residualPrime n m σ
  have eqPrime : p=firstPrimeAbove limit := rfl
  have nonzero : limit ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  obtain ⟨isPrime,greater,_⟩ := firstPrimeAbove_spec nonzero
  have limFit : limit < 2^w := by change 2*firstPrimeAbove limit < 2^w at primeFit; omega
  have xval : (x.mem 1).toNat=limit := by
    change x.mem=regEval residualPowerOps b.mem at memX
    rw [memX,lemma92ResidualPrimeBoot_power_value _ _ _ cover,BitVec.toNat_ofNat,Nat.mod_eq_of_lt limFit]
  obtain ⟨t,pcY,pVal,frameY⟩ := PrimeSearch.inline_least_prime code.prime ω x xloc xval
    (Nat.pos_of_ne_zero nonzero) greater isPrime (fun _ => PrimeSearch.firstPrimeAbove_min nonzero) primeFit
  let y := run Q ω x t
  obtain ⟨wrY,inY,outY,coinY,keepY⟩ := frameY t le_rfl
  let d := run Q ω y 3
  have dcode : ∀ i < residualSamplerArgs.length,Q[y.pc+i]?=residualSamplerArgs[i]?.map Assignment.instr :=
    (show y.pc=entry+28 from pcY).symm ▸ code.install
  obtain ⟨pcD,memD,inD,outD,coinD,wrD⟩ := reg_circuit Q ω residualSamplerArgs y dcode
  change d.pc=y.pc+3 at pcD
  change d.mem=regEval residualSamplerArgs y.mem at memD
  have saved : d.mem 17=y.mem 3 := by rw [memD]; simp [regEval,residualSamplerArgs,Assignment.apply,RegOp.eval]
  refine ⟨d,(Reach.one single).trans (ab.trans (((show Reach Q ω b x from ⟨5,rfl⟩).trans
    (show Reach Q ω x y from ⟨t,rfl⟩)).trans ⟨3,rfl⟩)),pcD.trans (congrArg (·+3) pcY),
    by rw [saved]; exact pVal,?_,?_,inD.trans (inY.trans (inX.trans inB)),outD.trans (outY.trans (outX.trans outB)),
    coinD.trans (coinY.trans (coinX.trans coinB)),?_,?_⟩
  · rw [saved,memD]; simp [regEval,residualSamplerArgs,Assignment.apply,RegOp.eval]
  · rw [memD]; rfl
  · intro i hi
    have frameD : d.mem i=y.mem i := by
      rw [memD]; simp [regEval,residualSamplerArgs,Assignment.apply,Function.update_of_ne,
        show i ≠ 17 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
    have frameX : x.mem i=b.mem i := by
      change x.mem=regEval residualPowerOps b.mem at memX
      rw [memX]; simp [regEval,residualPowerOps,Assignment.apply,Function.update_of_ne,show i ≠ 1 by omega]
    exact frameD.trans ((keepY i (by simp; omega)).trans (frameX.trans ((keepB i (by omega)).trans
      (Function.update_of_ne (by omega : i ≠ 0) _ _))))
  · let arena := c.written∪(Finset.range 6∪{17})
    have r6 : Finset.range 6 ⊆ arena := Finset.subset_union_left.trans Finset.subset_union_right
    have aCap : a.written ⊆ arena := Finset.insert_subset_iff.mpr
      ⟨r6 (by decide),Finset.subset_union_left⟩
    have bCap := wrB.trans (Finset.union_subset aCap ((Finset.range_mono (by decide : 5 ≤ 6)).trans r6))
    have xCap : x.written ⊆ arena := by
      change x.written=b.written∪regCells residualPowerOps at wrX
      rw [wrX]; exact Finset.union_subset bCap ((by decide : regCells residualPowerOps ⊆ Finset.range 6).trans r6)
    have yCap := wrY.trans (Finset.union_subset xCap ((by decide : ({2,3,4,5} : Finset ℕ) ⊆ Finset.range 6).trans r6))
    change d.written=y.written∪regCells residualSamplerArgs at wrD
    rw [wrD]; exact Finset.union_subset yCap
      ((by decide : regCells residualSamplerArgs ⊆ Finset.range 6∪{17}).trans Finset.subset_union_right)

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

/- Stage.HashPrimeThreshold -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem hash_length_register {w : ℕ} (mem : ℕ→BitVec w) (m σ : ℕ)
    (h : mem 3=BitVec.ofNat w (Nat.clog 2 (m+σ))) :
    regEval hashLengthOps mem 0=BitVec.ofNat w (bigL σ m) := by
  simp only [hashLengthOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,
    Function.update_self,RegOp.eval,h,←BitVec.ofNat_add]
  unfold bigL
  congr 1 <;> omega

theorem hash_trial_register {w k : ℕ} (mem : ℕ→BitVec w) (kpos : 0 < k)
    (fit : 2^(8*k) < 2^w) (power : mem 2=BitVec.ofNat w (2^k)) :
    (regEval hashTrialOps mem 1).toNat=2^(8*k-1)-1 := by
  let t := 2^(8*k-1)
  have exp : (8*k-1)+1=8*k := by omega
  have twice : 2^(8*k)=t*2 := by dsimp [t]; rw [←pow_succ,exp]
  have pos : 1 ≤ t := Nat.two_pow_pos _
  have tf : t*2 < 2^w := twice ▸ fit
  have hf : 2 < 2^w := by omega
  have divided : BitVec.ofNat w (2^(8*k))/BitVec.ofNat w 2=BitVec.ofNat w t := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt (by omega : t < 2^w),twice]
    omega
  have exponent : k+k+(k+k)+(k+k+(k+k))=8*k := by omega
  have two : BitVec.ofNat w 1+BitVec.ofNat w 1=BitVec.ofNat w 2 := by rw [←BitVec.ofNat_add]
  have stage : regEval hashTrialOps mem 1=BitVec.ofNat w (2^(8*k))/BitVec.ofNat w 2-BitVec.ofNat w 1 := by
    simp [hashTrialOps,regEval,Assignment.apply,RegOp.eval,power,BitVec.ofNat_mul_ofNat,←pow_add,exponent,two]
  rw [stage,divided,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem hash_threshold_fits (m σ w : ℕ) (nontrivial : 2 ≤ m+σ)
    (signed : 2*hashPrime (hashB σ m) < 2^w) :
    1 < bigL σ m ∧ 0 < Nat.clog 2 (bigL σ m) ∧
    4*bigL σ m < 2^w ∧ 2^(8*Nat.clog 2 (bigL σ m)) < 2^w ∧
    hashQ (hashB σ m)=8*Nat.clog 2 (bigL σ m) := by
  let L := bigL σ m
  let k := Nat.clog 2 L
  have pos : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) nontrivial
  have large : 1 < L := by change 1 < 8*Nat.clog 2 (m+σ); omega
  have kpos : 0 < k := Nat.clog_pos (by decide) large
  have width : hashQ (hashB σ m)=8*k := by change 16*k/2=8*k; omega
  have exp : (8*k-1)+1 = 8*k := by omega
  have primeLo : 2^(8*k-1) ≤ hashPrime (hashB σ m) := by
    rw [←width]
    exact (Nat.find_spec (Nat.exists_infinite_primes (2^(hashQ (hashB σ m)-1)))).1
  have outer : 2^(8*k) < 2^w := by
    have twice := Nat.mul_le_mul_right 2 primeLo
    rw [←pow_succ,exp] at twice
    omega
  have cover : L ≤ 2^k := Nat.le_pow_clog (by decide) _
  have extra : k+2 ≤ 8*k := by omega
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) extra
  rw [pow_add] at grow
  norm_num at grow
  exact ⟨large,kpos,by change 4*L < 2^w; omega,outer,width⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterLog -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem run_parameter_log {Q : Program} {entry w dst x : ℕ} {prep : List Assignment}
    (code : ParameterLogAt Q entry prep dst) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (arg : (regEval prep c.mem 0).toNat=x) (pos : 0 < x) (cap : 4*x < 2^w)
    (small : regCells prep ⊆ Finset.range 18) (fixed : dst < 18) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+prep.length+10 ∧
      (∀ i, 4 < i → d.mem i=Function.update (regEval prep c.mem) dst (BitVec.ofNat w (Nat.clog 2 x)) i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c prep.length
  obtain ⟨locA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω prep c (pc.symm ▸ code.prepare)
  change a.mem=regEval prep c.mem at memA
  obtain ⟨b,ab,locB,_,logarithm,inB,outB,curB,wrB,otherB⟩ :=
    inline_clog code.logarithm ω a (locA.trans (congrArg (·+prep.length) pc)) (by rw [memA]; exact arg) pos cap
  let d := b.assign dst (b.mem 3)
  have save : step Q ω b=d := by rw [step,locB,code.save]; simp [d]
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨prep.length,rfl⟩).trans (ab.trans ⟨1,save⟩)
  refine ⟨d,reach,congrArg (·+1) locB,?_,inB.trans inA,outB.trans outA,curB.trans curA,?_⟩
  · intro i hi
    by_cases same : i=dst
    · subst i; simpa [d,Config.assign] using logarithm
    · simpa [d,Config.assign,Function.update_of_ne same,memA] using otherB i hi
  · have aCap : a.written ⊆ c.written∪Finset.range 18 := by
      rw [show a.written=_ from wrA]; exact Finset.union_subset Finset.subset_union_left (small.trans Finset.subset_union_right)
    have bCap := wrB.trans (Finset.union_subset aCap ((Finset.range_mono (by decide : 5 ≤ 18)).trans Finset.subset_union_right))
    exact Finset.insert_subset_iff.mpr ⟨Finset.subset_union_right (Finset.mem_range.mpr fixed),bCap⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterLogs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_logs_append (pre post : Program) :
    ParameterLogsAt (pre++parameterLogsCode pre.length++post) pre.length := by
  let Q := pre++parameterLogsCode pre.length++post
  have get (i : ℕ) (hi : i < 57) : Q[pre.length+i]?=(parameterLogsCode pre.length)[i]? :=
    inline_append pre (parameterLogsCode pre.length) post i hi
  change ParameterLogsAt Q pre.length
  refine ⟨⟨?_,?_,get 10 (by decide)⟩,⟨?_,?_,get 24 (by decide)⟩,
    ⟨?_,?_,get 36 (by decide)⟩,⟨?_,?_,get 49 (by decide)⟩,?_⟩
  · intro j hj
    change j < 1 at hj
    rw [get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+1+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 4 at hj
    change Q[pre.length+11+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+15+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 2 at hj
    change Q[pre.length+25+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+27+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 3 at hj
    change Q[pre.length+37+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 9 at hj
    change Q[pre.length+40+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 7 at hj
    change Q[pre.length+50+j]?=_
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases j <;> rfl

theorem run_parameter_logs {Q : Program} {entry w m σ : ℕ} (code : ParameterLogsAt Q entry)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) :
    ∃ e, Reach Q ω c e ∧ e.pc=entry+57 ∧ (e.mem 1).toNat=w ∧
      e.mem 9=BitVec.ofNat w (Nat.clog 2 (bigL σ m)) ∧
      e.mem 10=BitVec.ofNat w (expBits σ m) ∧ e.mem 14=BitVec.ofNat w (Nat.clog 2 (σ+2)) ∧
      (∀ i, 4 < i → i∉({9,10,12,14} : Finset ℕ) → e.mem i=c.mem i) ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧ e.written ⊆ c.written∪Finset.range 18 := by
  let L := bigL σ m
  let k := Nat.clog 2 (m+σ)
  have kpos : 0 < k := Nat.clog_pos (by decide) lo
  have lpos : 0 < L := by change 0 < 8*k; omega
  have argA : (regEval parameterSumOps c.mem 0).toNat=m+σ := by
    simp [parameterSumOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,len,alpha,
      Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨a,ca,pcA,vA,inA,outA,curA,wrA⟩ :=
    run_parameter_log code.first ω c pc argA (by omega) sumFit (by decide) (by decide)
  have aValue : a.mem 12=BitVec.ofNat w k := by simpa [k] using vA 12 (by decide)
  have aOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 12) : a.mem i=c.mem i := by
    simpa [parameterSumOps,regEval,Assignment.apply,Function.update_of_ne,hn,show i ≠ 0 by omega] using vA i hi
  have scale : regEval parameterLengthOps a.mem 12=BitVec.ofNat w L ∧
      regEval parameterLengthOps a.mem 0=BitVec.ofNat w L := by
    simp [parameterLengthOps,regEval,Assignment.apply,RegOp.eval,aValue,←BitVec.ofNat_add]
    change BitVec.ofNat w _=BitVec.ofNat w (8*k)
    congr 1 <;> omega
  have argB : (regEval parameterLengthOps a.mem 0).toNat=L := by
    rw [scale.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [L]; omega)]
  obtain ⟨b,ab,pcB,vB,inB,outB,curB,wrB⟩ :=
    run_parameter_log code.precision ω a pcA argB lpos (by dsimp [L]; omega) (by decide) (by decide)
  have bValue : b.mem 9=BitVec.ofNat w (Nat.clog 2 L) := by simpa using vB 9 (by decide)
  have bLength : b.mem 12=BitVec.ofNat w L := by simpa [scale.1] using vB 12 (by decide)
  have bOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 9) (ht : i ≠ 12) : b.mem i=a.mem i := by
    simpa [parameterLengthOps,regEval,Assignment.apply,Function.update_of_ne,hn,ht,show i ≠ 0 by omega] using vB i hi
  have one : 1 < 2^w := by omega
  have argC : (regEval parameterExponentOps b.mem 0).toNat=L+1 := by
    simp [parameterExponentOps,regEval,Assignment.apply,RegOp.eval,bLength,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [L]; omega : L+1 < 2^w)]
  obtain ⟨d,bd,pcD,vD,inD,outD,curD,wrD⟩ :=
    run_parameter_log code.exponent ω b pcB argC (by omega) lengthFit (by decide) (by decide)
  have dValue : d.mem 10=BitVec.ofNat w (expBits σ m) := by simpa [expBits,L] using vD 10 (by decide)
  have dOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 10) : d.mem i=b.mem i := by
    simpa [parameterExponentOps,regEval,Assignment.apply,Function.update_of_ne,hn,
      show i ≠ 2 by omega,show i ≠ 0 by omega] using vD i hi
  have alphabet : (d.mem 171).toNat=σ := by rw [dOther 171 (by decide) (by decide),
    bOther 171 (by decide) (by decide) (by decide),aOther 171 (by decide) (by decide),alpha]
  have alphabetWord : d.mem 171=BitVec.ofNat w σ := by rw [←alphabet,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have argR : (regEval parameterAlphabetOps d.mem 0).toNat=σ+2 := by
    simp [parameterAlphabetOps,regEval,Assignment.apply,RegOp.eval,alphabetWord,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : σ+2 < 2^w)]
  obtain ⟨r,dr,pcR,vR,inR,outR,curR,wrR⟩ :=
    run_parameter_log code.alphabet ω d pcD argR (by omega) rawFit (by decide) (by decide)
  have rValue : r.mem 14=BitVec.ofNat w (Nat.clog 2 (σ+2)) := by simpa using vR 14 (by decide)
  have rOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 14) : r.mem i=d.mem i := by
    simpa [parameterAlphabetOps,regEval,Assignment.apply,Function.update_of_ne,hn,
      show i ≠ 2 by omega,show i ≠ 0 by omega] using vR i hi
  obtain ⟨e,re,pcE,word,inE,outE,curE,vE,wrE⟩ := inline_header_word_width code.width ω r pcR hw
  refine ⟨e,ca.trans (ab.trans (bd.trans (dr.trans re))),pcE,word,?_,?_,?_,?_,
    inE.trans (inR.trans (inD.trans (inB.trans inA))),outE.trans (outR.trans (outD.trans (outB.trans outA))),
    curE.trans (curR.trans (curD.trans (curB.trans curA))),?_⟩
  · rw [vE 9 (by decide),rOther 9 (by decide) (by decide),dOther 9 (by decide) (by decide)]; exact bValue
  · rw [vE 10 (by decide),rOther 10 (by decide) (by decide)]; exact dValue
  · rw [vE 14 (by decide)]; exact rValue
  · intro i hi hs
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
    rw [vE i (by omega),rOther i hi hs.2.2.2,dOther i hi hs.2.1,bOther i hi hs.1 hs.2.2.1,aOther i hi hs.2.2.1]
  · let R := c.written∪Finset.range 18
    have low : Finset.range 18 ⊆ R := Finset.subset_union_right
    have cb := wrB.trans (Finset.union_subset wrA low)
    have cd := wrD.trans (Finset.union_subset cb low)
    have cr := wrR.trans (Finset.union_subset cd low)
    exact wrE.trans (Finset.union_subset cr ((Finset.range_mono (by decide : 3 ≤ 18)).trans low))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterPlacement -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

private theorem lemma92SeedParameterPlacement_counter_precision (m σ : ℕ) (pos : 0 < bigL σ m) :
    kCnt σ m=Nat.clog 2 (bigL σ m)+2 := by
  have twice (a : ℕ) (ha : 0 < a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*a)]
    rw [show (2*a+2-1)/2=a by omega]
  change Nat.clog 2 (4*bigL σ m)=_
  rw [show 4*bigL σ m=2*(2*bigL σ m) by omega,twice _ (by omega),twice _ pos]

theorem parameter_operand_image {w m σ primeCell : ℕ} (μ : ℕ→BitVec w)
    (apart : 8 ≠ primeCell) (pos : 0 < bigL σ m)
    (precision : μ 9=BitVec.ofNat w (Nat.clog 2 (bigL σ m)))
    (exponent : μ 10=BitVec.ofNat w (expBits σ m)) :
    let ν := regEval (parameterOperands primeCell) μ
    ν 8=μ 1 ∧ ν 1=μ primeCell ∧ ν 13=μ 172 ∧ ν 14=μ 14 ∧
      ν 4=BitVec.ofNat w (bCnt σ m) ∧ ν 9=BitVec.ofNat w (hashQ (hashB σ m)) ∧
      ν 15=BitVec.ofNat w (hashB σ m) ∧ ν 6=μ 6 ∧ ν 7=μ 7 := by
  let k := Nat.clog 2 (bigL σ m)
  have b : bCnt σ m=k+1+1+1+expBits σ m := by rw [bCnt,lemma92SeedParameterPlacement_counter_precision _ _ pos]
  have q : hashQ (hashB σ m)=k+k+(k+k)+(k+k+(k+k)) := by change 16*k/2=_; omega
  have hash : hashB σ m=(k+k+(k+k)+(k+k+(k+k)))+(k+k+(k+k)+(k+k+(k+k))) := by change 16*k=_; omega
  have prec : μ 9=BitVec.ofNat w k := precision
  simp [parameterOperands,regEval,Assignment.apply,RegOp.eval,Ne.symm apart,
    prec,exponent,←BitVec.ofNat_add,b,hash]
  congr 1
  unfold hashQ
  omega

theorem parameter_count_image {w m σ : ℕ} (μ : ℕ→BitVec w)
    (mreg : μ 13=BitVec.ofNat w m) (raw : μ 14=BitVec.ofNat w (Nat.clog 2 (σ+2)))
    (hash : μ 15=BitVec.ofNat w (hashB σ m)) (counter : μ 4=BitVec.ofNat w (bCnt σ m))
    (width : μ 8=BitVec.ofNat w w) (qreg : μ 9=BitVec.ofNat w (hashQ (hashB σ m)))
    (blockFit : blockLen σ m < 2^w) (doubleFit : 2*hashQ (hashB σ m) ≤ w) :
    let ν := regEval parameterCounts μ
    (ν 5).toNat=blockLen σ m ∧ (ν 9).toNat=w/(2*hashQ (hashB σ m)) ∧
      (∀ i, i ∉ ({2,5,9,17} : Finset ℕ) → ν i=μ i) := by
  let q := hashQ (hashB σ m)
  have payload : (m+1+1+1)*(Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+1+1)=blockLen σ m := rfl
  have small : q+q < 2^w := lt_of_le_of_lt (by dsimp [q]; omega) Nat.lt_two_pow_self
  refine ⟨?_,?_,?_⟩
  · simp [parameterCounts,regEval,Assignment.apply,RegOp.eval,mreg,raw,hash,counter,
      ←BitVec.ofNat_add,BitVec.ofNat_mul_ofNat,payload,BitVec.toNat_ofNat,Nat.mod_eq_of_lt blockFit]
  · have qword : μ 9=BitVec.ofNat w q := qreg
    simp [parameterCounts,regEval,Assignment.apply,RegOp.eval,qword,width,←BitVec.ofNat_add,
      BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt Nat.lt_two_pow_self,two_mul,q]
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [parameterCounts,regEval,Assignment.apply,Function.update_of_ne,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterMachine -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_append (pre post : Program) (primeCell : ℕ) :
    ParameterAt (pre++parameterCode pre.length primeCell++post) pre.length primeCell := by
  let tail := (parameterOperands primeCell).map Assignment.instr ++ parameterCounts.map Assignment.instr ++ post
  have get := inline_append pre (parameterCode pre.length primeCell) post
  refine ⟨?_,?_,?_⟩
  · simpa only [parameterCode,tail,List.append_assoc] using parameter_logs_append pre tail
  · intro j hj
    rw [Nat.add_assoc,get _ (by change 57+j < 80; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,get _ (by change 69+j < 80; omega)]
    interval_cases j <;> rfl

theorem run_parameters {Q : Program} {entry w m σ primeCell : ℕ} (code : ParameterAt Q entry primeCell)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (pcell : 18 ≤ primeCell) (prime : (c.mem primeCell).toNat=hashPrime (hashB σ m))
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) (blockFit : blockLen σ m < 2^w)
    (doubleFit : 2*hashQ (hashB σ m) ≤ w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+80 ∧ (d.mem 1).toNat=hashPrime (hashB σ m) ∧
      (d.mem 5).toNat=blockLen σ m ∧ (d.mem 9).toNat=w/(2*hashQ (hashB σ m)) ∧
      d.mem 6=c.mem 6 ∧ d.mem 7=c.mem 7 ∧ (∀ i,17 < i → d.mem i=c.mem i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      d.written ⊆ c.written∪Finset.range 18 := by
  obtain ⟨a,ca,locA,width,k,e,raw,otherA,insA,outsA,curA,wrA⟩ :=
    run_parameter_logs code.logs ω c pc len alpha lo sumFit lengthFit rawFit hw
  let b := run Q ω a 12
  have ac : ∀ j < (parameterOperands primeCell).length,Q[a.pc+j]?=(parameterOperands primeCell)[j]?.map Assignment.instr :=
    locA.symm ▸ code.operands
  obtain ⟨locB,memB,insB,outsB,curB,wrB⟩ := reg_circuit Q ω (parameterOperands primeCell) a ac
  change b.mem=regEval (parameterOperands primeCell) a.mem at memB
  have bLoc : b.pc=entry+69 := by change b.pc=a.pc+12 at locB; rw [locB,locA]
  have positive : 0 < bigL σ m := by
    have h := Nat.clog_pos (by decide : 1 < 2) lo
    change 0 < 8*Nat.clog 2 (m+σ)
    omega
  obtain ⟨wreg,ph,mreg,rreg,creg,qreg,hreg,kreg,ptr⟩ :=
    parameter_operand_image a.mem (by omega : 8 ≠ primeCell) positive k e
  rw [←memB] at wreg ph mreg rreg creg qreg hreg kreg ptr
  have mword : b.mem 13=BitVec.ofNat w m := by
    rw [mreg,otherA 172 (by decide) (by decide),←len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have wword : b.mem 8=BitVec.ofNat w w := calc
    _ = BitVec.ofNat w (a.mem 1).toNat := by simpa using wreg
    _ = _ := congrArg (BitVec.ofNat w) width
  have dc : ∀ j < parameterCounts.length,Q[b.pc+j]?=parameterCounts[j]?.map Assignment.instr :=
    bLoc.symm ▸ code.counts
  let d := run Q ω b 11
  obtain ⟨locD,memD,insD,outsD,curD,wrD⟩ := reg_circuit Q ω parameterCounts b dc
  change d.mem=regEval parameterCounts b.mem at memD
  obtain ⟨row,group,frame⟩ := parameter_count_image b.mem mword (rreg.trans raw) hreg creg wword qreg blockFit doubleFit
  rw [←memD] at row group frame
  have removed (i : ℕ) (hi : 17 < i) : d.mem i=c.mem i := by
    rw [frame i (by simp; omega),memB]
    have same := otherA i (by omega) (by simp; omega)
    simpa (disch := omega) [parameterOperands,regEval,Assignment.apply,Function.update_of_ne] using same
  have keepPrime : a.mem primeCell=c.mem primeCell := otherA primeCell (by omega) (by simp; omega)
  have dprime : (d.mem 1).toNat=hashPrime (hashB σ m) := by rw [frame 1 (by decide),ph,keepPrime,prime]
  have dloc : d.pc=entry+80 := by change d.pc=b.pc+11 at locD; rw [locD,bLoc]
  refine ⟨d,ca.trans ((show Reach Q ω a b from ⟨12,rfl⟩).trans ⟨11,rfl⟩),dloc,dprime,row,group,
    (frame 6 (by decide)).trans (kreg.trans (otherA 6 (by decide) (by decide))),
    (frame 7 (by decide)).trans (ptr.trans (otherA 7 (by decide) (by decide))),removed,
    insD.trans (insB.trans insA),outsD.trans (outsB.trans outsA),curD.trans (curB.trans curA),?_⟩
  let R := c.written∪Finset.range 18
  have low : Finset.range 18 ⊆ R := Finset.subset_union_right
  have smallB : regCells (parameterOperands primeCell) ⊆ Finset.range 18 := by
    change regCells (parameterOperands 0) ⊆ Finset.range 18
    decide
  have bCap : b.written ⊆ R := by
    change b.written=a.written∪regCells (parameterOperands primeCell) at wrB
    rw [wrB]; exact Finset.union_subset wrA (smallB.trans low)
  change d.written=b.written∪regCells parameterCounts at wrD
  rw [wrD]; exact Finset.union_subset bCap ((by decide : regCells parameterCounts ⊆ Finset.range 18).trans low)

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.TrainingLeafRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem training_leaf_frame {w : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (placed : ∀ j < trainingLeafOps.length, Q[c.pc+j]? = trainingLeafOps[j]?.map Assignment.instr)
    (j : ℕ) (notLength : j ≠ 4) (notValue : j ≠ 5) :
    (run Q coins c trainingLeafOps.length).mem j = c.mem j := by
  obtain ⟨_, mem, _, _, _, _⟩ := reg_circuit Q coins trainingLeafOps c placed
  rw [mem]
  simp [trainingLeafOps, regEval, Assignment.apply, Function.update_of_ne notLength,
    Function.update_of_ne notValue]

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternPacket -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

theorem first_pattern_packet {w σ m p : ℕ} [NeZero p] (pre post Q : Program)
    (image : pre++firstPatternPacketCode++post=Q) (ω : Tape w) (f : Config w) (a : ZMod p) (x : Fin σ)
    (pos : f.pc=pre.length) (unit : f.mem 8=1) (label : (f.mem 0).toNat=x.val)
    (word : (f.mem 18).toNat=x.val+1) (digit : x.val+1< p)
    (prime : (f.mem 17).toNat=p) (head : f.mem 6=BitVec.ofNat w σ)
    (mode : f.mem 3=0) (length : f.mem 4=0) (value : f.mem 5=0) (positive : 1<2^w) :
    let mid := run Q ω f 4
    let d := run Q ω f 20
    let enc := packedLabelWord w σ m 0
    (mid.mem 4).toNat=1 ∧ (mid.mem 5).toNat=x.val+1 ∧
      d.pc=pre.length+20 ∧ d.input=f.input ∧ d.output=f.output ∧ d.coinPos=f.coinPos ∧
      trainingProbeRep enc d (.counting .guard (.raw x.val) 1) ∧
      d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=0 ∧
      (∀ i∉regCells trainingDoneOps,d.mem i=f.mem i) ∧ d.written=f.written∪regCells trainingDoneOps := by
  intro mid d enc
  have leafAt (j : ℕ) (hj : j< trainingLeafOps.length) :
      Q[f.pc+j]?=trainingLeafOps[j]?.map Assignment.instr := by
    have read := inline_append pre trainingLeafCode (trainingDoneCode++post) j (by simpa [trainingLeafCode] using hj)
    rw [←image]
    simpa only [firstPatternPacketCode,pos,trainingLeafCode,List.append_assoc,List.getElem?_map] using read
  obtain ⟨pcM,memM,inM,outM,coinM,wrM⟩ := reg_circuit Q ω trainingLeafOps f leafAt
  change mid.mem=regEval trainingLeafOps f.mem at memM
  have loc : mid.pc=pre.length+4 := pcM.trans (congrArg (·+4) pos)
  have scale : (mid.mem 4).toNat=1 := by
    rw [memM]
    change (f.mem 4+f.mem 8).toNat=1
    rw [BitVec.toNat_add,length,unit]
    change (0%2^w + 1%2^w)%2^w=1
    rw [Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt positive,Nat.mod_eq_of_lt positive]
  have val : (mid.mem 5).toNat=x.val+1 := by
    rw [memM]
    change ((f.mem 5*f.mem 16+f.mem 18)%f.mem 17).toNat=_
    rw [BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,value,word,prime]
    change (((0%2^w)*(f.mem 16).toNat%2^w + (x.val+1))%2^w)%p=x.val+1
    have fit : x.val+1<2^w := word ▸ (f.mem 18).isLt
    rw [Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt digit]
  have leafKeep (i : ℕ) (h4 : i≠4) (h5 : i≠5) : mid.mem i=f.mem i :=
    training_leaf_frame Q ω f leafAt i h4 h5
  have doneAt (j : ℕ) (hj : j< trainingDoneOps.length) :
      Q[mid.pc+j]?=trainingDoneOps[j]?.map Assignment.instr := by
    have source := inline_append (pre++trainingLeafCode) trainingDoneCode post j (by simpa [trainingDoneCode] using hj)
    have four : trainingLeafCode.length=4 := rfl
    rw [←image]
    simpa only [firstPatternPacketCode,loc,List.length_append,four,List.append_assoc,
      trainingDoneCode,List.getElem?_map] using source
  have packed : mid.mem 0=enc (.raw x.val) := by
    change mid.mem 0=packedLabelWord w σ m 0 (.raw x.val)
    rw [leafKeep 0 (by decide) (by decide),packed_raw_label w σ m x.val x.isLt,←label]
    simp
  have init : trainingProbeRep enc mid (.symbol .guard) :=
    ⟨(leafKeep 6 (by decide) (by decide)).trans (head.trans (packed_guard_label w σ m).symm),
     (leafKeep 3 (by decide) (by decide)).trans mode⟩
  let q : ProbeAcc p := (.symbol .guard,(1,fpEnc p (.sym x.val)),false)
  obtain ⟨pcD,inD,outD,coinD,wrD,frame,model,clear4,clear5,unlocked⟩ :=
    training_probe_transition Q ω mid a q enc (.raw x.val) doneAt packed
      ((leafKeep 8 (by decide) (by decide)).trans unit) rfl init trivial
  have endAt : d=run Q ω mid trainingDoneOps.length := run_add Q ω f 4 16
  rw [endAt]
  refine ⟨scale,val,pcD.trans (by rw [loc]; rfl),inD.trans inM,outD.trans outM,coinD.trans coinM,
    model,clear4,?_,unlocked,?_,?_⟩
  · simpa [trainSink,q] using clear5
  · intro i outside
    have h4 : i≠4 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    have h5 : i≠5 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    exact (frame i outside).trans (leafKeep i h4 h5)
  · change mid.written=f.written∪regCells trainingLeafOps at wrM
    have sub : regCells trainingLeafOps⊆regCells trainingDoneOps := by rw [training_done_charge]; decide
    rw [wrD,wrM,Finset.union_assoc,Finset.union_eq_right.mpr sub]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_input_read {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ i < trainingInputCode.length,Q[c.pc+i]?=trainingInputCode[i]?)
    (symbol : ℕ) (tail : List ℕ) (input : c.input=(symbol+1)::tail)
    (unit : c.mem 8=1) (fit : symbol+1 < 2^w) :
    let d := run Q ω c trainingInputCode.length
    d.pc=c.pc+2 ∧ d.input=tail ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 0=BitVec.ofNat w symbol ∧ (d.mem 18).toNat=symbol+1 ∧
    d.written=insert 0 (insert 18 c.written) ∧
    (∀ j, j ≠ 0 → j ≠ 18 → d.mem j=c.mem j) := by
  have atRead : Q[c.pc]?=some (.read 18) := by simpa [trainingInputCode] using code 0 (by decide)
  have atSub : Q[c.pc+1]?=some (.sub 0 18 8) := code 1 (by decide)
  let a := {c.assign 18 (BitVec.ofNat w (symbol+1)) with input := tail}
  let b := a.assign 0 (BitVec.ofNat w symbol)
  have first : step Q ω c=a := by simp [step,atRead,input,a]
  have sub : BitVec.ofNat w (symbol+1) - BitVec.ofNat w 1 = BitVec.ofNat w symbol := by
    simpa only [Nat.add_sub_cancel] using
      BitVec.ofNat_sub_ofNat_of_le (w:=w) (symbol+1) 1 (by omega) (by omega)
  have apc : a.pc=c.pc+1 := rfl
  have second : step Q ω a=b := by
    rw [step,apc,atSub]
    change a.assign 0 _ = b
    have digit : a.mem 18=BitVec.ofNat w (symbol+1) := by simp [a,Config.assign]
    have one : a.mem 8=BitVec.ofNat w 1 := by simpa [a,Config.assign] using unit
    rw [digit,one,sub]
  have run2 : run Q ω c trainingInputCode.length=b := by
    change run Q ω c (1+1)=_
    rw [run_succ,run_succ,run_zero,first,second]
  rw [run2]
  refine ⟨by simp [a,b,Config.assign,Nat.add_assoc],rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · simp [a,b,Config.assign]
  · simp [a,b,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro j h0 h18
    simp [a,b,Config.assign,Function.update_of_ne h0,Function.update_of_ne h18]

end ExactPatternStream.MachineProof
end

/- Stage.PatternCountingRead -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

theorem counting_pattern_read {w σ m p : ℕ} [NeZero p] (pre post : Program)
    (ω : Tape w) (f : Config w) (a : ZMod p) (x y : Fin σ) (n : ℕ)
    (pc : f.pc=pre.length) (input : f.input=[x.val+1]) (unit : f.mem 8=1)
    (symbolFit : σ ≤ 2^w) (digitFit : x.val+1 < 2^w) (digit : x.val+1 < p)
    (prime : (f.mem 17).toNat=p) (zeroLen : f.mem 4=0) (zeroVal : f.mem 5=0) :
    let Q := pre++trainingInputCode++firstPatternPacketCode++post
    let enc := packedLabelWord w σ m 0
    let next := probeRead (.counting .guard (.raw y.val) n) (.raw x.val)
    let mid := run Q ω f 6
    let d := run Q ω f 22
    trainingProbeRep enc f (.counting .guard (.raw y.val) n) →
      (mid.mem 4).toNat=1 ∧ (mid.mem 5).toNat=x.val+1 ∧
      d.pc=pre.length+22 ∧ d.input=[] ∧ d.output=f.output ∧ d.coinPos=f.coinPos ∧
      trainingProbeRep enc d next ∧ d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=bitWord w next.locked ∧
      (∀ z, z≠0 → z≠18 → z∉regCells trainingDoneOps → d.mem z=f.mem z) ∧
      d.written=insert 0 (insert 18 f.written) ∪ regCells trainingDoneOps := by
  intro Q enc next mid d rep
  let c := run Q ω f 2
  have readAt (j : ℕ) (hj : j< trainingInputCode.length) : Q[f.pc+j]?=trainingInputCode[j]? := by
    simpa only [Q,pc,List.append_assoc] using inline_append pre trainingInputCode (firstPatternPacketCode++post) j hj
  obtain ⟨pcC,ins,outs,curC,label,word,wC,keepC⟩ := training_input_read Q ω f readAt x.val [] input unit digitFit
  change ∀ i, i≠0 → i≠18 → c.mem i=f.mem i at keepC
  have leafAt (j : ℕ) (hj : j< trainingLeafOps.length) : Q[c.pc+j]?=trainingLeafOps[j]?.map Assignment.instr := by
    simpa only [Q,firstPatternPacketCode,show c.pc=pre.length+2 from pcC.trans (congrArg (·+2) pc),
      List.length_append,show trainingInputCode.length=2 from rfl,trainingLeafCode,List.getElem?_map,List.append_assoc] using
      inline_append (pre++trainingInputCode) trainingLeafCode (trainingDoneCode++post) j (by simpa [trainingLeafCode] using hj)
  let u := run Q ω c 4
  obtain ⟨pcU,memU,inU,outU,coinU,wU⟩ := reg_circuit Q ω trainingLeafOps c leafAt
  change u.mem=regEval trainingLeafOps c.mem at memU
  have loc : u.pc=(pre++trainingInputCode++trainingLeafCode).length := by
    change u.pc=c.pc+4 at pcU
    rw [pcU,show c.pc=pre.length+2 from pcC.trans (congrArg (·+2) pc)]
    simp [List.length_append,trainingInputCode,trainingLeafCode,trainingLeafOps]
  have positive : 1 < 2^w := by omega
  have len : (u.mem 4).toNat=1 := by
    rw [memU]
    change (c.mem 4+c.mem 8).toNat=1
    rw [BitVec.toNat_add,keepC 4 (by decide) (by decide),zeroLen,keepC 8 (by decide) (by decide),unit]
    change (0%2^w+1%2^w)%2^w=1
    rw [Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt positive,Nat.mod_eq_of_lt positive]
  have val : (u.mem 5).toNat=x.val+1 := by
    rw [memU]
    change ((c.mem 5*c.mem 16+c.mem 18)%c.mem 17).toNat=_
    rw [BitVec.toNat_umod,BitVec.toNat_add,BitVec.toNat_mul,keepC 5 (by decide) (by decide),zeroVal,
      show (c.mem 18).toNat=x.val+1 from word,keepC 17 (by decide) (by decide),prime]
    change (((0%2^w)*(c.mem 16).toNat%2^w + (x.val+1))%2^w)%p=x.val+1
    rw [Nat.zero_mod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt digitFit,Nat.mod_eq_of_lt digit]
  have leafKeep (i : ℕ) (h4 : i≠4) (h5 : i≠5) : u.mem i=c.mem i :=
    training_leaf_frame Q ω c leafAt i h4 h5
  have keep (j : ℕ) (j0 : j≠0) (j18 : j≠18) (j4 : j≠4) (j5 : j≠5) : u.mem j=f.mem j :=
    (leafKeep j j4 j5).trans (keepC j j0 j18)
  have before : trainingProbeRep enc u (.counting .guard (.raw y.val) n) :=
    ⟨(keep 6 (by decide) (by decide) (by decide) (by decide)).trans rep.1,
      (keep 3 (by decide) (by decide) (by decide) (by decide)).trans rep.2.1,
      (keep 1 (by decide) (by decide) (by decide) (by decide)).trans rep.2.2.1,
      (keep 2 (by decide) (by decide) (by decide) (by decide)).trans rep.2.2.2⟩
  have raw (z : Fin σ) : enc (.raw z.val)=BitVec.ofNat w z.val := packed_raw_label w σ m _ z.isLt
  have equal : enc (.raw x.val)=enc (.raw y.val) ↔ Label.raw x.val=.raw y.val := by
    rw [raw,raw]
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (x.isLt.trans_le symbolFit),
        Nat.mod_eq_of_lt (y.isLt.trans_le symbolFit)] at h'
      exact congrArg Label.raw h'
    · intro h; exact congrArg (BitVec.ofNat w) (Label.raw.inj h)
  have completeAt (j : ℕ) (hj : j< trainingDoneOps.length) : Q[u.pc+j]?=trainingDoneOps[j]?.map Assignment.instr := by
    simpa only [Q,firstPatternPacketCode,loc,List.append_assoc,trainingDoneCode,List.getElem?_map] using
      inline_append (pre++trainingInputCode++trainingLeafCode) trainingDoneCode post j (by simpa [trainingDoneCode] using hj)
  let q : ProbeAcc p := (.counting .guard (.raw y.val) n,(1,fpEnc p (.sym x.val)),false)
  obtain ⟨pcD,inD,outD,coinD,wD,frame,model,clear4,clear5,flag⟩ := training_probe_transition
    Q ω u a q enc (.raw x.val) completeAt ((leafKeep 0 (by decide) (by decide)).trans (label.trans (raw x).symm))
    ((keep 8 (by decide) (by decide) (by decide) (by decide)).trans unit) rfl before equal
  have midEq : mid=u := run_add Q ω f 2 4
  have endEq : d=run Q ω u trainingDoneOps.length := (run_add Q ω f 6 16).trans (congrArg (fun st => run Q ω st 16) midEq)
  rw [midEq,endEq]
  refine ⟨len,val,pcD.trans (by rw [loc]; simp only [List.length_append,show trainingInputCode.length=2 from rfl,show trainingLeafCode.length=4 from rfl,show trainingDoneOps.length=16 from rfl]),inD.trans (inU.trans ins),outD.trans (outU.trans outs),
    coinD.trans (coinU.trans curC),model,clear4,?_,flag,?_,?_⟩
  · simpa [trainSink,q] using clear5
  · intro z nz n18 outside
    have h4 : z≠4 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    have h5 : z≠5 := fun h => outside (h ▸ (by rw [training_done_charge]; decide))
    exact (frame z outside).trans (keep z nz n18 h4 h5)
  · change u.written=c.written∪regCells trainingLeafOps at wU
    have sub : regCells trainingLeafOps⊆regCells trainingDoneOps := by rw [training_done_charge]; decide
    rw [wD,wU,show c.written=insert 0 (insert 18 f.written) from wC,Finset.union_assoc,Finset.union_eq_right.mpr sub]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingDispatchRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_lock_dispatch {w entry stay promote : ℕ} {Q : Program}
    (code : ∀ j < 3, Q[entry+j]? = (trainingLockCode stay promote)[j]?)
    (coins : ℕ → BitVec w) (c : Config w) (locked : Bool) (wid : 0 < w) (pc : c.pc = entry)
    (flag : c.mem 10 = if locked then 1 else 0) (one : c.mem 8 = 1) :
    let d := run Q coins c (if locked then 3 else 2)
    d.pc = (if locked then promote else stay) ∧ d.input = c.input ∧
      d.output = c.output ∧ d.coinPos = c.coinPos ∧ d.written = insert 24 c.written ∧
      (∀ j ≠ 24, d.mem j = c.mem j) := by
  have at0 : Q[entry]? = some (.sub 24 10 8) := by
    simpa [trainingLockCode] using code 0 (by decide)
  have at1 : Q[entry+1]? = some (.bltz 24 stay) := by
    simpa [trainingLockCode] using code 1 (by decide)
  have at2 : Q[entry+2]? = some (.jmp promote) := by
    simpa [trainingLockCode] using code 2 (by decide)
  have neg : (-1#w).msb = true := by simp [BitVec.neg_one_eq_allOnes, BitVec.msb_allOnes wid]
  cases locked <;>
    simp [run, Function.iterate_succ_apply', step, Config.assign, at0, at1, at2, pc, flag,
      one, neg, Nat.add_assoc]
  all_goals
    intro j h
    exact Function.update_of_ne h _ _

end ExactPatternStream.MachineProof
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

/- Stage.PatternCountingControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

private theorem lemma92PatternCountingControl_counting_untouched (u : ℕ) (h : 12 < u) : u∉regCells trainingDoneOps := by
  rw [training_done_charge]; simp only [Finset.mem_insert,Finset.mem_singleton]; omega

attribute [local irreducible] DynBrooks.run

theorem counting_round_control {w σ m p : ℕ} [NeZero p] (pre post : Program) (promote finish : ℕ)
    (ω : Tape w) (f : Config w) (a : ZMod p) (x y : Fin σ) (n left : ℕ)
    (pc : f.pc=pre.length) (input : f.input=[x.val+1]) (unit : f.mem 8=1)
    (symbolFit : σ ≤ 2^w) (digitFit : x.val+1 < 2^w) (digit : x.val+1 < p)
    (prime : (f.mem 17).toNat=p) (zeroLen : f.mem 4=0) (zeroVal : f.mem 5=0)
    (count : (f.mem 172).toNat=left) (positive : 0 < left) (cap : 2*left < 2^w) :
    let entry := pre.length
    let Q := pre++countingRoundCode entry promote finish++post
    let enc := packedLabelWord w σ m 0
    let next := probeRead (.counting .guard (.raw y.val) n) (.raw x.val)
    let target := if next.locked then promote else if left=1 then finish else entry
    let cells := Finset.range 174
    trainingProbeRep enc f (.counting .guard (.raw y.val) n) →
      ∃ t,let d := run Q ω f t
        d.pc=target ∧ d.input=[] ∧ d.output=f.output ∧ d.coinPos=f.coinPos ∧
        trainingProbeRep enc d next ∧ d.mem 4=0 ∧ d.mem 5=0 ∧
        (d.mem 172).toNat=(if next.locked then left else left-1) ∧ d.mem 8=1 ∧
        (d.mem 17).toNat=p ∧ (∀ u,12 < u → u≠18 → u≠24 → u≠172 → u≠173 → d.mem u=f.mem u) ∧
        ∀ j ≤ t,(run Q ω f j).written ⊆ f.written∪cells := by
  intro entry Q enc next target cells rep
  let guardCode := trainingLockCode (entry+25) promote
  let phase := patternPhaseCode entry finish
  let suffix := guardCode++phase++post
  have prog : pre++trainingInputCode++firstPatternPacketCode++suffix=Q := by
    simp only [Q,countingRoundCode,guardCode,phase,suffix,List.append_assoc]
  let c := run Q ω f 22
  have facts := counting_pattern_read (m:=m) pre suffix ω f a x y n pc input unit symbolFit digitFit digit prime zeroLen zeroVal rep
  rw [prog] at facts
  obtain ⟨_,_,loc,ins,outs,coin,model,cleared4,cleared5,lock,keep,writes⟩ := facts
  have ll : (pre++trainingInputCode++firstPatternPacketCode).length=entry+22 := by
    simp only [List.length_append,show trainingInputCode.length=2 from rfl,show firstPatternPacketCode.length=20 from rfl,entry]
  have positions (j : ℕ) (hj : j<3) : Q[entry+22+j]?=guardCode[j]? := by
    have z := inline_append (pre++trainingInputCode++firstPatternPacketCode) guardCode (phase++post) j hj
    rw [ll] at z
    simpa only [Q,countingRoundCode,guardCode,phase,List.append_assoc] using z
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at cap; omega)
  have notEight : 8∉regCells trainingDoneOps := by rw [training_done_charge]; decide
  have computed := training_lock_dispatch positions ω c next.locked hw loc lock
    ((keep 8 (by decide) (by decide) notEight).trans unit)
  let t₀ := if next.locked then 3 else 2
  let b := run Q ω c t₀
  obtain ⟨atB,inB,outB,coinB,wB,other⟩ := computed
  change b.pc=(if next.locked then promote else entry+25) at atB
  have protectedB (u : ℕ) (h : 12 < u) (ex : u≠18) (tag : u≠24) : b.mem u=f.mem u :=
    (other u tag).trans (keep u (by omega) ex (lemma92PatternCountingControl_counting_untouched u h))
  have countB : (b.mem 172).toNat=left := (congrArg BitVec.toNat (protectedB 172 (by decide) (by decide) (by decide))).trans count
  have primeB : (b.mem 17).toNat=p := (congrArg BitVec.toNat (protectedB 17 (by decide) (by decide) (by decide))).trans prime
  have unitB : b.mem 8=1 := (other 8 (by decide)).trans ((keep 8 (by decide) (by decide) notEight).trans unit)
  have modelB := training_probe_frame enc next (c:=c) (d:=b) (fun j hj =>
    other j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)) model
  have wb : b.written ⊆ f.written∪cells := by
    have wc : c.written ⊆ f.written∪cells := by
      rw [show c.written=insert 0 (insert 18 f.written)∪regCells trainingDoneOps from writes]
      rw [training_done_charge]
      simp [cells,Finset.insert_subset_iff,Finset.union_subset,Finset.subset_union_left]
    rw [show b.written=insert 24 c.written from wB]
    exact Finset.insert_subset (Finset.mem_union_right _ (by decide)) wc
  have both : run Q ω f (22+t₀)=b := run_add Q ω f 22 t₀
  cases hl : next.locked with
  | true =>
    refine ⟨22+t₀,?_⟩
    dsimp only
    rw [both]
    refine ⟨by simpa [target,hl] using atB,inB.trans ins,outB.trans outs,coinB.trans coin,
      modelB,(other 4 (by decide)).trans cleared4,(other 5 (by decide)).trans cleared5,
      by simpa [hl] using countB,unitB,primeB,fun z hz h18 h24 _ _ => protectedB z hz h18 h24,?_⟩
    intro j hj
    exact (PackedRAM.run_written_mono Q ω f hj).trans (both ▸ wb)
  | false =>
    have pl : (pre++trainingInputCode++firstPatternPacketCode++guardCode).length=entry+25 := by
      rw [List.length_append,ll]; rfl
    have site (j : ℕ) (hj : j<4) : Q[entry+25+j]?=phase[j]? := by
      have z := inline_append (pre++trainingInputCode++firstPatternPacketCode++guardCode) phase post j hj
      rw [pl] at z
      simpa only [Q,countingRoundCode,guardCode,phase,List.append_assoc] using z
    let t₁ := if left=1 then 3 else 4
    let d := run Q ω b t₁
    have locB : b.pc=entry+25 := by simpa [hl] using atB
    obtain ⟨atD,num,inD,outD,coinD,otherD,wD⟩ := pattern_phase_dispatch site ω b locB
      (unitB ▸ BitVec.toNat_one hw) left countB positive cap
    change d.pc=(if left=1 then finish else entry) at atD
    change (d.mem 172).toNat=left-1 at num
    have full : run Q ω f ((22+t₀)+t₁)=d := by rw [run_add,both]
    have modelD := training_probe_frame enc next (c:=b) (d:=d) (fun j hj =>
      otherD j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)
        (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)) modelB
    refine ⟨(22+t₀)+t₁,?_⟩
    dsimp only
    rw [full]
    refine ⟨by simpa [target,hl] using atD,inD.trans (inB.trans ins),outD.trans (outB.trans outs),
      coinD.trans (coinB.trans coin),modelD,(otherD 4 (by decide) (by decide)).trans ((other 4 (by decide)).trans cleared4),
      (otherD 5 (by decide) (by decide)).trans ((other 5 (by decide)).trans cleared5),
      by simpa [hl] using num,(otherD 8 (by decide) (by decide)).trans unitB,
      (congrArg BitVec.toNat (otherD 17 (by decide) (by decide))).trans primeB,?_,?_⟩
    · intro z hz h18 h24 h172 h173
      exact (otherD z h172 h173).trans (protectedB z hz h18 h24)
    · intro j hj
      apply (PackedRAM.run_written_mono Q ω f hj).trans
      rw [full,show d.written=insert 173 (insert 172 b.written) from wD]
      exact Finset.insert_subset (Finset.mem_union_right _ (by decide))
        (Finset.insert_subset (Finset.mem_union_right _ (by decide)) wb)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainBootstrapRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_bootstrap_block {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ j < trainBootstrapOps.length,
      Q[z.pc+j]? = trainBootstrapOps[j]?.map Assignment.instr)
    (σ m : ℕ) (alphabet : z.mem 171=BitVec.ofNat w σ) (len : z.mem 172=BitVec.ofNat w m)
    (one : z.mem 8=1) (nonempty : 0 < m) (hw : 0 < w) :
    let d := run Q ω z trainBootstrapOps.length
    d.pc=z.pc+trainBootstrapOps.length ∧ d.input=z.input ∧ d.output=z.output ∧
      d.coinPos=z.coinPos ∧ d.written=z.written ∪ regCells trainBootstrapOps ∧
      d.mem 6=BitVec.ofNat w σ ∧ d.mem 13=1 ∧ d.mem 14=0 ∧
      d.mem 15=BitVec.ofNat w (m+2) ∧ d.mem 3=0 ∧ d.mem 4=0 ∧
      d.mem 5=0 ∧ d.mem 10=0 ∧ d.mem 16=z.mem 16 ∧ d.mem 17=z.mem 17 ∧
      d.mem 171=z.mem 171 ∧ d.mem 172=z.mem 172 ∧
      d.mem 32=BitVec.ofNat w (m-1) := by
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω trainBootstrapOps z code
  refine ⟨pc,inp,out,coin,writes,?_⟩
  rw [mem]
  have fuel : (BitVec.ofNat w m + 1#w) + 1#w = BitVec.ofNat w (m+2) := by
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
  have clock : BitVec.ofNat w m - 1#w = BitVec.ofNat w (m-1) :=
    BitVec.ofNat_sub_ofNat_of_le m 1 (by cases w <;> simp_all) nonempty
  simp [trainBootstrapOps,regEval,Assignment.apply,RegOp.eval,alphabet,len,one,fuel,clock]

end ExactPatternStream.MachineProof
end

/- Stage.StreamHeaderRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem stream_header_block {w σ : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (P T : List (Fin σ))
    (code : ∀ j < 4, Q[j]? = streamHeaderCode[j]?)
    (fitsN : T.length < 2^w) (fitsM : P.length < 2^w) (fitsAlphabet : σ < 2^w) :
    let d := run Q ω (startConfig w P T) 4
    d.pc = 4 ∧ d.input = [] ∧ d.output = [] ∧ d.coinPos = 0 ∧
    (d.mem 170).toNat = T.length ∧ (d.mem 172).toNat = P.length ∧
    (d.mem 171).toNat = σ ∧ d.mem 8 = 1 ∧
    d.written = {8,171,172,170} ∧
    (∀ j, j ∉ ({8,171,172,170} : Finset ℕ) → d.mem j = 0) := by
  have h0 : Q[0]? = some (.read 170) := code 0 (by decide)
  have h1 : Q[1]? = some (.read 172) := code 1 (by decide)
  have h2 : Q[2]? = some (.read 171) := code 2 (by decide)
  have h3 : Q[3]? = some (.one 8) := code 3 (by decide)
  dsimp only
  have eval : run Q ω (startConfig w P T) 4 =
      ⟨4, Function.update (Function.update (Function.update (Function.update
        (fun _ => 0) 170 (BitVec.ofNat w T.length)) 172 (BitVec.ofNat w P.length))
        171 (BitVec.ofNat w σ)) 8 1,
        [],0,[],{8,171,172,170}⟩ := by
    simp [run,Function.iterate_succ_apply',startConfig,initConfig,step,Config.assign,h0,h1,h2,h3]
  rw [eval]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,?_⟩
  · simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fitsN]
  · simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fitsM]
  · simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fitsAlphabet]
  · simp
  · intro j outside
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at outside
    simp [Function.update_of_ne,outside.1,outside.2.1,outside.2.2.1,outside.2.2.2]

end ExactPatternStream.MachineProof
end

/- Stage.FirstPatternRead -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

set_option maxHeartbeats 2000000 in

theorem first_pattern_read_registers {w σ : ℕ} (P T : List (Fin σ)) (post : Program)
    (ω : Tape w) (nonempty : 0 < P.length) (nFit : T.length < 2^w)
    (primeFit : 2*(residualPrime T.length P.length σ : ℕ) < 2^w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),
      TapeDraw.readWord (fieldWord p w fits) ω = some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++ post
      ∃ d, (streamState Q P T ω 0=some d ∧ d.pc=52 ∧ d.input=[] ∧ d.output=[] ∧ d.coinPos=used ∧
        (d.mem 16).toNat=x.val ∧ (d.mem 17).toNat=p ∧ (d.mem 172).toNat=P.length ∧
        d.mem 6=BitVec.ofNat w σ ∧ d.mem 13=1 ∧ d.mem 14=0 ∧ d.mem 15=BitVec.ofNat w (P.length+2) ∧
        d.mem 3=0 ∧ d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=0 ∧ d.mem 32=BitVec.ofNat w (P.length-1) ∧
        d.written ⊆ Finset.range 174) ∧ d.mem 8=1 ∧
        (d.mem 170).toNat=T.length ∧ (d.mem 171).toNat=σ := by
  intro p x used fits sampled Q
  letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let c := startConfig w P T
  let a := run Q ω c 4
  have operand := (residual_boot_operands P.length σ T.length).trans_lt primeFit
  have hc : ∀ j < 4, Q[j]?=streamHeaderCode[j]? := by
    intro j hj; interval_cases j <;> rfl
  obtain ⟨locA,inA,outA,coinA,nA,mA,sA,_,wrA,_⟩ :=
    stream_header_block Q ω P T hc nFit (by omega) (by omega)
  have pr : ResidualPrimeBootAt Q 4 := by
    let suffix := fieldCode 35 ++ saveResidualOps.map Assignment.instr ++
      trainBootstrapOps.map Assignment.instr ++ [.read 18] ++ post
    have preLength : streamHeaderCode.length=4 := rfl
    simpa only [Q,firstPatternBootCode,suffix,List.append_assoc,preLength] using
      residual_prime_boot_append streamHeaderCode suffix
  obtain ⟨b,ab,locB,prime,argument,unit,inB,outB,coinB,keepB,wrB⟩ :=
    residual_prime_boot pr ω a locA P.length σ T.length mA sA (by omega) operand primeFit
  have fc : HasFieldCode Q 35 := by intro j hj; interval_cases j <;> rfl
  have cur : b.coinPos=0 := coinB.trans coinA
  have read : TapeDraw.readWord (fieldWord p w fits) (afterWords b.coinPos ω)=some (x,used) := by
    have zero : afterWords b.coinPos ω=ω := by
      funext j; change ω (b.coinPos+j)=ω j; rw [cur,Nat.zero_add]
    rw [zero]; exact sampled
  obtain ⟨locR,residue,curR,inR,outR,keepR,wrR⟩ :=
    inline_field_read fc fits (residualPrime _ _ _).property.two_le ω b locB
      (by rwa [argument]) unit x used read
  let r := run Q ω b (5*(used-1)+4)
  let s := run Q ω r 2
  have sc : ∀ j < saveResidualOps.length,Q[r.pc+j]?=saveResidualOps[j]?.map Assignment.instr := by
    intro j hj; rw [show r.pc=40 from locR]; change j < 2 at hj; interval_cases j <;> rfl
  obtain ⟨locS,memS,inS,outS,coinS,wrS⟩ := reg_circuit Q ω saveResidualOps r sc
  rw [show saveResidualOps.length=2 by rfl] at locS memS inS outS coinS wrS
  change s.mem=regEval saveResidualOps r.mem at memS
  have scopy : s.mem 16=r.mem 3 := by rw [memS]; simp [regEval,saveResidualOps,Assignment.apply,RegOp.eval]
  have sone : s.mem 8=1 := by rw [memS]; rfl
  have skeep (i : ℕ) (ge : 16 < i) : s.mem i=r.mem i := by
    rw [memS]
    simp [saveResidualOps,regEval,Assignment.apply,Function.update_of_ne,show i ≠ 8 by omega,show i ≠ 16 by omega]
  have header (i : ℕ) (hi : 17 < i) : s.mem i=a.mem i :=
    (skeep i (by omega)).trans ((keepR i (by omega) (by omega)).trans (keepB i hi))
  have tc : ∀ j < trainBootstrapOps.length,Q[s.pc+j]?=trainBootstrapOps[j]?.map Assignment.instr := by
    intro j hj; rw [show s.pc=42 from locS.trans (congrArg (·+2) locR)]
    change j < 10 at hj
    interval_cases j <;> rfl
  have alpha : s.mem 171=BitVec.ofNat w σ := by rw [header 171 (by decide),←sA,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have mword : s.mem 172=BitVec.ofNat w P.length := by rw [header 172 (by decide),←mA,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  let d := run Q ω s 10
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at operand; omega)
  obtain ⟨locD,inD,outD,coinD,wrD,h6,h13,h14,h15,h3,h4,h5,h10,h16,h17,_,h172,h32⟩ :=
    training_bootstrap_block Q ω s tc σ P.length alpha mword sone nonempty hw
  rw [show trainBootstrapOps.length=10 by rfl] at locD inD outD coinD wrD h6 h13 h14 h15 h3 h4 h5 h10 h16 h17 h172 h32
  have pcD : d.pc=52 := locD.trans (congrArg (·+10) (locS.trans (congrArg (·+2) locR)))
  have inputD : d.input=[] := inD.trans (inS.trans (inR.trans (inB.trans inA)))
  have reached : Reach Q ω c d := (show Reach Q ω c a from ⟨4,rfl⟩).trans
    (ab.trans ((show Reach Q ω b r from ⟨_,rfl⟩).trans
     ((show Reach Q ω r s from ⟨2,rfl⟩).trans ⟨10,rfl⟩)))
  have done : IsCompleted Q d := ⟨⟨18,by rw [pcD]; rfl⟩,inputD⟩
  have finished : streamState Q P T ω 0=some d := by
    change complete Q ω c=some d
    exact reached.complete done
  have quiet : d.output=[] := outD.trans (outS.trans (outR.trans (outB.trans outA)))
  refine ⟨d,?_,?extra⟩
  case extra =>
    have tmem : d.mem=regEval trainBootstrapOps s.mem := (reg_circuit Q ω trainBootstrapOps s tc).2.1
    have keep8 : d.mem 8=1 := by rw [tmem]; simpa [trainBootstrapOps,regEval,Assignment.apply] using sone
    have keep170 : d.mem 170=s.mem 170 := by rw [tmem]; simp [trainBootstrapOps,regEval,Assignment.apply]
    have keep171 : d.mem 171=s.mem 171 := by rw [tmem]; simp [trainBootstrapOps,regEval,Assignment.apply]
    have len170 := header 170 (by decide)
    have alph171 := header 171 (by decide)
    refine ⟨keep8,?_,?_⟩
    · simp only [d,s,r,a,c] at keep170 len170 ⊢
      exact (congrArg (fun z : BitVec w => z.toNat) (keep170.trans len170)).trans nA
    · simp only [d,s,r,a,c] at keep171 alph171 ⊢
      exact (congrArg (fun z : BitVec w => z.toNat) (keep171.trans alph171)).trans sA
  apply And.intro finished
  apply And.intro pcD
  apply And.intro inputD
  apply And.intro quiet
  apply And.intro (coinD.trans (coinS.trans (curR.trans (by rw [cur,Nat.zero_add]))))
  have baseValue : (d.mem 16).toNat=x.val := by
    simp only [d,s,r] at h16 scopy residue ⊢
    exact (congrArg (fun z : BitVec w => z.toNat) (h16.trans scopy)).trans residue
  apply And.intro baseValue
  have primeValue : (d.mem 17).toNat=p := by
    have sm := skeep 17 (by decide)
    have rm := keepR 17 (by decide) (by decide)
    simp only [d,s,r] at h17 sm rm ⊢
    exact (congrArg (fun z : BitVec w => z.toNat) (h17.trans (sm.trans rm))).trans prime
  apply And.intro primeValue
  have lengthValue : (d.mem 172).toNat=P.length := by
    have hl := header 172 (by decide)
    simp only [d,s,r,a,c] at h172 hl ⊢
    exact (congrArg (fun z : BitVec w => z.toNat) (h172.trans hl)).trans mA
  apply And.intro lengthValue
  simp only [d]
  apply And.intro h6
  apply And.intro h13
  apply And.intro h14
  apply And.intro h15
  apply And.intro h3
  apply And.intro h4
  apply And.intro h5
  apply And.intro h10
  apply And.intro h32
  have capA : a.written ⊆ Finset.range 174 := by rw [show a.written=_ from wrA]; decide
  have capB := wrB.trans (Finset.union_subset capA (by decide : Finset.range 6 ∪ {17} ⊆ Finset.range 174))
  have capR := (wrR _ le_rfl).trans (Finset.union_subset capB (by decide : ({3,4,5} : Finset ℕ) ⊆ Finset.range 174))
  have capS : s.written ⊆ Finset.range 174 := by
    change s.written=r.written∪regCells saveResidualOps at wrS
    rw [wrS]; exact Finset.union_subset capR (by decide)
  rw [wrD]; exact Finset.union_subset capS (by decide)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPatternLabel -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem first_pattern_label {w σ : ℕ} (P T : List (Fin σ)) (post : Program)
    (ω : Tape w) (nonempty : 0 < P.length) (nFit : T.length < 2^w)
    (primeFit : 2*(residualPrime T.length P.length σ : ℕ) < 2^w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),
      TapeDraw.readWord (fieldWord p w fits) ω = some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 :: post)
      ∃ d, streamState Q P T ω 0=some d ∧
        let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
        e.pc=54 ∧ e.input=[] ∧ e.output=[] ∧ e.coinPos=used ∧
          (e.mem 0).toNat=(P[0]'nonempty).val ∧ (e.mem 18).toNat=(P[0]'nonempty).val+1 ∧
          (e.mem 16).toNat=x.val ∧ (e.mem 17).toNat=p ∧ (e.mem 170).toNat=T.length ∧
          (e.mem 171).toNat=σ ∧ (e.mem 172).toNat=P.length ∧
          (∀ i, i ≠ 0 → i ≠ 18 → e.mem i=d.mem i) ∧
          e.written=insert 0 (insert 18 d.written) ∧ e.written ⊆ Finset.range 174 := by
  intro p x used fits read Q
  obtain ⟨d,⟨done,pc,_,out,cur,seed,modulus,len,_,_,_,_,_,_,_,_,_,cap⟩,unit,high,alphabet⟩ :=
    first_pattern_read_registers P T (.sub 0 18 8 :: post) ω nonempty nFit primeFit x used fits read
  let symbol := (P[0]'nonempty).val
  have packet : (streamWords P T).getD 0 0=symbol+1 := by
    cases P with
    | nil => simp at nonempty
    | cons x xs => rfl
  have operand := (residual_boot_operands P.length σ T.length).trans_lt primeFit
  have below : symbol < σ := (P[0]'nonempty).isLt
  have wordFit : symbol+1 < 2^w := by omega
  let b := feed d [(streamWords P T).getD 0 0]
  have code : ∀ i < trainingInputCode.length,Q[b.pc+i]?=trainingInputCode[i]? := by
    intro i hi
    change Q[d.pc+i]?=_
    rw [pc]
    change i < 2 at hi
    interval_cases i <;> rfl
  obtain ⟨loc,input,output,coin,label,word,foot,keep⟩ :=
    training_input_read Q ω b code symbol [] (by change [_]=[_]; rw [packet]) unit wordFit
  let e := run Q ω b 2
  have carry (i : ℕ) (h0 : i ≠ 0) (h18 : i ≠ 18) : (e.mem i).toNat=(d.mem i).toNat :=
    congrArg (fun z : BitVec w => z.toNat) (keep i h0 h18)
  have charged : e.written=insert 0 (insert 18 d.written) := foot
  refine ⟨d,done,loc.trans (congrArg (·+2) pc),input,output.trans out,coin.trans cur,?_,word,
    (carry 16 (by decide) (by decide)).trans seed,(carry 17 (by decide) (by decide)).trans modulus,
    (carry 170 (by decide) (by decide)).trans high,(carry 171 (by decide) (by decide)).trans alphabet,
    (carry 172 (by decide) (by decide)).trans len,keep,charged,?_⟩
  · change (e.mem 0).toNat=symbol
    change e.mem 0=BitVec.ofNat w symbol at label
    rw [label,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change e.written ⊆ _
    rw [charged]
    exact Finset.insert_subset_iff.mpr ⟨by decide,Finset.insert_subset_iff.mpr ⟨by decide,cap⟩⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.HashPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem hash_prime_boot_append (pre post : Program) (lenReg sigmaReg : ℕ) :
    HashPrimeBootAt (pre ++ hashPrimeBootCode pre.length lenReg sigmaReg ++ post)
      pre.length lenReg sigmaReg := by
  have fetch := inline_append pre (hashPrimeBootCode pre.length lenReg sigmaReg) post
  refine ⟨fetch 0 (by change 0 < 42; decide),?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 1+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 3 at hj
    rw [Nat.add_assoc,fetch _ (by change 10+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 13+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    change j < 7 at hj
    rw [Nat.add_assoc,fetch _ (by change 22+j < 42; omega)]
    interval_cases j <;> rfl
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 29+j < 42; omega)]
    interval_cases j <;> rfl

theorem hash_prime_boot {w entry lenReg sigmaReg : ℕ} {Q : Program}
    (code : HashPrimeBootAt Q entry lenReg sigmaReg) (ω : Tape w) (c : Config w)
    (pc : c.pc=entry) (m σ : ℕ) (len : (c.mem lenReg).toNat=m)
    (alph : (c.mem sigmaReg).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (primeFit : 2*hashPrime (hashB σ m) < 2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+42 ∧ (d.mem 3).toNat=hashPrime (hashB σ m) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 5 < i → d.mem i=c.mem i) ∧ d.written ⊆ c.written∪Finset.range 6 := by
  let k := Nat.clog 2 (bigL σ m)
  obtain ⟨lpos,kpos,lfit,powerFit,width⟩ := hash_threshold_fits m σ w lo primeFit
  let a := c.assign 0 (c.mem lenReg+c.mem sigmaReg)
  have first : step Q ω c=a := by rw [step,pc,code.add]
  have aval : (a.mem 0).toNat=m+σ := by
    simp [a,Config.assign,BitVec.toNat_add,len,alph,Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨b,ab,locB,_,countB,inB,outB,curB,wrB,keepB⟩ :=
    inline_clog code.logSum ω a (by simp [a,Config.assign,pc]) aval (by omega) sumFit
  let x := run Q ω b 3
  have xc : ∀ i < hashLengthOps.length,Q[b.pc+i]?=hashLengthOps[i]?.map Assignment.instr :=
    locB.symm ▸ code.scale
  obtain ⟨locX,memX,inX,outX,curX,wrX⟩ := reg_circuit Q ω hashLengthOps b xc
  change x.mem=regEval hashLengthOps b.mem at memX
  have xloc : x.pc=entry+13 := by change x.pc=b.pc+3 at locX; rw [locX,locB]
  have xval : (x.mem 0).toNat=bigL σ m := by
    rw [memX,hash_length_register _ _ _ countB,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨y,xy,locY,coverY,_,inY,outY,curY,wrY,keepY⟩ :=
    inline_clog code.logLength ω x xloc xval (by omega) lfit
  let z := run Q ω y 7
  have zc : ∀ i < hashTrialOps.length,Q[y.pc+i]?=hashTrialOps[i]?.map Assignment.instr :=
    locY.symm ▸ code.trial
  obtain ⟨locZ,memZ,inZ,outZ,curZ,wrZ⟩ := reg_circuit Q ω hashTrialOps y zc
  change z.mem=regEval hashTrialOps y.mem at memZ
  have zloc : z.pc=entry+29 := by change z.pc=y.pc+7 at locZ; rw [locZ,locY]
  let T := 2^(8*k-1)
  have zval : (z.mem 1).toNat=T-1 := by rw [memZ]; exact hash_trial_register _ kpos powerFit coverY
  let p := hashPrime (hashB σ m)
  have lower : T ≤ p := by
    change 2^(8*k-1) ≤ p
    rw [←width]
    exact (Nat.find_spec (Nat.exists_infinite_primes (2^(hashQ (hashB σ m)-1)))).1
  have nonzero : 2 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k] at *; omega : 1 ≤ 8*k-1)
  have minimal (j : ℕ) (hj : T-1 < j) (lt : j < p) : ¬j.Prime := by
    intro prime
    apply (Nat.find_min (Nat.exists_infinite_primes (2^(hashQ (hashB σ m)-1))) lt)
    refine ⟨?_,prime⟩
    rw [width]
    change T ≤ j
    omega
  obtain ⟨t,locD,found,trace⟩ := PrimeSearch.inline_least_prime code.prime ω z zloc zval
    (by omega) (by omega) (hashPrime_prime _) minimal primeFit
  let d := run Q ω z t
  obtain ⟨wrD,inD,outD,curD,keepD⟩ := trace t le_rfl
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨1,first⟩).trans
    (ab.trans ((show Reach Q ω b x from ⟨3,rfl⟩).trans (xy.trans
      ((show Reach Q ω y z from ⟨7,rfl⟩).trans ⟨t,rfl⟩))))
  refine ⟨d,reach,locD,found,inD.trans (inZ.trans (inY.trans (inX.trans inB))),
    outD.trans (outZ.trans (outY.trans (outX.trans outB))),
    curD.trans (curZ.trans (curY.trans (curX.trans curB))),?_,?_⟩
  · intro i hi
    have zkeep : z.mem i=y.mem i := by
      rw [memZ]
      simp [hashTrialOps,regEval,Assignment.apply,Function.update_of_ne,
        show i ≠ 1 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]
    have xkeep : x.mem i=b.mem i := by
      rw [memX]
      simp [hashLengthOps,regEval,Assignment.apply,Function.update_of_ne,show i ≠ 0 by omega]
    exact (keepD i (by simp; omega)).trans (zkeep.trans ((keepY i (by omega)).trans (xkeep.trans
      ((keepB i (by omega)).trans (Function.update_of_ne (by omega : i ≠ 0) _ _)))))
  · let R := c.written∪Finset.range 6
    have low : Finset.range 6 ⊆ R := Finset.subset_union_right
    have cap5 : Finset.range 5 ⊆ R := (Finset.range_mono (by decide : 5 ≤ 6)).trans low
    have aCap : a.written ⊆ R := Finset.insert_subset_iff.mpr ⟨low (by decide),Finset.subset_union_left⟩
    have bCap := wrB.trans (Finset.union_subset aCap cap5)
    have xCap : x.written ⊆ R := by
      change x.written=b.written∪regCells hashLengthOps at wrX
      rw [wrX]; exact Finset.union_subset bCap ((by decide : regCells hashLengthOps ⊆ Finset.range 6).trans low)
    have yCap := wrY.trans (Finset.union_subset xCap cap5)
    have zCap : z.written ⊆ R := by
      change z.written=y.written∪regCells hashTrialOps at wrZ
      rw [wrZ]; exact Finset.union_subset yCap ((by decide : regCells hashTrialOps ⊆ Finset.range 6).trans low)
    exact wrD.trans (Finset.union_subset zCap ((by decide : ({2,3,4,5} : Finset ℕ) ⊆ Finset.range 6).trans low))

end ExactPatternStream.ImplementationProof
end

/- Stage.HashPrimeBootFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem hash_prime_call_append (pre post : Program) (lenReg sigmaReg bank dst : ℕ) :
    HashPrimeCallAt (pre ++ hashPrimeCallCode pre.length lenReg sigmaReg bank dst ++ post)
      pre.length lenReg sigmaReg bank dst := by
  let saved := (copyBank 0 bank 6).map Assignment.instr
  let tail := [.bor dst 3 3] ++ (copyBank bank 0 6).map Assignment.instr ++ post
  have before : (pre++saved).length=pre.length+6 := by simp [saved]
  have fetch := inline_append pre (hashPrimeCallCode pre.length lenReg sigmaReg bank dst) post
  refine ⟨?_,?_,fetch 48 (by change 48 < 55; decide),?_⟩
  · intro j hj
    rw [fetch _ (by change j < 55; omega)]
    interval_cases j <;> rfl
  · simpa only [before,saved,tail,hashPrimeCallCode,List.append_assoc] using
      hash_prime_boot_append (pre++saved) tail lenReg sigmaReg
  · intro j hj
    rw [Nat.add_assoc,fetch _ (by change 49+j < 55; omega)]
    interval_cases j <;> rfl

theorem hash_prime_call {w entry lenReg sigmaReg bank dst : ℕ} {Q : Program}
    (code : HashPrimeCallAt Q entry lenReg sigmaReg bank dst) (ω : Tape w) (c : Config w)
    (pc : c.pc=entry) (m σ : ℕ) (len : (c.mem lenReg).toNat=m)
    (alph : (c.mem sigmaReg).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (primeFit : 2*hashPrime (hashB σ m) < 2^w)
    (safeBank : 6 ≤ bank) (safeDst : 6 ≤ dst)
    (lenOutside : lenReg < bank ∨ bank+6 ≤ lenReg)
    (alphaOutside : sigmaReg < bank ∨ bank+6 ≤ sigmaReg)
    (dstOutside : dst < bank ∨ bank+6 ≤ dst) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+55 ∧ (d.mem dst).toNat=hashPrime (hashB σ m) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i,i ≠ dst → (i < bank ∨ bank+6 ≤ i) → d.mem i=c.mem i) ∧
      ∀ j ≤ t,∀ i∈(run Q ω c j).written,
        i∈c.written ∨ i < 6 ∨ bank ≤ i ∧ i < bank+6 ∨ i=dst := by
  let a := run Q ω c 6
  have save : ∀ j < 6,Q[c.pc+j]?=(copyBank 0 bank 6)[j]?.map Assignment.instr := pc.symm ▸ code.save
  obtain ⟨locA,snapshot,otherA,inA,outA,curA,wrA⟩ :=
    copy_register_bank (src:=0) (dst:=bank) (n:=6) ω c (Or.inl (by omega)) save
  have aLen : (a.mem lenReg).toNat=m := (congrArg (fun z : BitVec w => z.toNat) (otherA lenReg lenOutside)).trans len
  have aAlpha : (a.mem sigmaReg).toNat=σ :=
    (congrArg (fun z : BitVec w => z.toNat) (otherA sigmaReg alphaOutside)).trans alph
  obtain ⟨b,ab,locB,value,inB,outB,curB,otherB,wrB⟩ :=
    hash_prime_boot code.compute ω a (locA.trans (congrArg (·+6) pc)) m σ aLen aAlpha lo sumFit primeFit
  let u := b.assign dst (b.mem 3)
  have store : step Q ω b=u := by rw [step,locB,code.publish]; simp [u]
  let d := run Q ω u 6
  have restore : ∀ j < 6,Q[u.pc+j]?=(copyBank bank 0 6)[j]?.map Assignment.instr := by
    have uloc : u.pc=entry+49 := by change b.pc+1=_; rw [locB]
    exact uloc.symm ▸ code.restore
  obtain ⟨locD,copy,otherD,inD,outD,curD,wrD⟩ :=
    copy_register_bank (src:=bank) (dst:=0) (n:=6) ω u (Or.inr (by omega)) restore
  have reached : Reach Q ω c d := (show Reach Q ω c a from ⟨6,rfl⟩).trans
    (ab.trans ((show Reach Q ω b u from ⟨1,store⟩).trans ⟨6,rfl⟩))
  obtain ⟨t,exec⟩ := reached
  have dloc : d.pc=entry+55 := by change d.pc=u.pc+6 at locD; rw [locD]; change b.pc+1+6=_; rw [locB]
  have published : (d.mem dst).toNat=hashPrime (hashB σ m) := by
    have pass : d.mem dst=u.mem dst := otherD dst (Or.inr (by omega))
    rw [pass]
    simpa [u,Config.assign] using value
  have endWrites (i : ℕ) (h : i∈d.written) :
      i∈c.written ∨ i < 6 ∨ bank ≤ i ∧ i < bank+6 ∨ i=dst := by
    rcases (wrD i).mp h with hu|low
    · change i∈insert dst b.written at hu
      rcases Finset.mem_insert.mp hu with eq|hb
      · exact Or.inr (Or.inr (Or.inr eq))
      · rcases Finset.mem_union.mp (wrB hb) with ha|scratch
        · rcases (wrA i).mp ha with hc|backup
          · exact Or.inl hc
          · exact Or.inr (Or.inr (Or.inl backup))
        · exact Or.inr (Or.inl (Finset.mem_range.mp scratch))
    · exact Or.inr (Or.inl (by omega))
  refine ⟨t,?_⟩
  dsimp only
  rw [exec]
  refine ⟨dloc,published,inD.trans (inB.trans inA),outD.trans (outB.trans outA),
    curD.trans (curB.trans curA),?_,?_⟩
  · intro i ne outside
    by_cases low : i < 6
    · have fromBank : d.mem i=u.mem (bank+i) := by simpa only [Nat.zero_add] using copy i low
      have ukeep : u.mem (bank+i)=b.mem (bank+i) := Function.update_of_ne (by omega : bank+i ≠ dst) _ _
      have orig : a.mem (bank+i)=c.mem i := by simpa only [Nat.zero_add] using snapshot i low
      exact fromBank.trans (ukeep.trans ((otherB _ (by omega)).trans orig))
    · have du : d.mem i=u.mem i := otherD i (Or.inr (by omega))
      have ub : u.mem i=b.mem i := Function.update_of_ne ne _ _
      exact du.trans (ub.trans ((otherB i (by omega)).trans (otherA i outside)))
  · intro j hj i h
    exact endWrites i (exec ▸ PackedRAM.run_written_mono Q ω c hj h)

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPatternHashField -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem first_pattern_hash_field {w σ : ℕ} (P T : List (Fin σ)) (post : Program)
    (bank dst : ℕ) (bankHigh : 174 ≤ bank) (dstHigh : bank+6 ≤ dst)
    (ω : Tape w) (nonempty : 0 < P.length) (nFit : T.length < 2^w)
    (residualFit : 2*(residualPrime T.length P.length σ : ℕ) < 2^w)
    (hashFit : 2*hashPrime (hashB σ P.length) < 2^w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),
      TapeDraw.readWord (fieldWord p w fits) ω = some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++
        (.sub 0 18 8 :: (hashPrimeCallCode 54 172 171 bank dst ++ post))
      ∃ d,streamState Q P T ω 0=some d ∧
        let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
        ∃ t,let f := run Q ω e t
          f.pc=109 ∧ (f.mem dst).toNat=hashPrime (hashB σ P.length) ∧ f.input=[] ∧
          f.output=[] ∧ f.coinPos=used ∧ (f.mem 0).toNat=(P[0]'nonempty).val ∧
          (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
          (f.mem 170).toNat=T.length ∧ (f.mem 171).toNat=σ ∧ (f.mem 172).toNat=P.length ∧
          (∀ i < 174,f.mem i=e.mem i) ∧
          ∀ j ≤ t,(run Q ω e j).written ⊆ Finset.range 174 ∪ Finset.Ico bank (bank+6) ∪ {dst} := by
  intro p x used fits read Q
  let hashBlock := hashPrimeCallCode 54 172 171 bank dst
  obtain ⟨d,done,h⟩ := first_pattern_label P T (hashBlock++post) ω nonempty nFit residualFit x used fits read
  let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
  obtain ⟨pc,input,output,coin,label,_,seed,modulus,high,alphabet,len,_,_,charged⟩ := h
  have code : HashPrimeCallAt Q 54 172 171 bank dst := by
    let pre : Program := firstPatternBootCode ++ [.read 18,.sub 0 18 8]
    have length : pre.length=54 := rfl
    simpa only [length,pre,Q,List.append_assoc,List.cons_append,List.nil_append] using
      hash_prime_call_append pre post 172 171 bank dst
  have nontrivial : 2 ≤ P.length+σ := by
    have := (P[0]'nonempty).isLt
    omega
  have sumFit := (residual_boot_operands P.length σ T.length).trans_lt residualFit
  obtain ⟨t,pcF,pub,inF,outF,curF,frame,foot⟩ :=
    hash_prime_call code ω e pc P.length σ len alphabet nontrivial sumFit hashFit
      (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr dstHigh)
  let f := run Q ω e t
  have keep (i : ℕ) (hi : i < 174) : f.mem i=e.mem i := frame i (by omega) (Or.inl (by omega))
  have val (i : ℕ) (hi : i < 174) : (f.mem i).toNat=(e.mem i).toNat :=
    congrArg (fun z : BitVec w => z.toNat) (keep i hi)
  refine ⟨d,done,t,pcF,pub,inF.trans input,outF.trans output,curF.trans coin,
    (val 0 (by decide)).trans label,(val 16 (by decide)).trans seed,(val 17 (by decide)).trans modulus,
    (val 170 (by decide)).trans high,(val 171 (by decide)).trans alphabet,
    (val 172 (by decide)).trans len,keep,?_⟩
  intro j hj i hi
  rcases foot j hj i hi with old|low|backup|published
  · exact Finset.subset_union_left (Finset.subset_union_left (charged old))
  · exact Finset.subset_union_left (Finset.subset_union_left (Finset.mem_range.mpr (by omega)))
  · exact Finset.subset_union_left (Finset.subset_union_right (Finset.mem_Ico.mpr backup))
  · exact Finset.subset_union_right (Finset.mem_singleton.mpr published)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternCountingPrefix -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport

private theorem lemma92PatternCountingPrefix_input_word {σ : ℕ} (P T : List (Fin σ)) (j : ℕ) (hj : j< P.length) :
    (streamWords P T).getD j 0=(P[j]'hj).val+1 := by
  simp only [streamWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

attribute [local irreducible] DynBrooks.run

theorem counting_wait_step_header {w σ p ph dst used j : ℕ} [NeZero p] (P T : List (Fin σ))
    (pre post : Program) (promote finish : ℕ) (ω : Tape w) (a : ZMod p) (head : Fin σ)
    (dstHigh : 174 ≤ dst) (R : Finset ℕ) (low : Finset.range 174⊆R)
    (more : j+1< P.length) (word : σ<2^w) (digit : σ< p) (cap : 2*P.length<2^w)
    (same : (P[j]'(by omega))=head) :
    let Q := pre++countingRoundCode pre.length promote finish++post
    ∀ c,streamState Q P T ω j=some c →
      CountingWait p ph P.length dst pre.length used a.val head R j c →
      ∃ d,streamState Q P T ω (j+1)=some d ∧
        CountingWait p ph P.length dst pre.length used a.val head R (j+1) d ∧
        ∀ u,(u=170 ∨ u=171) ∨ 174 ≤ u → d.mem u=c.mem u := by
  intro Q c init old
  let f := feed c [(streamWords P T).getD j 0]
  have inp : f.input=[head.val+1] := by
    change [(streamWords P T).getD j 0]=_
    rw [lemma92PatternCountingPrefix_input_word P T j (by omega),same]
  have fits : head.val+1 < 2^w := (Nat.succ_le_of_lt head.isLt).trans_lt word
  have smallDigit : head.val+1< p := (Nat.succ_le_of_lt head.isLt).trans_lt digit
  obtain ⟨t,h⟩ := counting_round_control (m:=P.length) pre post promote finish ω f a head head j
    (P.length-j) old.pc inp old.unit word.le fits smallDigit old.residual old.clearCount old.clearValue
    old.remaining (by omega) (by omega) old.probe
  let d := run Q ω f t
  have eq : probeRead (.counting .guard (.raw head.val) j) (.raw head.val)=.counting .guard (.raw head.val) (j+1) := by
    simp [probeRead]
  rw [eq] at h
  simp only [Probe.locked,Bool.false_eq_true,if_false,if_neg (show P.length-j≠1 by omega)] at h
  obtain ⟨pos,empty,outputs,coins,model,len,val,remaining,unit,prime,keep,bound⟩ := h
  have waiting : Q[pre.length]?=some (.read 18) := by
    have length : (countingRoundCode pre.length promote finish).length=29 := rfl
    have first := inline_append pre (countingRoundCode pre.length promote finish) post 0 (length ▸ (by decide : 0<29))
    rw [Nat.add_zero] at first
    exact first.trans (by rfl)
  have parked : IsCompleted Q d := ⟨⟨18,pos.symm ▸ waiting⟩,empty⟩
  have reached : Reach Q ω f d := ⟨t,rfl⟩
  have done : streamState Q P T ω (j+1)=some d := by
    change (streamState Q P T ω j).bind _=_
    rw [init]
    exact reached.complete parked
  refine ⟨d,done,?_,fun u hu => keep u (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  refine ⟨pos,empty,outputs.trans old.output,coins.trans old.cursor,model,len,val,unit,prime,
    (congrArg BitVec.toNat (keep 16 (by decide) (by decide) (by decide) (by decide) (by decide))).trans old.base,
    (congrArg BitVec.toNat (keep dst (by omega) (by omega) (by omega) (by omega) (by omega))).trans old.prime,
    remaining.trans (by omega),
    (keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.rows,
    (keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.fuel,
    (keep 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.clock,?_⟩
  exact (bound t le_rfl).trans (Finset.union_subset old.written low)

theorem counting_wait_run_header {w σ p ph dst used : ℕ} [NeZero p] (P T : List (Fin σ))
    (pre post : Program) (promote finish : ℕ) (ω : Tape w) (a : ZMod p) (head : Fin σ)
    (dstHigh : 174 ≤ dst) (R : Finset ℕ) (low : Finset.range 174⊆R)
    (word : σ<2^w) (digit : σ< p) (cap : 2*P.length<2^w) :
    let Q := pre++countingRoundCode pre.length promote finish++post
    ∀ c,streamState Q P T ω 1=some c → CountingWait p ph P.length dst pre.length used a.val head R 1 c →
    ∀ j,1≤ j → ∀ live : j< P.length, (∀ h (hj : h< j),P[h]'(hj.trans live)=head) →
      ∃ d,streamState Q P T ω j=some d ∧ CountingWait p ph P.length dst pre.length used a.val head R j d ∧
        ∀ u,(u=170 ∨ u=171) ∨ 174 ≤ u → d.mem u=c.mem u := by
  intro Q c ready start j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _ live same
    by_cases first : j=0
    · subst j; exact ⟨c,ready,start,by intros; rfl⟩
    obtain ⟨z,init,old,past⟩ := ih (by omega) (by omega) (fun h hj => same h (by omega))
    obtain ⟨d,done,state,frame⟩ := counting_wait_step_header P T pre post promote finish ω a head dstHigh R low live word digit cap
      (same j (by omega)) z init old
    exact ⟨d,done,state,fun u hu => (frame u hu).trans (past u hu)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterCache -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_cache_append (pre post : Program) (bank base : ℕ) :
    ParameterCacheAt (pre++parameterCacheCode pre.length bank base++post) pre.length bank base := by
  let saved := (copyBank 0 bank 18).map Assignment.instr
  let body := parameterCode (pre.length+18) base
  let writes := (storeParameterOps base).map Assignment.instr
  let restored := (copyBank bank 0 18).map Assignment.instr
  let tail := writes ++ restored ++ post
  have before : (pre++saved).length=pre.length+18 := by simp [saved]
  have bodyLen : body.length=80 := rfl
  have writeLen : writes.length=2 := rfl
  have untilStore : (pre++saved++body).length=pre.length+98 := by rw [List.length_append,before,bodyLen]
  have untilRestore : (pre++saved++body++writes).length=pre.length+100 := by rw [List.length_append,untilStore,writeLen]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have h := inline_append pre saved (body++tail) j (by simpa [saved] using hj)
    simpa only [saved,body,tail,writes,restored,parameterCacheCode,List.append_assoc,List.getElem?_map] using h
  · simpa only [before,saved,tail,writes,restored,parameterCacheCode,List.append_assoc] using parameter_append (pre++saved) tail base
  · intro j hj
    have h := inline_append (pre++saved++body) writes (restored++post) j (writeLen.symm ▸ hj)
    rw [untilStore] at h
    simpa only [saved,body,writes,restored,parameterCacheCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++saved++body++writes) restored post j (by simpa [restored] using hj)
    rw [untilRestore] at h
    simpa only [saved,body,writes,restored,parameterCacheCode,List.append_assoc,List.getElem?_map] using h

theorem cache_parameters {Q : Program} {entry w m σ bank base : ℕ} (code : ParameterCacheAt Q entry bank base)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (bankHigh : 174 ≤ bank) (baseHigh : bank+18 ≤ base)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (prime : (c.mem base).toNat=hashPrime (hashB σ m))
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) (blockFit : blockLen σ m < 2^w)
    (doubleFit : 2*hashQ (hashB σ m) ≤ w) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+118 ∧ (d.mem base).toNat=hashPrime (hashB σ m) ∧ (d.mem (base+1)).toNat=blockLen σ m ∧
      (d.mem (base+2)).toNat=w/(2*hashQ (hashB σ m)) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ (∀ i, i ≠ base+1 → i ≠ base+2 → (i < bank ∨ bank+18 ≤ i) → d.mem i=c.mem i) ∧
      ∀ j ≤ t,∀ i∈(run Q ω c j).written,
        i∈c.written ∨ i < 18 ∨ bank ≤ i ∧ i < bank+18 ∨ i=base+1 ∨ i=base+2 := by
  let a := run Q ω c 18
  obtain ⟨locA,snap,otherA,inA,outA,curA,wrA⟩ :=
    copy_register_bank (src:=0) (dst:=bank) (n:=18) ω c (Or.inl (by omega)) (pc.symm ▸ code.save)
  have kept (i : ℕ) (h : i < bank ∨ bank+18 ≤ i) : (a.mem i).toNat=(c.mem i).toNat :=
    congrArg (fun z : BitVec w => z.toNat) (otherA i h)
  obtain ⟨b,ab,locB,_,nRow,nGroup,_,_,otherB,inB,outB,curB,wrB⟩ :=
    run_parameters code.calculate ω a (locA.trans (congrArg (·+18) pc))
      ((kept 172 (Or.inl (by omega))).trans len) ((kept 171 (Or.inl (by omega))).trans alpha)
      lo (by omega) ((kept base (Or.inr baseHigh)).trans prime) sumFit lengthFit rawFit hw blockFit doubleFit
  let r := run Q ω b 2
  have site : ∀ j < (storeParameterOps base).length,Q[b.pc+j]?=(storeParameterOps base)[j]?.map Assignment.instr :=
    locB.symm ▸ code.store
  obtain ⟨locR,memR,inR,outR,curR,wrR⟩ := reg_circuit Q ω (storeParameterOps base) b site
  change r.mem=regEval (storeParameterOps base) b.mem at memR
  have row : r.mem (base+1)=b.mem 5 := by rw [memR]; simp [storeParameterOps,regEval,Assignment.apply,RegOp.eval]
  have group : r.mem (base+2)=b.mem 9 := by
    rw [memR]
    simp [storeParameterOps,regEval,Assignment.apply,RegOp.eval,show 9 ≠ base+1 by omega]
  have rOther (i : ℕ) (one : i ≠ base+1) (two : i ≠ base+2) : r.mem i=b.mem i := by
    rw [memR]; simp [storeParameterOps,regEval,Assignment.apply,Function.update_of_ne,one,two]
  have rloc : r.pc=entry+100 := by change r.pc=b.pc+2 at locR; rw [locR,locB]
  let d := run Q ω r 18
  obtain ⟨locD,copy,otherD,inD,outD,curD,wrD⟩ :=
    copy_register_bank (src:=bank) (dst:=0) (n:=18) ω r (Or.inr (by omega)) (rloc.symm ▸ code.restore)
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨18,rfl⟩).trans
    (ab.trans ((show Reach Q ω b r from ⟨2,rfl⟩).trans ⟨18,rfl⟩))
  obtain ⟨t,exec⟩ := reach
  have frame (i : ℕ) (one : i ≠ base+1) (two : i ≠ base+2) (outside : i < bank ∨ bank+18 ≤ i) :
      d.mem i=c.mem i := by
    by_cases low : i < 18
    · have fromBank : d.mem i=r.mem (bank+i) := by simpa only [Nat.zero_add] using copy i low
      have original : a.mem (bank+i)=c.mem i := by simpa only [Nat.zero_add] using snap i low
      exact fromBank.trans ((rOther _ (by omega) (by omega)).trans ((otherB _ (by omega)).trans original))
    · exact (otherD i (Or.inr (by omega))).trans ((rOther i one two).trans ((otherB i (by omega)).trans (otherA i outside)))
  have drow : d.mem (base+1)=b.mem 5 := (otherD _ (Or.inr (by omega))).trans row
  have dgroup : d.mem (base+2)=b.mem 9 := (otherD _ (Or.inr (by omega))).trans group
  have dprime : (d.mem base).toNat=hashPrime (hashB σ m) := by rw [frame base (by omega) (by omega) (Or.inr baseHigh),prime]
  have endWrites (i : ℕ) (h : i∈d.written) :
      i∈c.written ∨ i < 18 ∨ bank ≤ i ∧ i < bank+18 ∨ i=base+1 ∨ i=base+2 := by
    rcases (wrD i).mp h with hr|low
    · change r.written=b.written∪regCells (storeParameterOps base) at wrR
      rw [wrR,Finset.mem_union] at hr
      rcases hr with hb|num
      · rcases Finset.mem_union.mp (wrB hb) with ha|small
        · rcases (wrA i).mp ha with hc|backup
          · exact Or.inl hc
          · exact Or.inr (Or.inr (Or.inl backup))
        · exact Or.inr (Or.inl (Finset.mem_range.mp small))
      · exact Or.inr (Or.inr (Or.inr (by simpa [regCells,storeParameterOps] using num)))
    · exact Or.inr (Or.inl (by omega))
  refine ⟨t,?_⟩
  dsimp only
  rw [exec]
  refine ⟨locD.trans (congrArg (·+18) rloc),dprime,(congrArg (fun z : BitVec w => z.toNat) drow).trans nRow,
    (congrArg (fun z : BitVec w => z.toNat) dgroup).trans nGroup,
    inD.trans (inR.trans (inB.trans inA)),outD.trans (outR.trans (outB.trans outA)),
    curD.trans (curR.trans (curB.trans curA)),frame,?_⟩
  intro j hj i hi
  exact endWrites i (exec ▸ PackedRAM.run_written_mono Q ω c hj hi)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPatternRowCache -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_pattern_row_cache {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank base : ℕ) (bankHigh : 174 ≤ bank) (baseHigh : bank+18 ≤ base)
    (hm : 0 < P.length) (hmn : P.length ≤ T.length) (hn : 3 ≤ T.length) (alph : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (fits : p ≤ 2^w),TapeDraw.readWord (fieldWord p w fits) ω=some (x,used) →
      let Q := firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 ::
        (hashPrimeCallCode 54 172 171 bank base ++ (parameterCacheCode 109 bank base ++ post)))
      ∃ d,streamState Q P T ω 0=some d ∧
        let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
        ∃ t,let f := run Q ω e t
          f.pc=227 ∧ f.input=[] ∧ f.output=[] ∧ f.coinPos=used ∧ (f.mem 0).toNat=(P[0]'hm).val ∧
          (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
          (f.mem base).toNat=hashPrime (hashB σ P.length) ∧ (f.mem (base+1)).toNat=blockLen σ P.length ∧
          (f.mem (base+2)).toNat=w/(2*hashQ (hashB σ P.length)) ∧
          (∀ i < 174,f.mem i=e.mem i) ∧
          ∀ j ≤ t,(run Q ω e j).written ⊆
            Finset.range 174 ∪ Finset.Ico bank (bank+18) ∪ {base,base+1,base+2} := by
  intro p x used fits read Q
  have hσ : 1 ≤ σ := by have := (P[0]'hm).isLt; omega
  obtain ⟨nFit,rCap,hCap,sFit,lFit,aFit,hw,bFit,_,qFit,_⟩ :=
    parameter_bounds hm hmn hn hσ alph wide
  let cache := parameterCacheCode 109 bank base
  obtain ⟨d,done,th,h⟩ :=
    first_pattern_hash_field P T (cache++post) bank base bankHigh (by omega) ω hm nFit rCap hCap x used fits read
  let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
  let z := run Q ω e th
  obtain ⟨locZ,prZ,inZ,outZ,curZ,label,seed,residue,_,alpha,len,lowZ,footZ⟩ := h
  have code : ParameterCacheAt Q 109 bank base := by
    let pre := firstPatternBootCode ++ [.read 18] ++ (.sub 0 18 8 :: hashPrimeCallCode 54 172 171 bank base)
    have length : pre.length=109 := rfl
    have image := parameter_cache_append pre post bank base
    rw [length] at image
    simpa only [pre,Q,List.append_assoc,List.cons_append,List.nil_append] using image
  obtain ⟨tc,locF,prime,count,group,inF,outF,curF,keepF,footF⟩ :=
    cache_parameters code ω z locZ bankHigh baseHigh len alpha (by omega) prZ sFit lFit aFit hw (by omega) qFit.le
  let f := run Q ω z tc
  have low (i : ℕ) (hi : i < 174) : f.mem i=z.mem i := keepF i (by omega) (by omega) (Or.inl (by omega))
  have val (i : ℕ) (hi : i < 174) : (f.mem i).toNat=(z.mem i).toNat :=
    congrArg (fun a : BitVec w => a.toNat) (low i hi)
  let R := Finset.range 174 ∪ Finset.Ico bank (bank+18) ∪ {base,base+1,base+2}
  have bankMem {i : ℕ} (lo : bank ≤ i) (hi : i < bank+18) : i∈R :=
    Finset.subset_union_left (Finset.subset_union_right (Finset.mem_Ico.mpr ⟨lo,hi⟩))
  have cacheMem {i : ℕ} (v : i=base ∨ i=base+1 ∨ i=base+2) : i∈R :=
    Finset.subset_union_right (by simpa only [Finset.mem_insert,Finset.mem_singleton] using v)
  have small {i : ℕ} (hi : i < 174) : i∈R := Finset.subset_union_left (Finset.subset_union_left (Finset.mem_range.mpr hi))
  have firstFoot (j : ℕ) (hj : j ≤ th) : (run Q ω e j).written ⊆ R := by
    intro i hi
    rcases Finset.mem_union.mp (footZ j hj hi) with region|cell
    · rcases Finset.mem_union.mp region with fixed|bk
      · exact small (Finset.mem_range.mp fixed)
      · obtain ⟨a,b⟩ := Finset.mem_Ico.mp bk
        exact bankMem a (by omega)
    · exact cacheMem (Or.inl (Finset.mem_singleton.mp cell))
  refine ⟨d,done,th+tc,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨locF,inF.trans inZ,outF.trans outZ,curF.trans curZ,(val 0 (by decide)).trans label,
    (val 16 (by decide)).trans seed,(val 17 (by decide)).trans residue,prime,count,group,
    fun i hi => (low i hi).trans (lowZ i hi),?_⟩
  intro j hj
  by_cases early : j ≤ th
  · exact firstFoot j early
  · intro i hi
    rw [show j=th+(j-th) by omega,run_add] at hi
    rcases footF (j-th) (by omega) i hi with old|fixed|bk|h1|h2
    · exact firstFoot th le_rfl old
    · exact small (by omega)
    · exact bankMem bk.1 bk.2
    · exact cacheMem (Or.inr (Or.inl h1))
    · exact cacheMem (Or.inr (Or.inr h2))

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedEmptyCursor -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem install_empty_cursor {Q : Program} {w cache paused g : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (split : cache+3 ≤ paused) (fits : 512 < 2^w)
    (size : (c.mem (cache+2)).toNat=g)
    (site : ∀ j < (emptyCursorOps cache paused).length,
      Q[c.pc+j]?=(emptyCursorOps cache paused)[j]?.map Assignment.instr) :
    let d := run Q ω c 8
    d.pc=c.pc+8 ∧ (d.mem (paused+7)).toNat=512 ∧ (d.mem (paused+8)).toNat=g ∧
      (d.mem (paused+10)).toNat=0 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ u, u ≠ paused+7 → u ≠ paused+8 → u ≠ paused+10 → d.mem u=c.mem u) ∧
      ∀ j ≤ 8,(run Q ω c j).written ⊆ c.written ∪ {paused+7,paused+8,paused+10} := by
  let d := run Q ω c 8
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit Q ω (emptyCursorOps cache paused) c site
  change d.mem=regEval (emptyCursorOps cache paused) c.mem at mem
  have ptr : d.mem (paused+7)=BitVec.ofNat w 512 := by
    rw [mem]
    simp (disch := omega) only [emptyCursorOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,
      Function.update_of_ne,Function.update_self,RegOp.eval]
    simp only [show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have left : d.mem (paused+8)=c.mem (cache+2) := by
    rw [mem]
    simp (disch := omega) [emptyCursorOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have zero : d.mem (paused+10)=0 := by
    rw [mem]
    simp [emptyCursorOps,regEval,Assignment.apply,RegOp.eval]
  have keep (u : ℕ) (h7 : u ≠ paused+7) (h8 : u ≠ paused+8) (h10 : u ≠ paused+10) : d.mem u=c.mem u := by
    rw [mem]
    simp [emptyCursorOps,regEval,Assignment.apply,Function.update_of_ne,h7,h8,h10]
  have foot : d.written=c.written∪{paused+7,paused+8,paused+10} := by
    change d.written=c.written∪regCells (emptyCursorOps cache paused) at writes
    rw [writes]
    congr 1
    ext a
    simp [regCells,emptyCursorOps,or_comm,or_left_comm,or_assoc]
  dsimp only
  exact ⟨pc,by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits],
    (congrArg BitVec.toNat left).trans size,by rw [zero]; rfl,ins,outs,coins,keep,
    fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans foot.subset⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowInline -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem setup_view {w p n k base g : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (prime : (c.mem 1).toNat=p) (count : (c.mem 5).toNat=n) (keep : (c.mem 6).toNat=k)
    (ptr : (c.mem 7).toNat=base) (group : (c.mem 9).toNat=g) (cap : p*p<2^w) :
    let d:=run setup ω c 5
    d.pc=5 ∧ View d p g n k (initial base c) ∧ d.coinPos=c.coinPos ∧
      d.input=c.input ∧ d.output=c.output ∧ d.written⊆c.written∪Finset.range 18 := by
  dsimp only
  have values : (c.mem 1*c.mem 1).toNat=p*p := by
    simp [BitVec.toNat_mul,prime,Nat.mod_eq_of_lt cap]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try apply View.mk
  all_goals simp [setup,run,Function.iterate_succ_apply',step,Config.assign,pc,prime,count,keep,
      ptr,group,values,initial,Finset.insert_subset_iff]
  intro a ha
  simp [Function.update_of_ne (by omega : a≠10),Function.update_of_ne (by omega : a≠8),
    Function.update_of_ne (by omega : a≠16),Function.update_of_ne (by omega : a≠11),
    Function.update_of_ne (by omega : a≠2)]

theorem inline_row {P : Program} {b w p g n k : ℕ} [NeZero p]
    (contains : AtBoundary P code b 31) (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (s : Packed) (h : View c p g n k s)
    (keep : k≤ n) (cnt : 2*n<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R)
    (room : ∀ a, s.addr≤ a → g*a≤ g*s.addr+s.used+k → a∈R ∧ a+1<2^w)
    (old : c.written⊆R) (v : Fin n→ZMod p×ZMod p) (l : ℕ)
    (done : ((fieldPair p w fit).vector n).read (afterWords c.coinPos ω)=some (v,l)) :
    ∃ t, let d:=run P ω c t
         d.pc=b+31 ∧ View d p g 0 0 (kept s g k (List.ofFn v)) ∧
         d.coinPos=c.coinPos+l ∧ d.input=c.input ∧ d.output=c.output ∧
         ∀ j≤ t, (run P ω c j).written⊆R := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have startView : View c₀ p g n k s := h.frame (by intro a _ _ _ _; rfl)
  obtain ⟨d,re,ends,view,cursor,inp,out,_⟩:=continue_row fit hp ω n k c₀ rfl s startView keep cnt hg cap hu hv ha R fixed room old v l done
  obtain ⟨t,last,segment⟩:=inline_to_halt contains (by decide) (by decide) ω c₀ d re ends
  rw [lift] at last segment
  refine ⟨t,?_⟩
  dsimp only
  rw [last]
  have endView : View (atBase b d) p g 0 0 (kept s g k (List.ofFn v)) :=
    view.frame (by intro a _ _ _ _; rfl)
  refine ⟨congrArg (b+·) ends,endView,cursor,inp,out,?_⟩
  intro j hj
  rw [segment j hj]
  exact continue_all_clock fit hp ω c₀ rfl s startView keep cnt hg cap hu hv ha R fixed room old j

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowFrame -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks

theorem Packed.fold_frame (s : Packed) (g R a : ℕ) (xs : List ℕ)
    (hu : s.used< g) (outside : a< s.addr ∨ g*s.addr+s.used+xs.length< g*a) :
    (xs.foldl (fun st d => st.push g R d) s).mem a=s.mem a := by
  induction xs generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons] at outside
    let t:=s.push g R d
    have pos:=s.push_pos (R:=R) (d:=d) hu
    change g*t.addr+t.used=g*s.addr+s.used+1 ∧ s.addr≤ t.addr at pos
    have u : t.used< g := by
      dsimp [t,Packed.push]
      split <;> dsimp <;> omega
    have other : a≠s.addr := by rintro rfl; omega
    have next : a< t.addr ∨ g*t.addr+t.used+ds.length< g*a := by omega
    rw [List.foldl_cons,ih t u next,s.push_mem,if_neg other]

theorem kept_frame {p : ℕ} (s : Packed) (g k a : ℕ) (xs : List (ZMod p×ZMod p))
    (hu : s.used< g) (outside : a< s.addr ∨ g*s.addr+s.used+(xs.take k).length< g*a) :
    (kept s g k xs).mem a=s.mem a := by
  simpa only [kept,List.foldl_map] using s.fold_frame g (p*p) a ((xs.take k).map digit) hu (by simpa using outside)

theorem caller_frame {w p g n k : ℕ} (c d : Config w) (s : Packed) (xs : List (ZMod p×ZMod p))
    (entry : View c p g n k s) (exit : View d p g 0 0 (kept s g k xs)) (hu : s.used< g)
    (a : ℕ) (heap : 18≤ a) (outside : a< s.addr ∨ g*s.addr+s.used+(xs.take k).length< g*a) :
    d.mem a=c.mem a := by
  apply BitVec.eq_of_toNat_eq
  rw [exit.heap a heap,entry.heap a heap,kept_frame s g k a xs hu outside]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PauseRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem pause_register_bank {Q : Program} {w n saved paused : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (banks : n ≤ saved) (split : saved+n ≤ paused)
    (store : ∀ j < n, Q[c.pc+j]?=(copyBank 0 paused n)[j]?.map Assignment.instr)
    (load : ∀ j < n, Q[c.pc+n+j]?=(copyBank saved 0 n)[j]?.map Assignment.instr) :
    let d := run Q ω c (n+n)
    d.pc=c.pc+(n+n) ∧
      (∀ i < n, d.mem i=c.mem (saved+i) ∧ d.mem (paused+i)=c.mem i) ∧
      (∀ a, n ≤ a → (a < paused ∨ paused+n ≤ a) → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ j ≤ n+n, ∀ a ∈ (run Q ω c j).written,
        a ∈ c.written ∨ a < n ∨ paused ≤ a ∧ a < paused+n := by
  obtain ⟨pcA,copyA,otherA,inA,outA,coinA,writesA⟩ :=
    copy_register_bank (src:=0) (dst:=paused) (n:=n) ω c (Or.inl (by omega)) store
  let a := run Q ω c n
  have loc : a.pc=c.pc+n := pcA
  obtain ⟨pcB,copyB,otherB,inB,outB,coinB,writesB⟩ :=
    copy_register_bank (src:=saved) (dst:=0) (n:=n) ω a (Or.inr (by omega))
      (by simpa only [loc] using load)
  dsimp only
  rw [run_add]
  refine ⟨pcB.trans (by rw [loc,Nat.add_assoc]),?_,?_,inB.trans inA,outB.trans outA,coinB.trans coinA,?_⟩
  · intro i hi
    have savedAt : a.mem (saved+i)=c.mem (saved+i) := otherA _ (Or.inl (by omega))
    have pausedAt := otherB (paused+i) (Or.inr (by omega))
    constructor
    · simpa only [Nat.zero_add] using (copyB i hi).trans savedAt
    · simpa only [Nat.zero_add] using pausedAt.trans (copyA i hi)
  · intro i above outside
    exact (otherB i (Or.inr (by omega))).trans (otherA i outside)
  · intro j hj i wrote
    have final := PackedRAM.run_written_mono Q ω c hj wrote
    rw [run_add] at final
    rcases (writesB i).mp final with intermediate | low
    · rcases (writesA i).mp intermediate with initial | stored
      · exact Or.inl initial
      · exact Or.inr (Or.inr stored)
    · exact Or.inr (Or.inl (by omega))
end ExactPatternStream.MachineProof
end

/- Stage.SeedRowPause -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem row_pauses_for_training {Q : Program} {entry w p g n k bank paused : ℕ} [NeZero p]
    (contains : AtBoundary Q code entry 31)
    (save : ∀ j < 18, Q[entry+31+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr)
    (restore : ∀ j < 18, Q[entry+31+18+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr)
    (fit : p ≤ 2^w) (hp : 2 ≤ p) (ω : Tape w) (caller c : Config w)
    (pc : c.pc=entry) (s : Packed) (view : View c p g n k s)
    (saved : ∀ i < 18, c.mem (bank+i)=caller.mem i)
    (nonoverlap : 18 ≤ bank) (split : bank+18 ≤ paused) (reserved : paused+18 ≤ s.addr)
    (keep : k ≤ n) (cnt : 2*n < 2^w) (hg : 2*g < 2^w) (cap : (p*p)^g ≤ 2^w)
    (hu : s.used < g) (hv : s.value < (p*p)^s.used)
    (R : Finset ℕ) (fixed : ∀ i < 18, i ∈ R) (localBank : ∀ i < 18, paused+i ∈ R)
    (room : ∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+k → a ∈ R ∧ a+1 < 2^w)
    (old : c.written ⊆ R) (v : Fin n → ZMod p × ZMod p) (l : ℕ)
    (read : ((fieldPair p w fit).vector n).read (afterWords c.coinPos ω)=some (v,l)) :
    let next := kept s g k (List.ofFn v)
    ∃ t, let d := run Q ω c t
         d.pc=entry+67 ∧ (∀ i < 18, d.mem i=caller.mem i) ∧
           (d.mem (paused+7)).toNat=next.addr ∧ (d.mem (paused+8)).toNat=g-next.used ∧
           (d.mem (paused+10)).toNat=next.value ∧
           (∀ a, paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
           d.coinPos=c.coinPos+l ∧ d.input=c.input ∧ d.output=c.output ∧
           ∀ j ≤ t, (run Q ω c j).written ⊆ R := by
  intro next
  obtain ⟨t,exit,packed,last,inp,out,foot⟩ :=
    inline_row contains fit hp ω c pc s view keep cnt hg cap hu hv (by omega) R fixed room old v l read
  let d := run Q ω c t
  have located : d.pc=entry+31 := exit
  have image : View d p g 0 0 next := packed
  have keepBank (i : ℕ) (hi : i < 18) : d.mem (bank+i)=caller.mem i :=
    (caller_frame c d s (List.ofFn v) view image hu (bank+i) (by omega) (Or.inl (by omega))).trans (saved i hi)
  obtain ⟨atEnd,banks,other,endIn,endOut,endCoin,frame⟩ :=
    pause_register_bank (n:=18) ω d nonoverlap split (by simpa only [located] using save)
      (by simpa only [located] using restore)
  let e := run Q ω d (18+18)
  have charge : e.written ⊆ R := by
    intro a wrote
    rcases frame 36 le_rfl a wrote with oldWrite | low | high
    · exact foot t le_rfl oldWrite
    · exact fixed a low
    · have h := localBank (a-paused) (by omega)
      rwa [Nat.add_sub_of_le high.1] at h
  refine ⟨t+(18+18),?_⟩
  dsimp only
  rw [run_add]
  refine ⟨atEnd.trans (by rw [located]),fun i hi => (banks i hi).1.trans (keepBank i hi),
    (congrArg BitVec.toNat (banks 7 (by decide)).2).trans image.addr,
    (congrArg BitVec.toNat (banks 8 (by decide)).2).trans image.left,
    (congrArg BitVec.toNat (banks 10 (by decide)).2).trans image.active,
    fun a ha => (congrArg BitVec.toNat (other a (by omega) (Or.inr ha))).trans (image.heap a (by omega)),
    endCoin.trans last,endIn.trans inp,endOut.trans out,?_⟩
  intro j hj
  apply (PackedRAM.run_written_mono Q ω c hj).trans
  rw [run_add Q ω c t (18+18)]
  exact charge

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedVectorCompletion -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

namespace FilledDraw
universe u
variable {w : ℕ} {S T : Type u} [Fintype S] [Fintype T]

theorem vector_base (a : FilledDraw w S) (n : ℕ) : (a.vector n).base=a.base.vector n := by
  induction n with
  | zero => rfl
  | succ n ih => change (a.base.prod (a.vector n).base).recode _=_; rw [ih]; rfl

theorem vector_take (a : FilledDraw w S) (d n : ℕ) (h : d≤ n) (ω : Tape w) :
    (List.ofFn ((a.vector n).run ω).1).take d=List.ofFn ((a.vector d).run ω).1 := by
  induction d generalizing n ω with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have step (k : ℕ) : ((a.vector (k+1)).run ω).1 =
          Fin.cons (a.run ω).1 (((a.vector k).run (afterWords (a.run ω).2 ω)).1) := rfl
      simp only [step,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.take_succ_cons]
      rw [ih n (by omega)]

theorem vector_prefix (a : FilledDraw w S) {d n k : ℕ} (h : d≤ n) (ω : Tape w)
    (v : Fin d→S) (done : (a.base.vector d).read ω=some (v,k)) :
    (List.ofFn ((a.vector n).run ω).1).take d = List.ofFn v := by
  rw [a.vector_take _ _ h, (a.vector d).agrees ω (v,k) (by simpa [vector_base] using done)]

theorem vector_next (a : FilledDraw w S) {d n : ℕ} (hd : d< n) (ω : Tape w) :
    ((a.vector n).run ω).1 ⟨d,hd⟩ =
      (a.run (afterWords ((a.vector d).run ω).2 ω)).1 := by
  induction d generalizing n ω with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change (a.run ω).1 = (a.run (afterWords 0 ω)).1
      have z : afterWords 0 ω=ω := by ext i; simp [afterWords]
      rw [z]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      let k:=(a.run ω).2
      let τ:=afterWords k ω
      have hdn : d< n := by omega
      change ((a.vector n).run τ).1 ⟨d,hdn⟩ = (a.run (afterWords (k+((a.vector d).run τ).2) ω)).1
      rw [ih hdn]
      congr 2
      ext i; simp [τ,afterWords,Nat.add_assoc]

theorem vector_next_after (a : FilledDraw w S) {d n k : ℕ} (hd : d< n) (ω : Tape w)
    (v : Fin d→S) (done : (a.base.vector d).read ω=some (v,k)) :
    ((a.vector n).run ω).1 ⟨d,hd⟩ = (a.run (afterWords k ω)).1 := by
  rw [vector_next a hd, (a.vector d).agrees ω _ (by simpa [vector_base] using done)]

theorem value_law (a : FilledDraw w S) [Inhabited S] (E : Set S) :
    MeasurableSet ((fun ω => (a.run ω).1) ⁻¹' E) ∧
      DynBrooks.coinMeasure w ((fun ω => (a.run ω).1) ⁻¹' E) =
        ENNReal.ofReal (unifProb (fun s => s∈E)) := by
  classical
  have eqn : (fun ω => (a.run ω).1) ⁻¹' E =
      ⋃ x : E, {ω | (a.run ω).1=x.val ∧ afterWords (a.run ω).2 ω∈Set.univ} := by
    ext ω; simp
  refine ⟨eqn ▸ MeasurableSet.iUnion (fun x : E => a.measurable x.val _ MeasurableSet.univ),?_⟩
  apply Eq.trans (measure_congr ?_) (a.base.value_law E).2
  filter_upwards [a.base.ae_success] with ω h
  obtain ⟨s,_,k,done⟩ := (a.base.mem_successes Set.univ ω).mp h
  change ((a.run ω).1∈E) = (a.base.value ω∈E)
  simp [a.agrees ω _ done,TapeDraw.value,done]

end FilledDraw

theorem filled_seed_law (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    let Φ := fun ω => ((filledSeedDraw σ m pR w hfit rfit).run ω).1
    ∀ E : Set (Seeds σ m × ZMod pR), MeasurableSet (Φ ⁻¹' E) ∧
      DynBrooks.coinMeasure w (Φ ⁻¹' E) = ENNReal.ofReal (unifProb (fun s => s∈E)) :=
  (filledSeedDraw σ m pR w hfit rfit).value_law

theorem filled_seed_prefix (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    let h := FilledDraw.fill (TapeDraw.word (fieldWord _ w hfit))
    let r := FilledDraw.fill (TapeDraw.word (fieldWord _ w rfit))
    let pair := h.prod h
    let row := pair.vector (blockLen σ m)
    let full := filledSeedDraw σ m pR w hfit rfit
    ∀ (ω : Tape w) (x : ZMod pR) (kR : ℕ) (i : Fin (m+2)) (v : Fin i.val → _)
      (kRows keep : ℕ) (vals : Fin keep → _) (kVals : ℕ),
      keep ≤ blockLen σ m →
      r.base.read ω = some (x,kR) →
      (row.base.vector i.val).read (afterWords kR ω) = some (v,kRows) →
      (pair.base.vector keep).read (afterWords kRows (afterWords kR ω)) = some (vals,kVals) →
      (full.run ω).1.2=x ∧ (List.ofFn ((full.run ω).1.1 i)).take keep=List.ofFn vals := by
  intro h r pair row full ω x kR i v kRows keep vals kVals hk hR hRows hVals
  have rad := r.agrees ω _ hR
  change (r.run ω).1=x ∧
    (List.ofFn (((row.vector (m+2)).run (afterWords (r.run ω).2 ω)).1 i)).take keep=_
  rw [rad]
  refine ⟨rfl,?_⟩
  rw [row.vector_next_after i.isLt _ v hRows]
  exact pair.vector_prefix hk _ vals hVals

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedLevelPrefix -/
section
namespace ExactPatternStream.ImplementationProof

theorem level_seed_list {σ m : ℕ} (s : Seeds σ m) (i : Fin (m+2)) (L : ℕ)
    (fits : hashRounds L (hashB σ m) ≤ blockLen σ m) :
    (List.ofFn (s i)).take (hashRounds L (hashB σ m))=List.ofFn (levelSeed s i.val L) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left fits]
  · intro j hj hk
    have lim : j< hashRounds L (hashB σ m) := by simpa using hk
    have low : j< blockLen σ m := lim.trans_le fits
    simp [List.getElem_ofFn,levelSeed,i.isLt,low]

theorem sampled_level_seed (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    let h := FilledDraw.fill (TapeDraw.word (fieldWord _ w hfit))
    let r := FilledDraw.fill (TapeDraw.word (fieldWord _ w rfit))
    let pair := h.prod h
    let row := pair.vector (blockLen σ m)
    let full := filledSeedDraw σ m pR w hfit rfit
    ∀ (ω : Tape w) (x : ZMod pR) (kR : ℕ) (i : Fin (m+2)) (v : Fin i.val → _)
      (kRows L : ℕ) (vals : Fin (blockLen σ m) → _) (kVals : ℕ),
      hashRounds L (hashB σ m) ≤ blockLen σ m →
      r.base.read ω = some (x,kR) →
      (row.base.vector i.val).read (afterWords kR ω) = some (v,kRows) →
      (pair.base.vector (blockLen σ m)).read (afterWords kRows (afterWords kR ω)) = some (vals,kVals) →
      (full.run ω).1.2=x ∧
        (List.ofFn vals).take (hashRounds L (hashB σ m))=List.ofFn (levelSeed (full.run ω).1.1 i.val L) := by
  intro h r pair row full ω x kR i v kRows L vals kVals fits hr hrows done
  obtain ⟨rx,allVals⟩:=filled_seed_prefix σ m pR w hfit rfit ω x kR i v kRows (blockLen σ m) vals kVals
    le_rfl hr hrows done
  change (List.ofFn ((full.run ω).1.1 i)).take (blockLen σ m)=List.ofFn vals at allVals
  have eqn : List.ofFn ((full.run ω).1.1 i)=List.ofFn vals := by
    rw [List.take_of_length_le (by simp)] at allVals
    exact allVals
  exact ⟨rx,eqn ▸ level_seed_list (full.run ω).1.1 i L fits⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedReady -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

theorem map_after_words (w j : ℕ) :
    (DynBrooks.coinMeasure w).map (afterWords j)=DynBrooks.coinMeasure w :=
  Measure.map_infinitePi_infinitePi_of_inj (f:=fun n : ℕ => j+n) (by intro u v h; exact Nat.add_left_cancel h)

namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

theorem ready_law (a : TapeDraw w S) :
    MeasurableSet a.ready ∧ DynBrooks.coinMeasure w a.ready=1 := by
  let μ:=DynBrooks.coinMeasure w
  letI : IsProbabilityMeasure μ := by dsimp [μ,DynBrooks.coinMeasure]; infer_instance
  have mb (n j : ℕ) : MeasurableSet ((afterWords j) ⁻¹' (a.vector n).successes Set.univ) :=
    (afterWords_measurable j) ((a.vector n).successes_law _).1
  have whole : MeasurableSet a.ready := MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter (mb n))
  refine ⟨whole,(mem_ae_iff_prob_eq_one (μ:=μ) whole).mp ?_⟩
  have fixed (n j : ℕ) : (afterWords j) ⁻¹' (a.vector n).successes Set.univ ∈ae μ := by
    apply (mem_ae_iff_prob_eq_one (mb n j)).mpr
    rw [←Measure.map_apply (afterWords_measurable j) ((a.vector n).successes_law _).1]
    change (DynBrooks.coinMeasure w).map (afterWords j) _=_
    rw [map_after_words]
    exact (mem_ae_iff_prob_eq_one ((a.vector n).successes_law Set.univ).1).mp (a.vector n).ae_success
  have all : ∀ᵐ ω ∂μ, ∀ n j : ℕ, afterWords j ω ∈ (a.vector n).successes Set.univ :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fixed n))
  filter_upwards [all] with ω h
  simpa [ready] using h

theorem ready_read (a : TapeDraw w S) {ω : Tape w} (h : ω∈a.ready) (n j : ℕ) :
    ∃ v l,(a.vector n).read (afterWords j ω)=some (v,l) := by
  have u:=Set.mem_iInter.mp (Set.mem_iInter.mp h n) j
  obtain ⟨v,_,l,d⟩:=((a.vector n).mem_successes Set.univ _).mp u
  exact ⟨v,l,d⟩

end TapeDraw
end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRowAdvance -/
section
namespace ExactPatternStream.ImplementationProof.TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S]

theorem vector_snoc_read (a : TapeDraw w S) (n : ℕ) (ω : Tape w) (v : Fin n→S) (k : ℕ)
    (past : (a.vector n).read ω=some (v,k)) (x : S) (d : ℕ)
    (next : a.read (afterWords k ω)=some (x,d)) :
    (a.vector (n+1)).read ω=some (Fin.snoc v x,k+d) := by
  induction n generalizing ω k with
  | zero =>
    have hk : k=0 := by simpa [vector,unique] using congrArg (Option.map Prod.snd) past.symm
    subst k
    have shift : afterWords 0 ω=ω := by ext j; simp [afterWords]
    rw [shift] at next
    rw [vector_read_succ,next]
    simp only [vector,unique,Option.map_some,Option.some.injEq,Prod.mk.injEq,Nat.zero_add,Nat.add_zero,and_true]
    funext j
    fin_cases j
    simp [Fin.snoc_zero]
  | succ n ih =>
    rw [vector_read_succ] at past
    cases h : a.read ω with
    | none => simp [h] at past
    | some first =>
      obtain ⟨y,i⟩:=first
      simp only [h] at past
      cases tail : (a.vector n).read (afterWords i ω) with
      | none => simp [tail] at past
      | some rem =>
        obtain ⟨vs,j⟩:=rem
        simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at past
        obtain ⟨rfl,rfl⟩:=past
        have shift : afterWords j (afterWords i ω)=afterWords (i+j) ω := by
          ext z; simp [afterWords,Nat.add_assoc]
        have step:=ih (afterWords i ω) vs j tail (by rw [shift]; exact next)
        rw [vector_read_succ,h]
        simp [step,Fin.cons_snoc_eq_snoc_cons,Nat.add_assoc]

end ExactPatternStream.ImplementationProof.TapeDraw
end

/- Stage.SeedRowPauseCanonical -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem pause_canonical_level {Q : Program} {entry w σ m pR g bank paused : ℕ} [NeZero pR]
    (contains : AtBoundary Q code entry 31)
    (save : ∀ j < 18, Q[entry+31+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr)
    (restore : ∀ j < 18, Q[entry+31+18+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr)
    (hf : hashPrime (hashB σ m) ≤ 2^w) (rf : pR ≤ 2^w) :
    let p := hashPrime (hashB σ m)
    let n := blockLen σ m
    let h := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let residual := FilledDraw.fill (TapeDraw.word (fieldWord pR w rf))
    let pair := h.prod h
    let row := pair.vector n
    let full := filledSeedDraw σ m pR w hf rf
    ∀ (ω : Tape w), ω ∈ pair.base.ready →
    ∀ (caller c : Config w) (s : Packed) (i : Fin (m+2)) (L : ℕ)
      (x : ZMod pR) (kR : ℕ) (v : Fin i.val → _) (kRows : ℕ) (R : Finset ℕ),
      let k := hashRounds L (hashB σ m)
      c.pc=entry → View c p g n k s → (∀ j < 18, c.mem (bank+j)=caller.mem j) →
      18 ≤ bank → bank+18 ≤ paused → paused+18 ≤ s.addr →
      k ≤ n → 2*n < 2^w → 2*g < 2^w → (p*p)^g ≤ 2^w → s.used < g → s.value < (p*p)^s.used →
      (∀ a < 18, a ∈ R) → (∀ a < 18, paused+a ∈ R) →
      (∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+k → a ∈ R ∧ a+1 < 2^w) →
      c.written ⊆ R → c.coinPos=kR+kRows → residual.base.read ω=some (x,kR) →
      (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
      let next := (List.ofFn (levelSeed (full.run ω).1.1 i.val L)).foldl
        (fun st xy => st.push g (p*p) (digit xy)) s
      ∃ t kNew vNew, let d := run Q ω c t
        d.pc=entry+67 ∧ (full.run ω).1.2=x ∧
        (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧ d.coinPos=kR+kNew ∧
        (∀ j < 18, d.mem j=caller.mem j) ∧ (d.mem (paused+7)).toNat=next.addr ∧
        (d.mem (paused+8)).toNat=g-next.used ∧ (d.mem (paused+10)).toNat=next.value ∧
        (∀ a, paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
        d.input=c.input ∧ d.output=c.output ∧ ∀ j ≤ t, (run Q ω c j).written ⊆ R := by
  intro p n h residual pair row full ω ready caller c s i L x kR v kRows R k pc view oldRegs
    low split after keep count grp cap used val fixed localBank room old cursor draw previous next
  obtain ⟨vals,l,current⟩ := pair.base.ready_read ready n c.coinPos
  have shift : afterWords c.coinPos ω=afterWords kRows (afterWords kR ω) := by
    rw [cursor]; ext j; simp [afterWords,Nat.add_assoc]
  obtain ⟨rx,segment⟩ := sampled_level_seed σ m pR w hf rf ω x kR i v kRows L vals l
    keep draw previous (shift ▸ current)
  have head : row.base.read (afterWords kRows (afterWords kR ω))=some (vals,l) := by
    simpa only [row,FilledDraw.vector_base,←shift] using current
  have progress := row.base.vector_snoc_read i.val (afterWords kR ω) v kRows previous vals l head
  have interpret : kept s g k (List.ofFn vals)=next := by
    change ((List.ofFn vals).take k).foldl (fun st xy => st.push g (p*p) (digit xy)) s=_
    rw [segment]
  obtain ⟨t,exit,regs,addr,left,active,heap,cur,inp,out,foot⟩ :=
    row_pauses_for_training contains save restore hf (hashPrime_prime _).two_le ω caller c pc s view
      oldRegs low split after keep count grp cap used val R fixed localBank room old vals l current
  rw [interpret] at addr left active heap
  exact ⟨t,kRows+l,Fin.snoc v vals,exit,rx,progress,
    cur.trans (by rw [cursor,Nat.add_assoc]),regs,addr,left,active,heap,inp,out,foot⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_cursor_program_eq (bank cache paused : ℕ) (post : Program) :
    firstCursorPrefix bank cache paused++post=firstCursorProgram bank cache paused post := by
  simp only [firstCursorPrefix,firstCursorProgram,List.append_assoc,List.cons_append,List.nil_append]

theorem first_cursor_prefix_length (bank cache paused : ℕ) :
    (firstCursorPrefix bank cache paused).length=235 := by
  have init : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  simp only [firstCursorPrefix,List.length_append,init,List.length_cons,List.length_nil,call,parameterCacheCode,
    List.length_map,copyBank_length,calcLen,storeLen,emptyCursorOps]

private theorem lemma92SeedFirstCursor_first_cursor_site (bank cache paused : ℕ) (post : Program)
    (j : ℕ) (hj : j < (emptyCursorOps cache paused).length) :
    (firstCursorProgram bank cache paused post)[227+j]?=(emptyCursorOps cache paused)[j]?.map Assignment.instr := by
  let pre := firstPatternBootCode++[.read 18,.sub 0 18 8]++hashPrimeCallCode 54 172 171 bank cache++
    parameterCacheCode 109 bank cache
  have initial : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  have len : pre.length=227 := by
    simp only [pre,List.length_append,initial,List.length_cons,List.length_nil,call,parameterCacheCode,
      List.length_map,copyBank_length,calcLen,storeLen]
  rw [←first_cursor_program_eq,←len]
  change (pre++(emptyCursorOps cache paused).map Assignment.instr++post)[pre.length+j]?=_
  rw [inline_append pre _ post j (by simpa only [List.length_map] using hj),List.getElem?_map]

attribute [local irreducible] DynBrooks.run

theorem first_cursor_from_public {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstCursorProgram bank cache paused post
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ d,streamState Q P T ω 0=some d ∧
      let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
      ∃ t,let f := run Q ω e t
        f.pc=235 ∧ f.input=[] ∧ f.output=[] ∧ f.coinPos=used ∧
        (f.mem 0).toNat=(P[0]'hm).val ∧ (f.mem 16).toNat=x.val ∧ (f.mem 17).toNat=p ∧
        (f.mem cache).toNat=hashPrime (hashB σ P.length) ∧
        (f.mem (cache+1)).toNat=blockLen σ P.length ∧ (f.mem (cache+2)).toNat=g ∧
        (f.mem (paused+7)).toNat=512 ∧ (f.mem (paused+8)).toNat=g ∧ (f.mem (paused+10)).toNat=0 ∧
        (∀ i < 174,f.mem i=e.mem i) ∧ ∀ j ≤ t,(run Q ω e j).written ⊆ Finset.range 512 := by
  intro p x used rf draw Q g
  let init := (emptyCursorOps cache paused).map Assignment.instr
  obtain ⟨d,raw,t,loc,ins,outs,coin,label,val,preg,prime,count,group,learner,foot⟩ :=
    first_pattern_row_cache k P T (init++post) bank cache low cacheHigh hm lengths hn alphabet wide ω x used rf draw
  let e := run Q ω (feed d [(streamWords P T).getD 0 0]) 2
  let a := run Q ω e t
  have site (j : ℕ) (hj : j < (emptyCursorOps cache paused).length) :
      Q[a.pc+j]?=(emptyCursorOps cache paused)[j]?.map Assignment.instr := by
    rw [show a.pc=227 from loc]
    exact lemma92SeedFirstCursor_first_cursor_site bank cache paused post j hj
  have exp : 10 ≤ w :=
    (show 10 ≤ 8*(64*(k+2)+2) by omega).trans <| (Nat.le_mul_of_pos_right _ (MainProof.ell_pos _)).trans wide
  have fits : 512 < 2^w := (show 512 < 2^10 by decide).trans_le (Nat.pow_le_pow_right (by decide) exp)
  obtain ⟨locB,ptr,left,zero,inB,outB,coinB,keep,footB⟩ := install_empty_cursor ω a pausedHigh fits group site
  let f := run Q ω a 8
  have lowMem (i : ℕ) (hi : i ≤ cache+2) : f.mem i=a.mem i := keep i (by omega) (by omega) (by omega)
  have natMem (i : ℕ) (hi : i ≤ cache+2) : (f.mem i).toNat=(a.mem i).toNat := congrArg BitVec.toNat (lowMem i hi)
  have area : Finset.range 174 ∪ Finset.Ico bank (bank+18) ∪ {cache,cache+1,cache+2} ⊆ Finset.range 512 := by
    intro i mem
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    omega
  have cursor : ({paused+7,paused+8,paused+10}:Finset ℕ) ⊆ Finset.range 512 := by
    intro i mem
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    omega
  have final : f.written ⊆ Finset.range 512 := (footB 8 le_rfl).trans (Finset.union_subset ((foot t le_rfl).trans area) cursor)
  refine ⟨d,raw,t+8,?_⟩
  dsimp only
  rw [run_add]
  exact ⟨locB.trans (congrArg (·+8) loc),inB.trans ins,outB.trans outs,coinB.trans coin,
    (natMem 0 (by omega)).trans label,(natMem 16 (by omega)).trans val,(natMem 17 (by omega)).trans preg,
    (natMem _ (by omega)).trans prime,(natMem _ (by omega)).trans count,(natMem _ le_rfl).trans group,ptr,left,zero,
    fun i hi => (lowMem i (by omega)).trans (learner i hi),
    fun j hj => (PackedRAM.run_written_mono Q ω e hj).trans ((run_add Q ω e t 8) ▸ final)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstTraining -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow OnlineReport

attribute [local irreducible] DynBrooks.run

theorem first_training_with_cursor_header {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstCursorProgram bank cache paused (firstPatternPacketCode++post)
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ start,streamState Q P T ω 0=some start ∧
      let fed := feed start [(streamWords P T).getD 0 0]
      ∃ t,let z := run Q ω fed t
        z.pc=255 ∧ z.input=[] ∧ z.output=[] ∧ z.coinPos=used ∧
        trainingProbeRep (packedLabelWord w σ P.length 0) z (.counting .guard (.raw (P[0]'hm).val) 1) ∧
        z.mem 4=0 ∧ z.mem 5=0 ∧ z.mem 10=0 ∧
        (z.mem 16).toNat=x.val ∧ (z.mem 17).toNat=p ∧ z.mem 8=1 ∧ (z.mem 172).toNat=P.length ∧
        (z.mem cache).toNat=hashPrime (hashB σ P.length) ∧
        (z.mem (cache+1)).toNat=blockLen σ P.length ∧ (z.mem (cache+2)).toNat=g ∧
        (z.mem (paused+7)).toNat=512 ∧ (z.mem (paused+8)).toNat=g ∧ (z.mem (paused+10)).toNat=0 ∧
        (∀ j ≤ t,(run Q ω fed j).written ⊆ Finset.range 512) ∧
        z.mem 14=0 ∧ z.mem 15=BitVec.ofNat w (P.length+2) ∧ z.mem 32=BitVec.ofNat w (P.length-1) ∧ (z.mem 171).toNat=σ ∧ (z.mem 170).toNat=T.length := by
  intro p x used rf draw Q g
  letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let leaf := P[0]'hm
  let tail := firstPatternPacketCode++post
  let callback := hashPrimeCallCode 54 172 171 bank cache++(parameterCacheCode 109 bank cache++
    ((emptyCursorOps cache paused).map Assignment.instr++tail))
  have hs : 1 ≤ σ := (Nat.zero_le _).trans_lt leaf.isLt
  obtain ⟨nFit,rCap,_,_⟩ := parameter_bounds hm lengths hn hs alphabet wide
  obtain ⟨start,head,t,loc,ins,outs,cursor,lab,sample,modulus,prime,count,group,ptr,left,zero,back,foot⟩ :=
    first_cursor_from_public k P T tail bank cache paused low cacheHigh pausedHigh reserved
      hm lengths hn alphabet wide ω x used rf draw
  obtain ⟨b,hB,_,_,_,_,_,raw,_,_,textLen,alpha,len,keep,_,_⟩ :=
    first_pattern_label P T callback ω hm nFit rCap x used rf draw
  obtain ⟨a,⟨hA,_,_,_,_,_,_,_,guard,_,rows,fuel,mode,z4,z5,_,clock,_⟩,unit,_,_⟩ :=
    first_pattern_read_registers P T (.sub 0 18 8::callback) ω hm nFit rCap x used rf draw
  have h1 : start=b := Option.some.inj (head.symm.trans hB)
  have h2 : start=a := Option.some.inj (head.symm.trans hA)
  subst b
  subst a
  let fed := feed start [(streamWords P T).getD 0 0]
  let e := run Q ω fed 2
  let f := run Q ω e t
  have initial (i : ℕ) (hi : i < 174) (h0 : i ≠ 0) (h18 : i ≠ 18) : f.mem i=start.mem i :=
    (back i hi).trans (keep i h0 h18)
  have digits : leaf.val+1 < p := by
    have bound := residual_boot_operands P.length σ T.length
    have below := leaf.isLt
    change 4*(P.length+σ) ≤ 2*p at bound
    omega
  let pre := firstCursorPrefix bank cache paused
  have layout : pre++firstPatternPacketCode++post=Q := by
    rw [List.append_assoc]
    exact first_cursor_program_eq bank cache paused tail
  obtain ⟨_,_,pc,inZ,outZ,coinZ,model,clear4,clear5,clear10,frame,writes⟩ :=
    first_pattern_packet (m:=P.length) pre post Q layout ω f x leaf
      (loc.trans (first_cursor_prefix_length bank cache paused).symm)
      ((initial 8 (by decide) (by decide) (by decide)).trans unit) lab
      ((congrArg BitVec.toNat (back 18 (by decide))).trans raw) digits modulus
      ((initial 6 (by decide) (by decide) (by decide)).trans guard)
      ((initial 3 (by decide) (by decide) (by decide)).trans mode)
      ((initial 4 (by decide) (by decide) (by decide)).trans z4)
      ((initial 5 (by decide) (by decide) (by decide)).trans z5) (by omega)
  let z := run Q ω f 20
  change ∀ i∉regCells trainingDoneOps,z.mem i=f.mem i at frame
  have val (i : ℕ) (hi : 12 < i) : (z.mem i).toNat=(f.mem i).toNat := by
    apply congrArg BitVec.toNat
    apply frame
    rw [training_done_charge]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have highReg (i : ℕ) (lo : 12 < i) (hi : i < 174) (h18 : i ≠ 18) : z.mem i=start.mem i := by
    refine (frame i ?_).trans (initial i hi (by omega) h18)
    rw [training_done_charge]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have same : run Q ω fed ((2+t)+20)=z := by rw [run_add,run_add Q ω fed 2 t]
  have usedF : f.written ⊆ Finset.range 512 := foot t le_rfl
  have usedZ : z.written ⊆ Finset.range 512 := by
    change z.written=f.written∪regCells trainingDoneOps at writes
    rw [writes,training_done_charge]
    apply Finset.union_subset usedF
    intro u hu
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at hu ⊢
    omega
  refine ⟨start,head,(2+t)+20,?_⟩
  dsimp only
  rw [same]
  exact ⟨pc.trans (congrArg (·+20) (first_cursor_prefix_length bank cache paused)),
    inZ.trans ins,outZ.trans outs,coinZ.trans cursor,model,clear4,clear5,clear10,
    (val 16 (by decide)).trans sample,(val 17 (by decide)).trans modulus,
    (frame 8 (by rw [training_done_charge]; decide)).trans ((initial 8 (by decide) (by decide) (by decide)).trans unit),
    (val 172 (by decide)).trans ((congrArg BitVec.toNat (back 172 (by decide))).trans len),
    (val _ (by omega)).trans prime,(val _ (by omega)).trans count,(val _ (by omega)).trans group,
    (val _ (by omega)).trans ptr,(val _ (by omega)).trans left,(val _ (by omega)).trans zero,
    fun j hj => (PackedRAM.run_written_mono Q ω fed hj).trans (same ▸ usedZ),
    (highReg 14 (by decide) (by decide) (by decide)).trans rows,
    (highReg 15 (by decide) (by decide) (by decide)).trans fuel,
    (highReg 32 (by decide) (by decide) (by decide)).trans clock,
    (val 171 (by decide)).trans ((congrArg BitVec.toNat (back 171 (by decide))).trans alpha),
    (val 170 (by decide)).trans ((congrArg BitVec.toNat (back 170 (by decide))).trans textLen)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedFirstBoundary -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow OnlineReport

private theorem lemma92SeedFirstBoundary_first_seeded_layout (bank cache paused finish : ℕ) (post : Program) :
    let Q := firstSeededProgram bank cache paused finish post
    (∀ i < 4,Q[255+i]?=(patternPhaseCode 259 finish)[i]?) ∧ Q[259]?=some (.read 18) := by
  let pre := firstCursorPrefix bank cache paused++firstPatternPacketCode
  let phase := patternPhaseCode 259 finish
  have plen : firstPatternPacketCode.length=20 := rfl
  have len : pre.length=255 := by
    rw [show pre.length=(firstCursorPrefix bank cache paused).length+firstPatternPacketCode.length from List.length_append,
      first_cursor_prefix_length,plen]
  have width : (pre++phase).length=259 := by rw [List.length_append,len]; rfl
  have normalized : firstSeededProgram bank cache paused finish post=pre++phase++(.read 18::post) := by
    rw [firstSeededProgram,←first_cursor_program_eq]
    simp only [pre,phase,List.append_assoc]
  intro Q
  constructor
  · intro i hi
    change (firstSeededProgram bank cache paused finish post)[255+i]?=_
    rw [normalized,←len]
    exact inline_append pre phase (.read 18::post) i hi
  · change (firstSeededProgram bank cache paused finish post)[259]?=_
    rw [normalized,←width,List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl

theorem first_seeded_boundary_header {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused finish : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (small : T.length ≤ 2*P.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    ∀ (x : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (x,used) →
    let Q := firstSeededProgram bank cache paused finish post
    let g := w/(2*hashQ (hashB σ P.length))
    ∃ d,streamState Q P T ω 1=some d ∧ d.pc=259 ∧ d.input=[] ∧ d.output=[] ∧ d.coinPos=used ∧
      trainingProbeRep (packedLabelWord w σ P.length 0) d (.counting .guard (.raw (P[0]'hm).val) 1) ∧
      d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=0 ∧
      (d.mem 16).toNat=x.val ∧ (d.mem 17).toNat=p ∧ (d.mem 172).toNat=P.length-1 ∧
      (d.mem cache).toNat=hashPrime (hashB σ P.length) ∧ (d.mem (cache+1)).toNat=blockLen σ P.length ∧
      (d.mem (cache+2)).toNat=g ∧ (d.mem (paused+7)).toNat=512 ∧ (d.mem (paused+8)).toNat=g ∧
      (d.mem (paused+10)).toNat=0 ∧ d.written ⊆ Finset.range 512 ∧
      d.mem 8=1 ∧ d.mem 14=0 ∧ d.mem 15=BitVec.ofNat w (P.length+2) ∧ d.mem 32=BitVec.ofNat w (P.length-1) ∧ (d.mem 171).toNat=σ ∧ (d.mem 170).toNat=T.length := by
  intro p x used rf draw Q g
  let tail := patternPhaseCode 259 finish++(.read 18::post)
  obtain ⟨start,head,t,loc,ins,outs,coin,model,zero4,zero5,zero10,sample,prime,unit,len,ph,count,group,ptr,left,active,foot,rows,fuel,clock,alpha,textLen⟩ :=
    first_training_with_cursor_header k P T tail bank cache paused low cacheHigh pausedHigh reserved
      hm lengths hn alphabet wide ω x used rf draw
  let base := feed start [(streamWords P T).getD 0 0]
  let c := run Q ω base t
  have hs : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  obtain ⟨_,_,_,sumFit,_,_,hw,_⟩ := parameter_bounds hm lengths hn hs alphabet wide
  have safe : 2*P.length < 2^w := by omega
  have next := pattern_phase_dispatch (lemma92SeedFirstBoundary_first_seeded_layout bank cache paused finish post).1 ω c loc
    (unit ▸ BitVec.toNat_one hw) P.length len hm safe
  simp only [if_neg (show P.length≠1 by omega)] at next
  obtain ⟨pc,remaining,inD,outD,coinD,frame,writes⟩ := next
  let d := run Q ω c 4
  have reach : Reach Q ω base d := ⟨t+4,run_add Q ω base t 4⟩
  have waiting : IsCompleted Q d :=
    ⟨⟨18,pc.symm ▸ (lemma92SeedFirstBoundary_first_seeded_layout bank cache paused finish post).2⟩,inD.trans ins⟩
  change streamState Q P T ω 0=some start at head
  have done : streamState Q P T ω 1=some d := by
    change (streamState Q P T ω 0).bind _=_
    rw [head]
    exact reach.complete waiting
  have val (i : ℕ) (h : i≠172) (h' : i≠173) : (d.mem i).toNat=(c.mem i).toNat :=
    congrArg BitVec.toNat (frame i h h')
  have rep := training_probe_frame (packedLabelWord w σ P.length 0)
    (.counting .guard (.raw (P[0]'hm).val) 1) (c:=c) (d:=d)
    (fun j hj => frame j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)
      (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega)) model
  refine ⟨d,done,pc,inD.trans ins,outD.trans outs,coinD.trans coin,rep,
    (frame 4 (by decide) (by decide)).trans zero4,(frame 5 (by decide) (by decide)).trans zero5,
    (frame 10 (by decide) (by decide)).trans zero10,(val 16 (by decide) (by decide)).trans sample,
    (val 17 (by decide) (by decide)).trans prime,remaining,(val _ (by omega) (by omega)).trans ph,
    (val _ (by omega) (by omega)).trans count,(val _ (by omega) (by omega)).trans group,
    (val _ (by omega) (by omega)).trans ptr,(val _ (by omega) (by omega)).trans left,
    (val _ (by omega) (by omega)).trans active,?_,
    (frame 8 (by decide) (by decide)).trans unit,(frame 14 (by decide) (by decide)).trans rows,
    (frame 15 (by decide) (by decide)).trans fuel,(frame 32 (by decide) (by decide)).trans clock,(val 171 (by decide) (by decide)).trans alpha,
    (val 170 (by decide) (by decide)).trans textLen⟩
  change d.written=insert 173 (insert 172 c.written) at writes
  rw [writes]
  exact Finset.insert_subset (by simp) (Finset.insert_subset (by simp) (foot t le_rfl))

end ExactPatternStream.ImplementationProof
end

/- Stage.SeededPatternPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

theorem seeded_pattern_promotion_header {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused promote finish : ℕ) (low : 174 ≤ bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : cache+3 ≤ paused) (reserved : paused+18 ≤ 512)
    (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length) (small : T.length ≤ 2*P.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length ≤ w) (ω : Tape w) :
    let p : ℕ := residualPrime T.length P.length σ
    letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    let ph := hashPrime (hashB σ P.length)
    let g := w/(2*hashQ (hashB σ P.length))
    let Q := seededCountingProgram bank cache paused promote finish post
    let head := P[0]'hm
    ∀ (a : ZMod p) (used : ℕ) (rf : p ≤ 2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (a,used) →
      ∀ j,1≤ j → ∀ live : j< P.length,(∀ h (hj : h< j),P[h]'(hj.trans live)=head) → P[j]≠head →
      ∃ c t,streamState Q P T ω j=some c ∧
        let f := feed c [(streamWords P T).getD j 0]
        let d := run Q ω f t
        d.pc=promote ∧ d.input=[] ∧ d.output=[] ∧ d.coinPos=used ∧
        trainingProbeRep (packedLabelWord w σ P.length 0) d
          (.fixed .guard (.raw head.val) j (.raw P[j].val)) ∧ d.mem 4=0 ∧ d.mem 5=0 ∧
        (d.mem 16).toNat=a.val ∧ (d.mem 17).toNat=p ∧ (d.mem 172).toNat=P.length-j ∧
        d.mem 8=1 ∧ d.mem 14=0 ∧ d.mem 15=BitVec.ofNat w (P.length+2) ∧ d.mem 32=BitVec.ofNat w (P.length-1) ∧
        (d.mem cache).toNat=ph ∧ (d.mem (cache+1)).toNat=blockLen σ P.length ∧
        (d.mem (cache+2)).toNat=g ∧ (d.mem (paused+7)).toNat=512 ∧ (d.mem (paused+8)).toNat=g ∧
        (d.mem (paused+10)).toNat=0 ∧ (d.mem 171).toNat=σ ∧ (d.mem 170).toNat=T.length ∧ ∀ s≤ t,(run Q ω f s).written⊆Finset.range 512 := by
  intro p ph g Q head a used rf ok j pos live same different
  letI : NeZero p := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let pre := seededCountPrefix bank cache paused finish
  have plen : pre.length=259 := by
    change (firstCursorPrefix bank cache paused++firstPatternPacketCode++patternPhaseCode 259 finish).length=259
    simp only [List.length_append,first_cursor_prefix_length,show firstPatternPacketCode.length=20 from rfl,
      show (patternPhaseCode 259 finish).length=4 from rfl]
  let rest := Instr.sub 0 18 8 :: (firstPatternPacketCode++trainingLockCode (259+25) promote++
    patternPhaseCode 259 finish++post)
  have bootProgram : firstSeededProgram bank cache paused finish rest=Q := by
    rw [firstSeededProgram,←first_cursor_program_eq]
    simp only [Q,seededCountingProgram,seededCountPrefix,rest,countingRoundCode,trainingInputCode,List.append_assoc,
      List.nil_append,List.cons_append]
  have asLoop : pre++countingRoundCode pre.length promote finish++post=Q := by rw [plen]; rfl
  obtain ⟨d₀,done₀,pc₀,in₀,out₀,cur₀,probe₀,c4,c5,_,base₀,p₀,count₀,ph₀,n₀,g₀,addr₀,free₀,val₀,charge₀,
    unit₀,rows₀,fuel₀,clock₀,alpha₀,textLen₀⟩ :=
    first_seeded_boundary_header k P T rest bank cache paused finish low cacheHigh pausedHigh reserved
      hm lengths small hn alphabet wide ω a used rf ok
  rw [bootProgram,←asLoop] at done₀
  have start : CountingWait p ph P.length cache pre.length used a.val head (Finset.range 512) 1 d₀ :=
    ⟨pc₀.trans plen.symm,in₀,out₀,cur₀,probe₀,c4,c5,unit₀,p₀,base₀,ph₀,count₀,rows₀,fuel₀,clock₀,charge₀⟩
  have hs : 1 ≤ σ := (Nat.zero_le _).trans_lt head.isLt
  obtain ⟨_,rc,_,wc,_⟩ := parameter_bounds hm lengths hn hs alphabet wide
  have hashBound := residual_boot_operands P.length σ T.length
  have symbolFit : σ<2^w := by omega
  have digit : σ< p := by omega
  have limit : 2*P.length<2^w := by omega
  have lowArea : Finset.range 174 ⊆ Finset.range 512 := Finset.range_mono (by decide)
  obtain ⟨c,done,wait,stable⟩ := counting_wait_run_header P T pre post promote finish ω a head
    (by omega : 174 ≤ cache) (Finset.range 512) lowArea symbolFit digit limit d₀ done₀ start j pos live same
  let f := feed c [(streamWords P T).getD j 0]
  let x := P[j]'live
  have input : f.input=[x.val+1] := by
    change [(streamWords P T).getD j 0]=_
    simp only [streamWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_append_left live,
      List.getElem?_eq_getElem live,Option.map_some,Option.getD_some,x]
  have ne : Label.raw x.val ≠ .raw head.val := fun h => different (Fin.ext (Label.raw.inj h))
  have result : probeRead (.counting .guard (.raw head.val) j) (.raw x.val)=.fixed .guard (.raw head.val) j (.raw x.val) := by
    simp only [probeRead,if_neg ne]
  obtain ⟨t,facts⟩ := counting_round_control (m:=P.length) pre post promote finish ω f a x head j
    (P.length-j) wait.pc input wait.unit symbolFit.le ((Nat.succ_le_of_lt x.isLt).trans_lt symbolFit)
    ((Nat.succ_le_of_lt x.isLt).trans_lt digit) wait.residual wait.clearCount wait.clearValue wait.remaining
    (by omega) (by omega) wait.probe
  rw [asLoop,result] at facts
  simp only [Probe.locked,if_true] at facts
  obtain ⟨pc,empty,output,cursor,rep,clear4,clear5,count,unit,prime,keep,bound⟩ := facts
  have cached (u : ℕ) (hu : (u=170 ∨ u=171) ∨ 174 ≤ u) : ((run Q ω f t).mem u).toNat=(d₀.mem u).toNat :=
    congrArg BitVec.toNat ((keep u (by omega) (by omega) (by omega) (by omega) (by omega)).trans (stable u hu))
  refine ⟨c,t,asLoop ▸ done,pc,empty,output.trans wait.output,cursor.trans wait.cursor,rep,clear4,clear5,
    (congrArg BitVec.toNat (keep 16 (by decide) (by decide) (by decide) (by decide) (by decide))).trans wait.base,
    prime,count,unit,(keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wait.rows,
    (keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wait.fuel,
    (keep 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wait.clock,
    (cached _ (by omega)).trans ph₀,(cached _ (by omega)).trans n₀,(cached _ (by omega)).trans g₀,
    (cached _ (by omega)).trans addr₀,(cached _ (by omega)).trans free₀,(cached _ (by omega)).trans val₀,(cached 171 (by decide)).trans alpha₀,(cached 170 (by decide)).trans textLen₀,?_⟩
  intro s ht
  exact (bound s ht).trans (Finset.union_subset wait.written lowArea)

end ExactPatternStream.ImplementationProof
end

/- Stage.RootPromotionWidths -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem root_width_append (pre post : Program) (bank : ℕ) :
    RootWidthAt (pre++rootWidthCode pre.length bank++post) pre.length bank := by
  let save := (copyBank 0 bank 18).map Assignment.instr
  let prep := rootWidthInput.map Assignment.instr
  let log := parameterLogsCode (pre.length+20)
  let pub := rootWidthOutput.map Assignment.instr
  let back := (copyBank bank 0 18).map Assignment.instr
  have l1 : (pre++save).length=pre.length+18 := by simp [save]
  have l2 : (pre++save++prep).length=pre.length+20 := by rw [List.length_append,l1]; rfl
  have l3 : (pre++save++prep++log).length=pre.length+77 := by rw [List.length_append,l2]; rfl
  have l4 : (pre++save++prep++log++pub).length=pre.length+83 := by rw [List.length_append,l3]; rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    simpa only [save,prep,log,pub,back,rootWidthCode,List.append_assoc,List.getElem?_map] using
      inline_append pre save (prep++log++pub++back++post) j (by simpa [save] using hj)
  · intro j hj
    have h := inline_append (pre++save) prep (log++pub++back++post) j (by exact hj)
    rw [l1] at h
    simpa only [save,prep,log,pub,back,rootWidthCode,List.append_assoc,List.getElem?_map] using h
  · have h := parameter_logs_append (pre++save++prep) (pub++back++post)
    rw [l2] at h
    simpa only [save,prep,log,pub,back,rootWidthCode,List.append_assoc] using h
  · intro j hj
    have h := inline_append (pre++save++prep++log) pub (back++post) j (by exact hj)
    rw [l3] at h
    simpa only [save,prep,log,pub,back,rootWidthCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++save++prep++log++pub) back post j (by simpa [back] using hj)
    rw [l4] at h
    simpa only [save,prep,log,pub,back,rootWidthCode,List.append_assoc,List.getElem?_map] using h

attribute [local irreducible] DynBrooks.run

theorem install_root_widths {Q : Program} {entry bank w m σ j : ℕ} (layout : RootWidthAt Q entry bank)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (bankHi : 174 ≤ bank)
    (lock : (c.mem 2).toNat=j) (remaining : (c.mem 172).toNat+j=m) (alpha : (c.mem 171).toNat=σ)
    (lo : 2 ≤ m+σ) (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) (bFits : hashB σ m < 2^w)
    (uFits : levelBits σ m 0 < 2^w) :
    ∃ t, let d := run Q ω c t
      d.pc=entry+101 ∧ (d.mem 45).toNat=hashB σ m ∧ (d.mem 46).toNat=levelBits σ m 0 ∧
      (∀ i,i≠45 → i≠46 → (i < bank ∨ bank+18 ≤ i) → d.mem i=c.mem i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪Finset.range 174∪Finset.Ico bank (bank+18) := by
  let a := run Q ω c 18
  obtain ⟨pcA,snapshot,keepA,inA,outA,curA,wrA⟩ := copy_register_bank
    (src:=0) (dst:=bank) (n:=18) ω c (Or.inl (by omega)) (pc.symm ▸ layout.save)
  have posA : a.pc=entry+18 := pcA.trans (congrArg (·+18) pc)
  let b := run Q ω a 2
  obtain ⟨pcB,memB,inB,outB,curB,wrB⟩ := reg_circuit Q ω rootWidthInput a (posA.symm ▸ layout.prep)
  change b.mem=regEval rootWidthInput a.mem at memB
  have posB : b.pc=entry+20 := by change b.pc=a.pc+2 at pcB; rw [pcB,posA]
  have saved172 : a.mem 172=c.mem 172 := keepA 172 (Or.inl (by omega))
  have saved2 : a.mem 2=c.mem 2 := keepA 2 (Or.inl (by omega))
  have lengthB : (b.mem 172).toNat=m := by
    rw [memB]
    simp only [rootWidthInput,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : (172:ℕ)≠46),Function.update_of_ne (by decide : (2:ℕ)≠46),
      BitVec.toNat_add,saved172,saved2,lock,remaining,Nat.mod_eq_of_lt (by omega : m < 2^w)]
  have savedLength : b.mem 46=c.mem 172 := by rw [memB]; simp [rootWidthInput,regEval,Assignment.apply,RegOp.eval,saved172]
  have bKeep (i : ℕ) (h1 : i≠46) (h2 : i≠172) : b.mem i=a.mem i := by
    rw [memB]; simp [rootWidthInput,regEval,Assignment.apply,Function.update_of_ne,h1,h2]
  obtain ⟨z,bz,pcZ,_,valB,_,valU,keepZ,inZ,outZ,curZ,wrZ⟩ := run_parameter_logs layout.logs ω b posB lengthB
    ((congrArg BitVec.toNat ((bKeep 171 (by decide) (by decide)).trans (keepA 171 (Or.inl (by omega))))).trans alpha)
    lo sumFit lengthFit rawFit hw
  let y := run Q ω z 6
  obtain ⟨pcY,memY,inY,outY,curY,wrY⟩ := reg_circuit Q ω rootWidthOutput z (pcZ.symm ▸ layout.publish)
  change y.mem=regEval rootWidthOutput z.mem at memY
  have posY : y.pc=entry+83 := by change y.pc=z.pc+6 at pcY; rw [pcY,pcZ]
  have yBits : y.mem 45=BitVec.ofNat w (hashB σ m) := by
    rw [memY]
    simp only [rootWidthOutput,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : (9:ℕ)≠46),Function.update_of_ne (by decide : (9:ℕ)≠172),
      valB,←BitVec.ofNat_add,hashB]
    congr 1 <;> omega
  have yRaw : y.mem 46=BitVec.ofNat w (levelBits σ m 0) := by
    rw [memY]; simpa [rootWidthOutput,regEval,Assignment.apply,RegOp.eval,levelBits] using valU
  have yLength : y.mem 172=c.mem 172 := by
    rw [memY]; simpa [rootWidthOutput,regEval,Assignment.apply,RegOp.eval] using
      (keepZ 46 (by decide) (by decide)).trans savedLength
  have yKeep (i : ℕ) (h1 : i≠45) (h2 : i≠46) (h3 : i≠172) : y.mem i=z.mem i := by
    rw [memY]; simp [rootWidthOutput,regEval,Assignment.apply,Function.update_of_ne,h1,h2,h3]
  have still (i : ℕ) (hi : 18 ≤ i) (h45 : i≠45) (h46 : i≠46) (h172 : i≠172) : y.mem i=a.mem i :=
    (yKeep i h45 h46 h172).trans ((keepZ i (by omega) (by simp; omega)).trans (bKeep i h46 h172))
  let d := run Q ω y 18
  obtain ⟨pcD,restore,keepD,inD,outD,curD,wrD⟩ := copy_register_bank
    (src:=bank) (dst:=0) (n:=18) ω y (Or.inr (by omega)) (posY.symm ▸ layout.restore)
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨18,rfl⟩).trans
    ((show Reach Q ω a b from ⟨2,rfl⟩).trans (bz.trans ((show Reach Q ω z y from ⟨6,rfl⟩).trans ⟨18,rfl⟩)))
  obtain ⟨t,endAt⟩ := reach
  refine ⟨t,?_⟩
  dsimp only
  rw [endAt]
  refine ⟨pcD.trans (congrArg (·+18) posY),?_,?_,?_,inD.trans (inY.trans (inZ.trans (inB.trans inA))),
    outD.trans (outY.trans (outZ.trans (outB.trans outA))),curD.trans (curY.trans (curZ.trans (curB.trans curA))),?_⟩
  · rw [keepD 45 (Or.inr (by decide)),yBits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bFits]
  · rw [keepD 46 (Or.inr (by decide)),yRaw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt uFits]
  · intro i h45 h46 outside
    by_cases low : i < 18
    · exact (show d.mem i=y.mem (bank+i) from (by simpa only [Nat.zero_add] using restore i low)).trans
        ((still (bank+i) (by omega) (by omega) (by omega) (by omega)).trans (show a.mem (bank+i)=c.mem i from (by simpa only [Nat.zero_add] using snapshot i low)))
    rw [keepD i (Or.inr (by omega))]
    by_cases sp : i=172
    · simpa only [sp] using yLength
    exact (still i (by omega) h45 h46 sp).trans (keepA i outside)
  · let R := c.written∪Finset.range 174∪Finset.Ico bank (bank+18)
    have low : Finset.range 174 ⊆ R := Finset.subset_union_right.trans Finset.subset_union_left
    have aBound : a.written⊆R := by
      intro i hi
      rcases (wrA i).mp hi with old|atBank
      · exact Finset.subset_union_left (Finset.subset_union_left old)
      · exact Finset.subset_union_right (Finset.mem_Ico.mpr atBank)
    have bBound : b.written⊆R := by
      change b.written=a.written∪regCells rootWidthInput at wrB
      rw [wrB]; exact Finset.union_subset aBound ((by decide : regCells rootWidthInput ⊆ Finset.range 174).trans low)
    have zBound := wrZ.trans (Finset.union_subset bBound ((Finset.range_mono (by decide : 18 ≤ 174)).trans low))
    have yBound : y.written⊆R := by
      change y.written=z.written∪regCells rootWidthOutput at wrY
      rw [wrY]; exact Finset.union_subset zBound ((by decide : regCells rootWidthOutput ⊆ Finset.range 174).trans low)
    intro s hs
    apply (PackedRAM.run_written_mono Q ω c hs).trans
    rw [endAt]
    intro i hi
    rcases (wrD i).mp hi with old|ii
    · exact yBound old
    · exact low (Finset.mem_range.mpr (by omega))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem install_group_count_operands {Q : Program} {w arity u b : ℕ}
    (ω : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < 5,Q[c.pc+j]?=groupCountOps[j]?.map Assignment.instr)
    (count : (c.mem 2).toNat=arity) (child : (c.mem 46).toNat=u)
    (width : (c.mem 45).toNat=b) (fits : (arity+2)*u < 2^w) :
    let d := run Q ω c 5
    d.pc=c.pc+5 ∧ (d.mem 0).toNat=(arity+2)*u ∧ (d.mem 2).toNat=b ∧
    (∀ i, 7 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    d.coinPos=c.coinPos ∧ ∀ j ≤ 5,(run Q ω c j).written ⊆ c.written∪Finset.range 7 := by
  let d := run Q ω c 5
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit Q ω groupCountOps c site
  change d.mem=regEval groupCountOps c.mem at mem
  have av : c.mem 2=BitVec.ofNat w arity := by simp [←count]
  have uv : c.mem 46=BitVec.ofNat w u := by simp [←child]
  have total : d.mem 0=BitVec.ofNat w ((arity+2)*u) := by
    rw [mem]
    simp only [groupCountOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : (0:ℕ) ≠ 2),
      Function.update_of_ne (by decide : (2:ℕ) ≠ 6),Function.update_of_ne (by decide : (6:ℕ) ≠ 0),
      Function.update_of_ne (by decide : (46:ℕ) ≠ 0),Function.update_of_ne (by decide : (46:ℕ) ≠ 6),
      av,uv,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have width' : d.mem 2=c.mem 45 := by
    rw [mem]
    simp [groupCountOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have frame (i : ℕ) (hi : 7 ≤ i) : d.mem i=c.mem i := by
    rw [mem]
    simp (disch := omega) [groupCountOps,regEval,Assignment.apply,Function.update_of_ne]
  have small : regCells groupCountOps ⊆ Finset.range 7 := by decide
  have bound : d.written ⊆ c.written∪Finset.range 7 := by
    change (run Q ω c groupCountOps.length).written ⊆ _
    rw [writes]
    exact Finset.union_subset_union_right small
  dsimp only
  exact ⟨pc,by rw [total,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits],
    (congrArg BitVec.toNat width').trans width,frame,ins,outs,coins,
    fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans bound⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowPlacedSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem setup_row_in_caller {Q : Program} {w p n k base g : ℕ} (ω : Tape w) (c : Config w)
    (code : ∀ j < setup.length, Q[c.pc+j]?=setup[j]?)
    (prime : (c.mem 1).toNat=p) (count : (c.mem 5).toNat=n) (keep : (c.mem 6).toNat=k)
    (ptr : (c.mem 7).toNat=base) (group : (c.mem 9).toNat=g) (cap : p*p < 2^w) :
    let d := run Q ω c 5
    d.pc=c.pc+5 ∧ View d p g n k (initial base c) ∧ d.coinPos=c.coinPos ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀ a, 18 ≤ a → d.mem a=c.mem a) ∧
      ∀ j ≤ 5, (run Q ω c j).written ⊆ c.written ∪ Finset.range 18 := by
  let z := {c with pc:=0}
  have start : atBase c.pc z=c := by cases c; rfl
  have fall : ∀ I ∈ setup, FallThrough I := by
    intro I mem
    simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> trivial
  obtain ⟨same,pc⟩ := inline_block (base:=c.pc) ω code fall z rfl 5 (by decide)
  rw [start] at same
  obtain ⟨_,image,coin,inp,out,writes⟩ := setup_view ω z rfl prime count keep ptr group cap
  let last := run setup ω z 5
  have endView : View (atBase c.pc last) p g n k (initial base c) := image.frame (by intros; rfl)
  have bounded : (run Q ω c 5).written ⊆ c.written ∪ Finset.range 18 := by rw [same]; exact writes
  dsimp only
  refine ⟨?_,same ▸ endView,?_,?_,?_,?_,fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans bounded⟩
  · rw [same]; exact congrArg (c.pc+·) pc
  · rw [same]; exact coin
  · rw [same]; exact inp
  · rw [same]; exact out
  · intro a ha
    apply BitVec.eq_of_toNat_eq
    rw [same]
    exact image.heap a ha

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowCachedSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem cached_setup_row {Q : Program} {w p n k heap g base : ℕ}
    (ω : ℕ→BitVec w) (c : Config w) (high : 18 ≤ base)
    (site : ∀ j < 8,Q[c.pc+j]?=(cachedSetupCode base)[j]?)
    (prime : (c.mem base).toNat=p) (count : (c.mem (base+1)).toNat=n)
    (group : (c.mem (base+2)).toNat=g) (keep : (c.mem 6).toNat=k) (addr : (c.mem 7).toNat=heap)
    (cap : p*p < 2^w) :
    let d := run Q ω c 8
    d.pc=c.pc+8 ∧ View d p g n k (initial heap c) ∧ d.coinPos=c.coinPos ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀ i,18 ≤ i → d.mem i=c.mem i) ∧
      ∀ j ≤ 8,(run Q ω c j).written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c 3
  have prep : ∀ i < (loadParameterOps base).length,Q[c.pc+i]?=(loadParameterOps base)[i]?.map Assignment.instr := by
    intro i hi
    change i < 3 at hi
    rw [site _ (by omega)]
    interval_cases i <;> rfl
  obtain ⟨pcA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω (loadParameterOps base) c prep
  change a.mem=regEval (loadParameterOps base) c.mem at memA
  have pval : a.mem 1=c.mem base := by rw [memA]; simp [loadParameterOps,regEval,Assignment.apply,RegOp.eval]
  have nval : a.mem 5=c.mem (base+1) := by
    rw [memA]; simp (disch := omega) [loadParameterOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have gval : a.mem 9=c.mem (base+2) := by
    rw [memA]; simp (disch := omega) [loadParameterOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have preserved (i : ℕ) (h1 : i ≠ 1) (h5 : i ≠ 5) (h9 : i ≠ 9) : a.mem i=c.mem i := by
    rw [memA]; simp [loadParameterOps,regEval,Assignment.apply,Function.update_of_ne,h1,h5,h9]
  have init : ∀ j < setup.length,Q[a.pc+j]?=setup[j]? := by
    intro j hj
    change j < 5 at hj
    rw [show a.pc=c.pc+3 from pcA,Nat.add_assoc,site _ (by omega)]
    interval_cases j <;> rfl
  let d := run Q ω a 5
  obtain ⟨pcD,view,curD,inD,outD,otherD,foot⟩ := setup_row_in_caller ω a init
    ((congrArg (fun z : BitVec w => z.toNat) pval).trans prime)
    ((congrArg (fun z : BitVec w => z.toNat) nval).trans count)
    ((congrArg (fun z : BitVec w => z.toNat) (preserved 6 (by decide) (by decide) (by decide))).trans keep)
    ((congrArg (fun z : BitVec w => z.toNat) (preserved 7 (by decide) (by decide) (by decide))).trans addr)
    ((congrArg (fun z : BitVec w => z.toNat) gval).trans group) cap
  have image : View d p g n k (initial heap c) := by
    refine ⟨view.modulus,view.unit,view.todo,view.save,view.addr,view.left,view.group,view.active,view.zero,view.radix,?_⟩
    intro i hi
    exact (view.heap i hi).trans (congrArg (fun z : BitVec w => z.toNat) (preserved i (by omega) (by omega) (by omega)))
  have low : Finset.range 18 ⊆ c.written∪Finset.range 18 := Finset.subset_union_right
  have small : regCells (loadParameterOps base) ⊆ Finset.range 18 := by
    change regCells (loadParameterOps 0) ⊆ Finset.range 18
    decide
  have subA : a.written ⊆ c.written∪Finset.range 18 := by
    change a.written=c.written∪regCells (loadParameterOps base) at wrA
    rw [wrA]; exact Finset.union_subset Finset.subset_union_left (small.trans low)
  have finish : run Q ω c 8=d := run_add Q ω c 3 5
  dsimp only
  rw [finish]
  refine ⟨pcD.trans (congrArg (·+5) pcA),image,curD.trans curA,inD.trans inA,outD.trans outA,
    fun i hi => (otherD i hi).trans (preserved i (by omega) (by omega) (by omega)),?_⟩
  intro j hj
  exact (PackedRAM.run_written_mono Q ω c hj).trans (finish ▸ (foot 5 le_rfl).trans (Finset.union_subset subA low))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowResumption -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem resume_packed_row {Q : Program} {w p n k g cache paused : ℕ}
    (ω : ℕ → BitVec w) (c : Config w) (s : Packed) (cacheHigh : 18 ≤ cache)
    (pausedHigh : 18 ≤ paused) (site : ∀ j < 11,Q[c.pc+j]?=(resumeRowCode cache paused)[j]?)
    (prime : (c.mem cache).toNat=p) (count : (c.mem (cache+1)).toNat=n)
    (group : (c.mem (cache+2)).toNat=g) (keep : (c.mem 6).toNat=k) (cap : p*p < 2^w)
    (addr : (c.mem (paused+7)).toNat=s.addr) (left : (c.mem (paused+8)).toNat=g-s.used)
    (value : (c.mem (paused+10)).toNat=s.value) :
    let d := run Q ω c 11
    d.pc=c.pc+11 ∧ View d p g n k {s with mem:=fun a => (c.mem a).toNat} ∧
      d.coinPos=c.coinPos ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ a,18 ≤ a → d.mem a=c.mem a) ∧
      ∀ j ≤ 11,(run Q ω c j).written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c 8
  have first : ∀ i < 8,Q[c.pc+i]?=(cachedSetupCode cache)[i]? := by
    intro i hi
    rw [site _ (by omega)]
    interval_cases i <;> rfl
  obtain ⟨pcA,view,curA,inA,outA,upperA,writesA⟩ :=
    cached_setup_row ω c cacheHigh first prime count group keep rfl cap
  have finish : ∀ i < (resumeRegisters paused).length,
      Q[a.pc+i]?=(resumeRegisters paused)[i]?.map Assignment.instr := by
    intro i hi
    change i < 3 at hi
    rw [show a.pc=c.pc+8 from pcA,Nat.add_assoc,site _ (by omega)]
    interval_cases i <;> rfl
  let d := run Q ω a 3
  obtain ⟨pcD,memD,inD,outD,curD,writesD⟩ := reg_circuit Q ω (resumeRegisters paused) a finish
  change d.mem=regEval (resumeRegisters paused) a.mem at memD
  have other (i : ℕ) (h7 : i ≠ 7) (h8 : i ≠ 8) (h10 : i ≠ 10) : d.mem i=a.mem i := by
    rw [memD]
    simp [resumeRegisters,regEval,Assignment.apply,Function.update_of_ne,h7,h8,h10]
  have back (i : ℕ) (hi : 18 ≤ i) : d.mem i=c.mem i :=
    (other i (by omega) (by omega) (by omega)).trans (upperA i hi)
  have pausedMem (j : ℕ) : a.mem (paused+j)=c.mem (paused+j) := upperA _ (by omega)
  have image : View d p g n k {s with mem:=fun i => (c.mem i).toNat} := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.modulus
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.unit
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.todo
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.save
    · rw [memD]; simpa (disch := omega) [resumeRegisters,regEval,Assignment.apply,RegOp.eval,
        Function.update_of_ne,pausedMem] using addr
    · rw [memD]; simpa (disch := omega) [resumeRegisters,regEval,Assignment.apply,RegOp.eval,
        Function.update_of_ne,pausedMem] using left
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.group
    · rw [memD]; simpa (disch := omega) [resumeRegisters,regEval,Assignment.apply,RegOp.eval,
        Function.update_of_ne,pausedMem] using value
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.zero
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.radix
    · intro i hi; exact congrArg BitVec.toNat (back i hi)
  have same : run Q ω c 11=d := run_add Q ω c 8 3
  have endWrites : d.written ⊆ c.written∪Finset.range 18 := by
    change d.written=a.written∪regCells (resumeRegisters paused) at writesD
    rw [writesD]
    refine Finset.union_subset (writesA 8 le_rfl) (Finset.Subset.trans ?_ Finset.subset_union_right)
    change regCells (resumeRegisters 0) ⊆ Finset.range 18
    decide
  dsimp only
  rw [same]
  exact ⟨pcD.trans (congrArg (·+3) pcA),image,curD.trans curA,inD.trans inA,outD.trans outA,
    back,fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans (same ▸ endWrites)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedCode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem counted_row_append (pre post : Program) (bank cache paused : ℕ) :
    CountedRowAt (pre++countedRowCode pre.length bank cache paused++post)
      pre.length bank cache paused := by
  let s := (copyBank 0 bank 18).map Assignment.instr
  have sl : s.length=18 := by simp [s]
  let o := groupCountOps.map Assignment.instr
  have ol : o.length=5 := rfl
  let h := (hashRoundCountCode.take 21).map (offsetInstr (pre.length+23))
  have hl : h.length=21 := rfl
  let r := resumeRowCode cache paused
  have rl : r.length=11 := rfl
  let loop := (code.take 31).map (offsetInstr (pre.length+55))
  have loopl : loop.length=31 := rfl
  let a := (copyBank 0 paused 18).map Assignment.instr
  have al : a.length=18 := by simp [a]
  let z := (copyBank bank 0 18).map Assignment.instr
  have zl : z.length=18 := by simp [z]
  have end_s : (pre++s).length=pre.length+18 := by simp only [List.length_append,sl] <;> omega
  have end_o : (pre++s++o).length=pre.length+23 := by simp only [List.length_append,sl,ol] <;> omega
  have end_h : (pre++s++o++h).length=pre.length+44 := by simp only [List.length_append,sl,ol,hl] <;> omega
  have end_r : (pre++s++o++h++r).length=pre.length+55 := by simp only [List.length_append,sl,ol,hl,rl] <;> omega
  have end_loop : (pre++s++o++h++r++loop).length=pre.length+86 := by simp only [List.length_append,sl,ol,hl,rl,loopl] <;> omega
  have end_a : (pre++s++o++h++r++loop++a).length=pre.length+104 := by simp only [List.length_append,sl,ol,hl,rl,loopl,al] <;> omega
  have end_z : (pre++s++o++h++r++loop++a++z).length=pre.length+122 := by simp only [List.length_append,sl,ol,hl,rl,loopl,al,zl] <;> omega
  let Q := pre++countedRowCode pre.length bank cache paused++post
  have cut : Q=pre++s++o++h++r++loop++a++z++post := by simp only [Q,countedRowCode,s,o,h,r,loop,a,z,List.append_assoc]
  constructor
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre) s (o++h++r++loop++a++z++post) j (sl ▸ hj)
    simpa only [List.append_assoc,s,List.getElem?_map] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s) o (h++r++loop++a++z++post) j (ol ▸ hj)
    rw [end_s] at found
    simpa only [List.append_assoc,o,List.getElem?_map] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o) h (r++loop++a++z++post) j (hl ▸ hj)
    rw [end_o] at found
    simpa only [List.append_assoc,h,List.getElem?_map,List.getElem?_take_of_lt hj] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h) r (loop++a++z++post) j (rl ▸ hj)
    rw [end_h] at found
    simpa only [List.append_assoc,r] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h++r) loop (a++z++post) j (loopl ▸ hj)
    rw [end_r] at found
    simpa only [List.append_assoc,loop,List.getElem?_map,List.getElem?_take_of_lt hj] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h++r++loop) a (z++post) j (al ▸ hj)
    rw [end_loop] at found
    simpa only [List.append_assoc,a,List.getElem?_map] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h++r++loop++a) z (post) j (zl ▸ hj)
    rw [end_a] at found
    simpa only [List.append_assoc,z,List.getElem?_map] using found

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedEntry -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem enter_counted_row {Q : Program} {w p n g bank cache paused entry arity u b : ℕ}
    (site : CountedRowAt Q entry bank cache paused) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (s : Packed) (low : 46 < bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : bank+18 ≤ paused) (prime : (c.mem cache).toNat=p)
    (count : (c.mem (cache+1)).toNat=n) (group : (c.mem (cache+2)).toNat=g)
    (arityReg : (c.mem 2).toNat=arity) (child : (c.mem 46).toNat=u)
    (width : (c.mem 45).toNat=b) (room : 2*((arity+2)*u+b+4) < 2^w) (cap : p*p < 2^w)
    (addr : (c.mem (paused+7)).toNat=s.addr) (left : (c.mem (paused+8)).toNat=g-s.used)
    (value : (c.mem (paused+10)).toNat=s.value) :
    let a := run Q ω c 18
    let R := c.written∪Finset.Ico bank (bank+18)∪Finset.range 18
    ∃ t, let d := run Q ω c t
      d.pc=entry+55 ∧ View d p g n (hashRounds ((arity+2)*u) b) {s with mem:=fun j => (a.mem j).toNat} ∧
      (∀ j < 18,d.mem (bank+j)=c.mem j) ∧ (∀ j,bank+18 ≤ j → d.mem j=c.mem j) ∧
      d.coinPos=c.coinPos ∧ d.input=c.input ∧ d.output=c.output ∧
      ∀ j ≤ t,(run Q ω c j).written ⊆ R := by
  intro a R
  obtain ⟨pcA,saved,other,inA,outA,coinA,writesA⟩ :=
    copy_register_bank (src:=0) (dst:=bank) (n:=18) ω c (Or.inl (by omega))
      (by simpa only [pc] using site.saveLearner)
  have aPC : a.pc=entry+18 := pcA.trans (congrArg (·+18) pc)
  have lowA (j : ℕ) (hj : j < bank) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (other j (Or.inl hj))
  let e := run Q ω a 5
  obtain ⟨pcE,lenE,bE,frameE,inE,outE,coinE,footE⟩ := install_group_count_operands ω a
    (by simpa only [aPC] using site.operands) ((lowA _ (by omega)).trans arityReg)
    ((lowA _ (by omega)).trans child) ((lowA _ (by omega)).trans width) (by omega)
  have ePC : e.pc=entry+23 := pcE.trans (congrArg (·+5) aPC)
  obtain ⟨h,pcH,retain,inH,outH,coinH,frameH,footH⟩ :=
    inline_hash_round_count site.rounds ω e ePC lenE bE room
  let z := run Q ω e h
  have highZ (j : ℕ) (hj : 7 ≤ j) : z.mem j=a.mem j := (frameH j hj).trans (frameE j hj)
  have val (j : ℕ) (hj : bank+18 ≤ j) : (z.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat ((highZ j (by omega)).trans (other j (Or.inr hj)))
  have zPC : z.pc=entry+44 := pcH
  obtain ⟨pcD,img,coinD,inD,outD,frameD,footD⟩ := resume_packed_row ω z s (by omega : 18 ≤ cache)
    (by omega : 18 ≤ paused) (by simpa only [zPC] using site.recover)
    ((val _ cacheHigh).trans prime) ((val _ (by omega)).trans count) ((val _ (by omega)).trans group)
    retain cap ((val _ (by omega)).trans addr) ((val _ (by omega)).trans left) ((val _ (by omega)).trans value)
  have image : View (run Q ω z 11) p g n (hashRounds ((arity+2)*u) b) {s with mem:=fun j => (a.mem j).toNat} :=
    { img with heap := fun j hj => (img.heap j hj).trans (congrArg BitVec.toNat (highZ j (by omega))) }
  have boundA : a.written ⊆ R := by
    intro j hj
    exact Finset.mem_union_left _ (Finset.mem_union.mpr (((writesA j).mp hj).imp_right Finset.mem_Ico.mpr))
  have lowR : Finset.range 7 ⊆ R := (Finset.range_mono (by decide : 7 ≤ 18)).trans Finset.subset_union_right
  have boundE : e.written ⊆ R := (footE 5 le_rfl).trans (Finset.union_subset boundA lowR)
  have boundZ : z.written ⊆ R := (footH h le_rfl).trans (Finset.union_subset boundE lowR)
  have finish : run Q ω c (18+5+h+11)=run Q ω z 11 := by
    rw [run_add Q ω c (18+5+h) 11,run_add Q ω c (18+5) h,run_add Q ω c 18 5]
  refine ⟨18+5+h+11,?_⟩
  dsimp only
  rw [finish]
  refine ⟨pcD.trans (congrArg (·+11) zPC),image,?_,?_,
    coinD.trans (coinH.trans (coinE.trans coinA)),inD.trans (inH.trans (inE.trans inA)),
    outD.trans (outH.trans (outE.trans outA)),?_⟩
  · intro j hj
    exact (frameD _ (by omega)).trans ((highZ _ (by omega)).trans (by simpa only [Nat.zero_add] using saved j hj))
  · intro j hj
    exact (frameD _ (by omega)).trans ((highZ _ (by omega)).trans (other j (Or.inr hj)))
  · intro j hj
    apply (PackedRAM.run_written_mono Q ω c hj).trans
    rw [finish]
    exact (footD 11 le_rfl).trans (Finset.union_subset boundZ Finset.subset_union_right)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.HashRoundCountBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open SoundProof ResidualProof

theorem row_count_condition {σ m g i : ℕ} (arity : g ≤ m+1) :
    g*levelBits σ m i + hashB σ m + 4 ≤ blockLen σ m := by
  let H := Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2
  have width : levelBits σ m i ≤ H := by unfold levelBits; dsimp [H]; split <;> omega
  have inside : g*levelBits σ m i ≤ (m+1)*H := Nat.mul_le_mul arity width
  have spare : hashB σ m+4 ≤ 2*H := by dsimp [H]; omega
  change _ ≤ (m+3)*H
  rw [show m+3=(m+1)+2 by omega,Nat.add_mul]
  omega

theorem promoted_count_room {σ k n w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ n) (hn : 3 ≤ n) (hs : 1 ≤ σ) (bound : σ ≤ n^k)
    (wide : (8*(64*(k+2)+2))*ell n ≤ w) {i : ℕ} (hi : i < topIndex (seededBuild P T s)) :
    let B := seededBuild P T s
    2*(hashInputWidth σ P.length B i+hashB σ P.length+4) < 2^w := by
  let L := lvl (seededBuild P T s) i
  have dim := dimensions (seededF s) (rawStr P) (rawStr T) i hi.le
  have hg := (adjacent (seededF s) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have groupSize : L.g ≤ P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have cap := (width_from_headers hm hmn hn hs bound).1
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  exact (Nat.mul_le_mul_left 2 (row_count_condition (σ:=σ) (i:=i) groupSize)).trans_lt (cap.trans_le pow)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.OutputClock -/
section
namespace ExactPatternStream.OutputClock
open DynBrooks MachineProof

theorem width_cap (n : ℕ) : 4*n < 2^(4*ell n) := by
  have h := MainProof.lt_pow_ell n
  have hp := MainProof.ell_pos n
  have e : 4 ≤ 2^(3*ell n) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ 3*ell n)
  calc
    _ < 4*2^(ell n) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 2^(3*ell n)*2^(ell n) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [←pow_add]; congr 1; omega

end ExactPatternStream.OutputClock
end

/- Stage.UniformPhysicalWidths -/
section
namespace ExactPatternStream.ImplementationProof
open MachineProof

theorem uniform_physical_widths (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let n := T.length
      let w := cw*ell n
      let p : ℕ := residualPrime n P.length σ
      p*p ≤ 2^w ∧ 4*P.length < 2^w ∧
      ∀ j ≤ topIndex (seededBuild P T seed),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T seed) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T seed) i).c)) < 2^w := by
  obtain ⟨offsetWidth,offsets⟩ := count_records_offsets_fit k
  let arithmetic := 2*(64*(k+1)+33)
  let cw := max (max 4 arithmetic) offsetWidth
  refine ⟨cw,?_⟩
  intro σ P T seed hm lengths hn alpha
  let n := T.length
  have more (a : ℕ) (bound : a ≤ cw) : 2^(a*ell n) ≤ 2^(cw*ell n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ bound)
  have arithBound : arithmetic ≤ cw := le_trans (le_max_right 4 arithmetic) (le_max_left ..)
  have clockBound : 4 ≤ cw := le_trans (le_max_left 4 arithmetic) (le_max_left ..)
  have offsetBound : offsetWidth ≤ cw := le_max_right ..
  refine ⟨(residual_square_fits k n P.length σ lengths hn alpha).trans (more _ arithBound),
    ((Nat.mul_le_mul_left 4 lengths).trans_lt (OutputClock.width_cap n)).trans_le (more _ clockBound),?_⟩
  intro j hj
  exact (offsets P T seed hn hm lengths alpha j hj).trans_le (more _ offsetBound)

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

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPromotionFit -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks SoundProof

theorem promotion_word_fit {σ w : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length ≤ T.length) (word : 4 * ell T.length ≤ w)
    (i : ℕ) (hi : i < topIndex (seededBuild P T ω)) :
    let L := lvl (seededBuild P T ω) i
    L.c + 2 < 2^w ∧ L.w * (L.c + 2) < 2^w ∧
      (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl (seededBuild P T ω) (i+1)).w := by
  let B := seededBuild P T ω
  let L := lvl B i
  have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i hi
  have next : (lvl B (i+1)).w = L.w * (L.c+2) := (parent_facts _ _ _ adj).width
  have small := (trained_width_fits P T ω hmn (i+1) hi).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by decide) word)
  change (lvl B (i+1)).w < 2^w at small
  rw [next] at small
  have pos : 0 < L.w := by
    change 0 < (lvl B i).w
    rw [trained_width_product P T ω i hi.le]
    exact Finset.prod_pos fun j _ => by simp [Level.g]
  refine ⟨(Nat.le_mul_of_pos_left _ pos).trans_lt small, small, ?_⟩
  change (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl B (i+1)).w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact next.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.RecordArenaArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem arena_address_margin (old registerWidth L registers reserve bits : ℕ)
    (lpos : 1≤ L) (regs : registers<2^registerWidth)
    (seed : reserve<17*(old*L)) (data : bits<2^(old*L)) :
    let w := arenaWordFactor old registerWidth*L
    4*L≤ w ∧ 0< w ∧ 2<2^w ∧ 2^(old*L)≤2^w ∧
      registers+reserve+1+(bits+w-1)/w+1<2^w := by
  let D := max (old+5) (max registerWidth 4)
  let w := (D+3)*L
  let cap := 2^(D*L)
  have reserved : old+5≤ D := le_max_left _ _
  have fourth : 4≤ D := (le_max_right registerWidth 4).trans (le_max_right (old+5) _)
  have minReg : registerWidth≤ D := (le_max_left registerWidth 4).trans (le_max_right (old+5) _)
  have four : 4*L≤ w := Nat.mul_le_mul_right _ (fourth.trans (Nat.le_add_right D 3))
  have positive : 0< w := Nat.mul_pos (by omega) lpos
  have capPos : 0< cap := Nat.pow_pos (by decide)
  have grow : old*L+5≤ D*L := by
    have hw := Nat.mul_le_mul_right L reserved
    rw [Nat.add_mul] at hw
    omega
  have capLarge : 8*cap≤2^w := by
    have exponents : D*L+3≤ w := by
      dsimp [w]
      rw [Nat.add_mul]
      omega
    calc
      8*cap = 2^(D*L+3) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) exponents
  have oldCap : 2^(old*L)≤ cap := Nat.pow_le_pow_right (by decide) (by omega)
  have capFit : cap≤2^w := (Nat.le_mul_of_pos_left cap (by decide)).trans capLarge
  have big : 2<2^w := by
    have lower : 4≤ w := (Nat.le_mul_of_pos_right 4 lpos).trans four
    exact (show 2<2^4 by decide).trans_le (Nat.pow_le_pow_right (by decide) lower)
  have room : reserve< cap := calc
    reserve < 17*(old*L) := seed
    _ ≤ 17*2^(old*L) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 32*2^(old*L) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(old*L+5) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
    _ ≤ cap := Nat.pow_le_pow_right (by decide) grow
  have regsFit : registers< cap := regs.trans_le (Nat.pow_le_pow_right (by decide)
    (minReg.trans (Nat.le_mul_of_pos_right _ lpos)))
  have bitsFit : bits< cap := data.trans_le oldCap
  have round : (bits+w-1)/w≤ bits := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [Nat.succ_mul]
    have help := Nat.le_mul_of_pos_right bits positive
    omega
  refine ⟨four,positive,big,oldCap.trans capFit,?_⟩
  change registers+reserve+1+(bits+w-1)/w+1<2^w
  omega

end ExactPatternStream.PackedRAM
end

/- Stage.RecordArenaWidth -/
section
namespace ExactPatternStream.PackedRAM
open ImplementationProof

theorem uniform_record_arena_width (k registers : ℕ) :
    ∃ cw : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let m := P.length
      let n := T.length
      let w := cw*ell n
      let p : ℕ := residualPrime n m σ
      let B := seededBuild P T seed
      let bits := fun j => ∑ i ∈ Finset.range j,
        ((countHeader (lvl B i).c).length+countPayloadBits σ m n i (lvl B i).c)
      p*p ≤ 2^w ∧ 4*m<2^w ∧ 0< w ∧ 2<2^w ∧
      (∀ j ≤ topIndex B, bits j<2^w ∧ ∀ group : ℕ,
        let base := recordsBaseAfterSeeds registers (68*bigL σ m) group
        base+(bits j+w-1)/w+1<2^w) ∧
      ∀ i< topIndex B,
        2*i<2^w ∧ (lvl B i).c<2^w ∧ (countHeader (lvl B i).c).length ≤ w := by
  obtain ⟨C,old⟩ := uniform_physical_widths k
  let cw := arenaWordFactor C (ell registers)
  refine ⟨cw,?_⟩
  intro σ P T seed hm hmn hn hσ
  let m := P.length
  let n := T.length
  let L := ell n
  let w := cw*L
  let p : ℕ := residualPrime n m σ
  let B := seededBuild P T seed
  let bits := fun j => ∑ i ∈ Finset.range j,
    ((countHeader (lvl B i).c).length+countPayloadBits σ m n i (lvl B i).c)
  change m ≤ n at hmn
  change 3 ≤ n at hn
  have lpos : 1 ≤ L := MainProof.ell_pos n
  obtain ⟨prime,clock,offset⟩ := old P T seed hm hmn hn hσ
  change p*p ≤ 2^(C*L) at prime
  have ppos : 0< p := (residualPrime n m σ).property.pos
  have logCap : 4*bigL σ m< C*L := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (residualPrime_bounds k n m σ hmn hn hσ).1.trans_le
      ((Nat.le_mul_of_pos_left p ppos).trans prime)
  have seedCap : 68*bigL σ m<17*(C*L) := by omega
  have regs := MainProof.lt_pow_ell registers
  have widths (j : ℕ) (hj : j ≤ topIndex B) :=
    arena_address_margin C (ell registers) L registers (68*bigL σ m) (bits j)
      lpos regs seedCap (offset j hj)
  obtain ⟨four,pos,big,extend,_⟩ := widths 0 (Nat.zero_le _)
  change 4*L ≤ w at four
  refine ⟨prime.trans extend,clock.trans_le extend,pos,big,?_,?_⟩
  · intro j hj
    refine ⟨(offset j hj).trans_le extend,?_⟩
    intro group
    have cap := (widths j hj).2.2.2.2
    change registers+68*bigL σ m+1+(bits j+w-1)/w+1 < 2^w at cap
    have frac : (68*bigL σ m)/group ≤ 68*bigL σ m := Nat.div_le_self (68*bigL σ m) group
    change registers+(68*bigL σ m)/group+1+(bits j+w-1)/w+1<2^w
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left frac registers) 1) _) 1).trans_lt cap
  · intro i hi
    change i < topIndex B at hi
    have dimensions := SoundProof.dimensions (seededF seed) (rawStr P) (rawStr T) i hi.le
    have depth : topIndex B ≤ m+2 := by simpa [B,m,seededBuild,rawStr] using dimensions.2.1
    have loop_bound (j h m₀ n₀ : ℕ) (h₁ : j < h) (h₂ : h ≤ m₀+2)
        (h₃ : m₀ ≤ n₀) (h₄ : 3 ≤ n₀) : 2*j ≤ 4*n₀ := by omega
    have loops := loop_bound i (topIndex B) m n hi depth hmn hn
    have count := (promotion_word_fit P T seed hmn four i hi).1
    change (lvl B i).c+2 < 2^w at count
    refine ⟨(loops.trans_lt (OutputClock.width_cap n)).trans_le
      (Nat.pow_le_pow_right (by decide) four),(Nat.le_add_right _ 2).trans_lt count,?_⟩
    have span := (SoundProof.adjacent (seededF seed) (rawStr P) (rawStr T) i hi).span
    have limit : (lvl B i).c+2 ≤ n+1 := by
      have level : (lvl B i).P.length ≤ m+1 := by
        simpa [B,m,seededBuild,rawStr] using dimensions.2.2
      exact span.trans (level.trans (Nat.succ_le_succ hmn))
    have field : Nat.clog 2 ((lvl B i).c+2) ≤ L :=
      (Nat.clog_mono_right 2 limit).trans (le_max_right _ _)
    change (countHeader (lvl B i).c).length ≤ w
    rw [countHeader_len]
    have header_fits (a l u : ℕ) (h₁ : a ≤ l) (h₂ : 4*l ≤ u) (h₃ : 1 ≤ l) : 2*a+1 ≤ u := by omega
    exact header_fits _ _ _ field four lpos

end ExactPatternStream.PackedRAM
end

/- Stage.SeedSamplerWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_sampler_width (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      ∀ w, C*ell T.length ≤ w →
      let q := hashQ (hashB σ P.length)
      let p := hashPrime (hashB σ P.length)
      let group := w/(2*q)
      0 < w ∧ 2*blockLen σ P.length < 2^w ∧ p ≤ 2^w ∧ p*p < 2^w ∧
      0 < group ∧ 2*group < 2^w ∧ (p*p)^group ≤ 2^w ∧
      recordsBaseAfterSeeds registers (68*bigL σ P.length) group < 2^w := by
  obtain ⟨D,arena⟩ := uniform_record_arena_width k registers
  let A := 8*(64*(k+2)+2)
  refine ⟨max D A,?_⟩
  intro σ P T seed hm lengths hn alpha w wide q p group
  let n := T.length
  have fromA : A*ell n ≤ w := (Nat.mul_le_mul_right _ (le_max_right D A)).trans wide
  have fromD : D*ell n ≤ w := (Nat.mul_le_mul_right _ (le_max_left D A)).trans wide
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) fromA
  have sym : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  obtain ⟨count,pos,bits,prime,square⟩ := width_from_headers hm lengths hn sym alpha
  change 2*q < A*ell n at bits
  have field := bits.trans_le fromA
  obtain ⟨gp,signed,digits,_⟩ := word_groups p q w 0 pos field.le prime
  have address := ((arena P T seed hm lengths hn alpha).2.2.2.2.1 0 (Nat.zero_le _)).2 group
  let base := recordsBaseAfterSeeds registers (68*bigL σ P.length) group
  have baseFits : base < 2^(D*ell n) := ((Nat.le_add_right base _).trans (Nat.le_succ _)).trans_lt address
  exact ⟨(Nat.zero_le _).trans_lt field,count.trans_le grow,
    prime.trans (Nat.pow_le_pow_right (by decide) (by omega : q ≤ w)),by
      simpa only [pow_two] using square.trans_le grow,gp,signed,digits,
    baseFits.trans_le (Nat.pow_le_pow_right (by decide) fromD)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.RealizedSeedCall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem realized_seed_call (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
    ∀ w, C*ell T.length ≤ w →
    let B := seededBuild P T seed
    let p := hashPrime (hashB σ P.length)
    let total := blockLen σ P.length
    let g := w/(2*hashQ (hashB σ P.length))
    let D := fun j => hashRounds (hashInputWidth σ P.length B j) (hashB σ P.length)
    let pairs := 68*bigL σ P.length
    let bits := (pairs/g+1)*w
    let base := recordsBaseAfterSeeds registers pairs g
    ∀ i < topIndex B, ∀ s : Packed, registers ≤ s.addr →
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i,D j →
      D i ≤ total ∧ 2*total < 2^w ∧ 0 < g ∧ 2*g < 2^w ∧ (p*p)^g ≤ 2^w ∧
      (∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+D i →
        a ∈ packedArea registers bits w ∧ a+1 < 2^w ∧
        ∀ recordBits, a ∉ guardedRecordArea base recordBits w) ∧
      ∀ xs : List (ZMod p×ZMod p), xs.length=D i → s.used < g → s.value < (p*p)^s.used →
        let t := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) s
        registers ≤ t.addr ∧ t.used < g ∧ t.value < (p*p)^t.used ∧
          g*t.addr+t.used=g*registers+∑ j ∈ Finset.range (i+1),D j := by
  obtain ⟨C,limits⟩ := seed_sampler_width k registers
  refine ⟨C,?_⟩
  intro σ P T seed hm lengths hn alphabet w wide B p total g D pairs bits base i live s low pos
  obtain ⟨hw,ct,_,_,gp,sg,digits,endFit⟩ := limits P T seed hm lengths hn alphabet w wide
  have index : (lvl B i).i=i := (SoundProof.dimensions (seededF seed) (rawStr P) (rawStr T) i live.le).1
  have keep := (SoundProof.seed_fits P T seed live).2
  change hashRounds ((lvl B i).g*levelBits σ P.length (lvl B i).i) (hashB σ P.length) ≤ total at keep
  rw [index] at keep
  refine ⟨keep,ct,gp,sg,digits,seed_sampler_room P T seed hm i live s hw gp low pos endFit,?_⟩
  intro xs count used value t
  obtain ⟨offset,mono,u,v⟩ := s.fold_position g (p*p) (xs.map digit) used value (by
    intro z hz
    obtain ⟨xy,_,rfl⟩ := List.mem_map.mp hz
    exact digit_lt xy)
  simp only [List.foldl_map,List.length_map] at offset mono u v
  refine ⟨low.trans mono,u,v,?_⟩
  rw [Finset.sum_range_succ,←Nat.add_assoc,←pos,←count]
  exact offset

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedLevelInvocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem run_realized_row (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ w pR entry bank paused : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k) (wide : C*ell T.length ≤ w)
    (hf : hashPrime (hashB σ P.length) ≤ 2^w) (rf : pR ≤ 2^w)
    (Q : Program) (contains : AtBoundary Q code entry 31)
    (save : ∀ j < 18, Q[entry+31+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr)
    (restore : ∀ j < 18, Q[entry+31+18+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr),
    let p := hashPrime (hashB σ P.length)
    let n := blockLen σ P.length
    let g := w/(2*hashQ (hashB σ P.length))
    let pairs := 68*bigL σ P.length
    let arena := packedArea registers ((pairs/g+1)*w) w
    let record := recordsBaseAfterSeeds registers pairs g
    let one := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let residual := FilledDraw.fill (TapeDraw.word (fieldWord pR w rf))
    let pair := one.prod one
    let row := pair.vector n
    let full := filledSeedDraw σ P.length pR w hf rf
    ∀ (ω : Tape w), ω ∈ pair.base.ready →
    let seed := (full.run ω).1.1
    let B := seededBuild P T seed
    let L := hashInputWidth σ P.length B
    let D := fun j => hashRounds (L j) (hashB σ P.length)
    ∀ (caller c : Config w) (s : Packed) (i : Fin (P.length+2)) (x : ZMod pR)
      (kR : ℕ) (v : Fin i.val → _) (kRows : ℕ),
    let R := c.written ∪ Finset.range 18 ∪ Finset.Ico paused (paused+18) ∪ arena
    let xs := List.ofFn (levelSeed seed i.val (L i.val))
    let next := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) s
    i.val < topIndex B → c.pc=entry → View c p g n (D i.val) s →
    (∀ j < 18, c.mem (bank+j)=caller.mem j) →
    18 ≤ bank → bank+18 ≤ paused → paused+18 ≤ registers →
    registers ≤ s.addr → s.used < g → s.value < (p*p)^s.used →
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i.val,D j →
    c.coinPos=kR+kRows → residual.base.read ω=some (x,kR) →
    (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
    ∃ t kNew vNew, let d := run Q ω c t
      d.pc=entry+67 ∧ (full.run ω).1.2=x ∧
      (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧ d.coinPos=kR+kNew ∧
      (∀ j < 18, d.mem j=caller.mem j) ∧ (d.mem (paused+7)).toNat=next.addr ∧
      (d.mem (paused+8)).toNat=g-next.used ∧ (d.mem (paused+10)).toNat=next.value ∧
      (∀ a, paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
      registers ≤ next.addr ∧ next.used < g ∧ next.value < (p*p)^next.used ∧
      g*next.addr+next.used=g*registers+∑ j ∈ Finset.range (i.val+1),D j ∧
      (∀ bits a, a ∈ guardedRecordArea record bits w → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ ∀ j ≤ t, (run Q ω c j).written ⊆ R := by
  obtain ⟨C,limits⟩ := realized_seed_call k registers
  refine ⟨C,?_⟩
  intro σ w pR entry bank paused inst P T hm lengths hn alphabet wide hf rf Q contains save restore
    p n g pairs arena record one residual pair row full ω ready seed B L D caller c s i x
    kR v kRows R xs next live pc image regs low split bankEnd start used value offset cursor drawn prev
  obtain ⟨keep,count,_,group,cap,room,advance⟩ :=
    limits P T seed hm lengths hn alphabet w wide i.val live s start offset
  have num : xs.length=D i.val := List.length_ofFn
  obtain ⟨lo,us,val,pos⟩ := advance xs num used value
  have fixed (a : ℕ) (ha : a < 18) : a ∈ R := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr ha)))
  have localBank (a : ℕ) (ha : a < 18) : paused+a ∈ R := by
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  have scan (a : ℕ) (ha : s.addr ≤ a) (hb : g*a ≤ g*s.addr+s.used+D i.val) :
      a ∈ R ∧ a+1 < 2^w := by
    obtain ⟨mem,fit,_⟩ := room a ha hb
    exact ⟨Finset.mem_union_right _ mem,fit⟩
  obtain ⟨t,kNew,vNew,exit,rx,progress,newCursor,back,addr,left,active,heap,inp,out,foot⟩ :=
    pause_canonical_level contains save restore hf rf ω ready caller c s i (L i.val) x kR v kRows R
      pc image regs low split (bankEnd.trans start) keep count group cap used value fixed localBank scan
      (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) Finset.subset_union_left)
      cursor drawn prev
  refine ⟨t,kNew,vNew,exit,rx,progress,newCursor,back,addr,left,active,heap,lo,us,val,pos,?_,inp,out,foot⟩
  intro bits a inside
  have ge : record ≤ a := (packed_area_interval.mp inside).1
  have ar : registers ≤ record := (Nat.le_add_right registers _).trans (Nat.le_succ _)
  have above := bankEnd.trans (ar.trans ge)
  have outside : a < s.addr ∨ g*s.addr+s.used+D i.val < g*a := by
    by_contra! h
    exact (room a h.1 h.2).2.2 bits inside
  have stable : next.mem a=s.mem a := by
    have unchanged := s.fold_frame g (p*p) a (xs.map digit) used
      (by simpa only [List.length_map,num] using outside)
    simpa only [List.foldl_map] using unchanged
  apply BitVec.eq_of_toNat_eq
  exact (heap a above).trans (stable.trans (image.heap a (by omega)).symm)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedPromotion -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem counted_realized_level_next (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ w pR bank cache paused : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k) (wide : C*ell T.length ≤ w)
    (hf : hashPrime (hashB σ P.length) ≤ 2^w) (rf : pR ≤ 2^w) (pre post : Program),
    let p := hashPrime (hashB σ P.length)
    let g := w/(2*hashQ (hashB σ P.length))
    let pairs := 68*bigL σ P.length
    let n := blockLen σ P.length
    let Q := pre++countedRowCode pre.length bank cache paused++post
    let one := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let residual := FilledDraw.fill (TapeDraw.word (fieldWord pR w rf))
    let pair := one.prod one
    let row := pair.vector n
    let full := filledSeedDraw σ P.length pR w hf rf
    ∀ (ω : Tape w), ω ∈ pair.base.ready →
    let seed := (full.run ω).1.1
    let B := seededBuild P T seed
    let L := hashInputWidth σ P.length B
    let D := fun j => hashRounds (L j) (hashB σ P.length)
    ∀ (c : Config w) (i : Fin (P.length+2)) (x : ZMod pR) (kR : ℕ)
      (v : Fin i.val → _) (kRows : ℕ),
    let free := (c.mem (paused+8)).toNat
    let s : Packed := ⟨(c.mem (paused+7)).toNat,g-free,(c.mem (paused+10)).toNat,
      fun u => ((run Q ω c 18).mem u).toNat⟩
    let xs := List.ofFn (levelSeed seed i.val (L i.val))
    let next := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) s
    let arena := packedArea registers ((pairs/g+1)*w) w
    let record := recordsBaseAfterSeeds registers pairs g
    let R := c.written∪Finset.Ico bank (bank+18)∪Finset.range 18∪Finset.Ico paused (paused+18)∪arena
    i.val < topIndex B → c.pc=pre.length → 46 < bank → bank+18 ≤ cache →
    bank+18 ≤ paused → paused+18 ≤ registers →
    (c.mem cache).toNat=p → (c.mem (cache+1)).toNat=n → (c.mem (cache+2)).toNat=g →
    (c.mem 2).toNat=(lvl B i.val).c → (c.mem 46).toNat=levelBits σ P.length i.val →
    (c.mem 45).toNat=hashB σ P.length → 0 < free → free ≤ g →
    registers ≤ s.addr → s.value < (p*p)^s.used →
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i.val,D j →
    c.coinPos=kR+kRows → residual.base.read ω=some (x,kR) →
    (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
    ∃ t kNew vNew, let d := run Q ω c t
      d.pc=pre.length+122 ∧ (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧
      d.coinPos=kR+kNew ∧ (∀ j < 18,d.mem j=c.mem j) ∧ (d.mem (paused+7)).toNat=next.addr ∧
      (d.mem (paused+8)).toNat=g-next.used ∧ (d.mem (paused+10)).toNat=next.value ∧
      (∀ a,paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
      registers ≤ next.addr ∧ next.used < g ∧ next.value < (p*p)^next.used ∧
      g*next.addr+next.used=g*registers+∑ j ∈ Finset.range (i.val+1),D j ∧
      (∀ bits a,a ∈ guardedRecordArea record bits w → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀ j ≤ t,(run Q ω c j).written ⊆ R) ∧
      ∀ j ≤ t, ∀ a ∉ Finset.Ico bank (bank+18)∪Finset.range 18∪Finset.Ico paused (paused+18)∪arena,
        (run Q ω c j).mem a=c.mem a := by
  obtain ⟨C,runRow⟩ := run_realized_row k registers
  obtain ⟨A,width⟩ := seed_sampler_width k registers
  let K := 8*(64*(k+2)+2)
  refine ⟨max (max C A) K,?_⟩
  intro σ w pR bank cache paused inst P T hm lengths hn alphabet wide hf rf pre post
    p g pairs n Q one residual pair row full ω ready seed B L D c i x kR v kRows free s xs next
    arena record R live pc low cacheHigh pausedHigh reserved prime count group arity child widthReg freePos freeMax
    start value offset cursor residualRead previousRows
  have both : (max C A)*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_left _ K)).trans wide
  have countWide : K*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_right (max C A) K)).trans wide
  have oldWide : C*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_left C A)).trans both
  have newWide : A*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_right C A)).trans both
  obtain ⟨_,_,_,square,_⟩ := width P T seed hm lengths hn alphabet w newWide
  have hs : 1 ≤ σ := by
    have h := (P[0]' (by omega)).isLt
    omega
  have room := promoted_count_room P T seed hm lengths hn hs alphabet countWide live
  have site := counted_row_append pre post bank cache paused
  have vacant : free=g-s.used := by change free=g-(g-free); omega
  let clean : Config w := {c with written:=∅}
  have restore : withPriorWrites c.written clean=c := by simp [clean,withPriorWrites]
  have replay (u : ℕ) : run Q ω c u=withPriorWrites c.written (run Q ω clean u) := by
    conv_lhs => rw [←restore]
    exact run_prior Q ω _ _ u
  have initialHeap : (run Q ω clean 18).mem=(run Q ω c 18).mem := by rw [replay 18]; rfl
  obtain ⟨setup,loc,image,saved,above,coins,ins,outs,early⟩ := enter_counted_row site ω clean pc s low cacheHigh pausedHigh
    prime count group arity child widthReg room square rfl vacant rfl
  rw [initialHeap] at image
  let entry := run Q ω clean setup
  have inv : View entry p g n (D i.val) s := image
  obtain ⟨t,kNew,vNew,exit,_,newRows,newCur,back,addr,left,active,heap,nextAddr,nextUsed,nextVal,pos,recordKeep,inD,outD,foot⟩ :=
    runRow P T hm lengths hn alphabet oldWide hf rf Q site.scan site.suspend site.returnLearner ω ready
      clean entry s i x kR v kRows live loc inv saved (by omega) pausedHigh reserved start
      (show g-free < g by omega) value offset (coins.trans cursor) residualRead previousRows
  let localR := entry.written ∪ Finset.range 18 ∪ Finset.Ico paused (paused+18) ∪ arena
  let region := Finset.Ico bank (bank+18)∪Finset.range 18∪Finset.Ico paused (paused+18)∪arena
  have savedArea : entry.written ⊆ Finset.Ico bank (bank+18)∪Finset.range 18 := by
    simpa only [clean,Finset.empty_union] using early setup le_rfl
  have mid : entry.written∪Finset.range 18 ⊆ Finset.Ico bank (bank+18)∪Finset.range 18 :=
    Finset.union_subset savedArea Finset.subset_union_right
  have area : localR ⊆ region := Finset.union_subset_union_left (Finset.union_subset_union_left mid)
  have own (j : ℕ) (hj : j ≤ setup+t) : (run Q ω clean j).written ⊆ region := by
    apply (PackedRAM.run_written_mono Q ω clean hj).trans
    rw [run_add]
    exact (foot t le_rfl).trans area
  have regionIn : region ⊆ R :=
    Finset.union_subset_union_left (Finset.union_subset_union_left
      (Finset.union_subset_union_left Finset.subset_union_right))
  have prevIn : c.written ⊆ R :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  refine ⟨setup+t,kNew,vNew,?_⟩
  dsimp only
  rw [replay (setup+t),run_add]
  refine ⟨exit.trans (by omega),newRows,newCur,back,addr,left,active,heap,nextAddr,nextUsed,nextVal,pos,?_,inD.trans ins,outD.trans outs,?_,?_⟩
  · intro bits a mem
    have ge : record ≤ a := (packed_area_interval.mp mem).1
    have startRec : registers ≤ record := (Nat.le_add_right registers _).trans (Nat.le_succ _)
    exact (recordKeep bits a mem).trans (above a (by omega))
  · intro j hj
    rw [replay]
    exact Finset.union_subset ((own j hj).trans regionIn) prevIn
  · intro j hj a away
    rw [replay]
    exact run_mem_of_unwritten Q ω clean j a (fun h => away (own j hj h))

end ExactPatternStream.ImplementationProof.SeedRow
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

attribute [local irreducible] DynBrooks.run

private theorem lemma92FirstAdaptivePromotion_first_adaptive_promotion_fields (k : ℕ) (fields : {w : ℕ} → Config w → ℕ → ℕ → Prop)
    (select : ∀ {w : ℕ} (d : Config w) (m pr : ℕ), FirstPromotionHeader d m pr → fields d m pr) :
    FirstAdaptivePromotionLaw k fields := by
  obtain ⟨A,sample⟩ := counted_realized_level_next k 512
  let K := 8*(64*(k+2)+2)
  refine ⟨max A K,?_⟩
  intro σ w P T finish post hm lengths small hn alphabet wide pr p g Q head
  letI : NeZero pr := ⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  letI : IsProbabilityMeasure (coinMeasure w) := by unfold coinMeasure; infer_instance
  have wA := (Nat.mul_le_mul_right (ell T.length) (le_max_left A K)).trans wide
  have wK := (Nat.mul_le_mul_right (ell T.length) (le_max_right A K)).trans wide
  have hσ : 1 ≤ σ := (Nat.zero_le _).trans_lt head.isLt
  obtain ⟨nfit,prfit,pfit,sumfit,lenfit,rawfit,hw,_,_,_,gp,_⟩ := parameter_bounds hm lengths hn hσ alphabet wK
  have hf : p ≤ 2^w := by change 2*p < 2^w at pfit; omega
  have rf : pr ≤ 2^w := by change 2*pr < 2^w at prfit; omega
  refine ⟨hf,rf,filled_seed_law _ _ _ _ hf rf,?_⟩
  let residual := TapeDraw.word (fieldWord pr w rf)
  let Φ := fun ω => ((filledSeedDraw σ P.length pr w hf rf).run ω).1
  let pair := fieldPair p w hf
  have ready : ∀ᵐ ω ∂coinMeasure w,ω ∈ pair.ready :=
    (mem_ae_iff_prob_eq_one pair.ready_law.1).mpr pair.ready_law.2
  filter_upwards [ready,residual.ae_success] with ω allRows success
  obtain ⟨x,_,kR,rx⟩ := (residual.mem_successes _ _).mp success
  have sameX : (Φ ω).2=x := congrArg Prod.fst ((FilledDraw.fill residual).agrees ω _ rx)
  refine ⟨kR,by change residual.read ω=some ((Φ ω).2,kR); rw [sameX]; exact rx,?_⟩
  intro j pos live same different seed B L xs
  let pre := firstAdaptiveLockPrefix finish
  let preRow := firstAdaptiveRowPrefix finish
  let sampler := countedRowCode preRow.length 174 192 195
  have lp : pre.length=288 := lemma92FirstAdaptivePromotion_first_adaptive_lock_length finish
  have lr : preRow.length=389 := lemma92FirstAdaptivePromotion_first_adaptive_row_length finish
  have asBoot : seededCountingProgram 174 192 195 288 finish (rootWidthCode 288 174++sampler++post)=Q := by
    simp only [Q,firstAdaptiveProgram,firstAdaptiveRowPrefix,firstAdaptiveLockPrefix,seededCountingProgram,
      sampler,preRow,List.append_assoc]
  obtain ⟨c,t0,boundary,pc0,in0,out0,coin0,probe,zero4,zero5,x0,pr0,remain,unit,root,fuel,clock,hp,hnRow,hg,addr,free,value,
      alpha,textLen,foot0⟩ := seeded_pattern_promotion_header k P T (rootWidthCode 288 174++sampler++post) 174 192 195 288 finish
        (by decide) (by decide) (by decide) (by decide) hm lengths small hn alphabet wK ω x kR rf rx
        j pos live same different
  rw [asBoot] at boundary pc0 in0 out0 coin0 probe zero4 zero5 x0 pr0 remain unit root fuel clock hp hnRow hg addr free value alpha textLen foot0
  let f := feed c [(streamWords P T).getD j 0]
  let lock := run Q ω f t0
  have site : RootWidthAt Q pre.length 174 := by
    have s := root_width_append pre (sampler++post) 174
    rw [lp] at s ⊢
    simpa only [Q,firstAdaptiveProgram,firstAdaptiveRowPrefix,pre,sampler,preRow,List.append_assoc] using s
  have arity : (lock.mem 2).toNat=j := by
    have h : lock.mem 2=BitVec.ofNat w j := probe.2.2.2.1
    rw [h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨nonterminal,_,cj,_,_⟩ := canonical_first_trigger P T seed j pos live head same different
  have rootRoom := promoted_count_room P T seed hm lengths hn hσ alphabet wK nonterminal
  have ufit : levelBits σ P.length 0 < 2^w := by
    have : Nat.clog 2 (σ+2) ≤ σ+2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    change Nat.clog 2 (σ+2) < 2^w
    omega
  obtain ⟨t1,pc1,bwidth,uwidth,saved,in1,out1,coin1,foot1⟩ := install_root_widths site ω lock
    (pc0.trans lp.symm) (by decide) arity (by change (lock.mem 172).toNat=P.length-j at remain; omega)
    alpha (by omega) sumfit lenfit rawfit hw (by dsimp only at rootRoom; omega) ufit
  let start := run Q ω lock t1
  have startPc : start.pc=389 := pc1.trans (by rw [lp])
  have keep (i : ℕ) (outside : i < 45 ∨ (46 < i ∧ i < 174) ∨ 192 ≤ i) : start.mem i=lock.mem i := by
    apply saved i <;> omega
  have keepNat (i : ℕ) (outside : i < 45 ∨ (46 < i ∧ i < 174) ∨ 192 ≤ i) : (start.mem i).toNat=(lock.mem i).toNat :=
    congrArg BitVec.toNat (keep i outside)
  have hFree : (start.mem 203).toNat=g := (keepNat 203 (by decide)).trans free
  have hAddr : (start.mem 202).toNat=512 := (keepNat 202 (by decide)).trans addr
  have hValue : (start.mem 205).toNat=0 := (keepNat 205 (by decide)).trans value
  have emptyUsed : w/(2*hashQ (hashB σ P.length))-g=0 := Nat.sub_self g
  let idx : Fin (P.length+2) := ⟨0,by omega⟩
  have atRow := sample (bank:=174) (cache:=192) (paused:=195) P T hm lengths hn alphabet wA hf rf
    preRow post ω allRows start idx x kR default 0 nonterminal (startPc.trans lr.symm)
    (by decide) (by decide) (by decide) (by decide)
    ((keepNat 192 (by decide)).trans hp) ((keepNat 193 (by decide)).trans hnRow) ((keepNat 194 (by decide)).trans hg)
    (((keepNat 2 (by decide)).trans arity).trans cj.symm) uwidth bwidth
    (hFree.symm ▸ gp) hFree.le hAddr.ge
    (by change (start.mem 205).toNat < (p*p)^(g-(start.mem 203).toNat); rw [hFree,hValue]; simp)
    (by change g*(start.mem 202).toNat+(g-(start.mem 203).toNat)=g*512+∑ _j ∈ Finset.range 0,_
        rw [hAddr,hFree]; simp)
    (by simpa only [Nat.add_zero] using coin1.trans coin0) rx (by
      change some (_,0)=some (_,0)
      exact congrArg (fun v => some (v,0)) (Subsingleton.elim _ _))
  obtain ⟨ticks,kRow,v,exit,rowRead,cur,back,ptr,left,active,heap,nextAddr,nextUsed,nextValue,position,_,ins,outs,charged,frame⟩ := atRow
  let d := run Q ω start ticks
  have lowKeep (i : ℕ) (hi : i<18) : d.mem i=lock.mem i := (back i hi).trans (keep i (Or.inl (by omega)))
  have rowKeep (i : ℕ) (lo : 18 ≤ i) (hi : i < 174 ∨ 192 ≤ i ∧ i < 195) : (d.mem i).toNat=(start.mem i).toNat := by
    apply congrArg BitVec.toNat
    apply frame ticks le_rfl i
    simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_range]
    rintro (((h|h)|h)|h)
    all_goals first | omega | have below := (packed_area_interval.mp h).1; omega
  have clockD : d.mem 32=BitVec.ofNat w (P.length-1) := by
    apply BitVec.eq_of_toNat_eq
    exact ((rowKeep 32 (by decide) (by decide)).trans (keepNat 32 (by decide))).trans (congrArg BitVec.toNat clock)
  have carry : FirstPromotionHeader d P.length pr :=
    ⟨(congrArg BitVec.toNat (lowKeep 17 (by decide))).trans pr0,
      (lowKeep 4 (by decide)).trans zero4,(lowKeep 5 (by decide)).trans zero5,
      (lowKeep 8 (by decide)).trans unit,(lowKeep 14 (by decide)).trans root,
      (lowKeep 15 (by decide)).trans fuel,clockD⟩
  have header (i : ℕ) (lo : 46 < i) (hi : i < 174 ∨ 192 ≤ i ∧ i < 195) : (d.mem i).toNat=(lock.mem i).toNat :=
    (rowKeep i (by omega) hi).trans (keepNat i (by omega))
  have probeD := training_probe_frame _ _ (fun i hi => lowKeep i (by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi; omega)) probe
  have startEq : run Q ω f (t0+t1)=start := run_add Q ω f t0 t1
  refine ⟨c,t0+t1,ticks,kRow,v,boundary,?_⟩
  dsimp only
  rw [startEq]
  simp only [Nat.reduceAdd,hAddr,hFree,hValue,emptyUsed,idx,Finset.sum_range_one]
    at ptr left active heap nextAddr nextUsed nextValue position
  refine ⟨startPc,exit.trans (by rw [lr]),ins.trans (in1.trans in0),outs.trans (out1.trans out0),
    rowRead,cur,probeD,((congrArg BitVec.toNat (lowKeep 16 (by decide))).trans x0).trans (congrArg ZMod.val sameX.symm),
    select d P.length pr carry,
    (header 172 (by decide) (by decide)).trans remain,(header 171 (by decide) (by decide)).trans alpha,(header 170 (by decide) (by decide)).trans textLen,
    (rowKeep 45 (by decide) (by decide)).trans bwidth,(rowKeep 46 (by decide) (by decide)).trans uwidth,
    (header 192 (by decide) (by decide)).trans hp,(header 193 (by decide) (by decide)).trans hnRow,
    (header 194 (by decide) (by decide)).trans hg,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ptr
  · exact left
  · exact active
  · exact heap
  · exact nextAddr
  · exact nextUsed
  · exact nextValue
  · exact position
  intro t ht
  apply (run_written_mono Q ω f ht).trans
  rw [run_add,startEq]
  apply (charged ticks le_rfl).trans
  apply Finset.union_subset_union_left
  have startBound : start.written ⊆ Finset.range 512 := by
    apply (foot1 t1 le_rfl).trans
    apply Finset.union_subset (Finset.union_subset (foot0 t0 le_rfl) (Finset.range_mono (by decide)))
    intro i hi
    exact Finset.mem_range.mpr (by have h := (Finset.mem_Ico.mp hi).2; omega)
  apply Finset.union_subset (Finset.union_subset (Finset.union_subset startBound ?_) (Finset.range_mono (by decide)))
  all_goals intro i hi; exact Finset.mem_range.mpr (by have h := (Finset.mem_Ico.mp hi).2; omega)

theorem first_adaptive_promotion_header (k : ℕ) : FirstAdaptivePromotionLaw k FirstPromotionHeader :=
  lemma92FirstAdaptivePromotion_first_adaptive_promotion_fields k _ (fun _ _ _ h => h)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow PackedRAM MeasureTheory

theorem solution (k : ℕ) : FirstAdaptivePromotionLaw k FirstPromotionHeader :=
  @ExactPatternStream.ImplementationProof.first_adaptive_promotion_header k
