-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_public_digest_at_least
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:37:55.430021+00:00
-- url     : https://prove2.me/submissions/a6ea3409-a762-4232-b547-6226b22872ac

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
import Theorems.hex_b5.hex_00.Thm_ExactPatternStream_ImplementationProof_first_digest_run
import Theorems.hex_62.hex_0c.Thm_ExactPatternStream_ImplementationProof_first_public_record_at_least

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

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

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

/- Stage.HashReaderWords -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream DynBrooks MachineProof ImplementationProof

theorem hash_prime_square_fits (b w : ℕ) (hb : 4≤ b) (hw : b≤ w) : hashPrime b*hashPrime b≤2^w := by
  have cap := (prime_interval b hb).2
  calc
    _ ≤ 2^(hashQ b)*2^(hashQ b) := Nat.mul_le_mul cap cap
    _ = 2^(hashQ b+hashQ b) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [hashQ]; omega)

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

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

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

attribute [local irreducible] DynBrooks.run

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

/- Stage.FirstRecordReadback -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem first_readback_append (pre post : Program) :
    FirstReadbackAt (pre++firstReadbackCode pre.length++post) pre.length := by
  let one : Program := [.bor 2 258 258]
  let addr := firstAddressCode (pre.length+1)
  let args := firstScanArgs.map Assignment.instr
  let scan := (scanCountCode.take 29).map (offsetInstr (pre.length+67))
  have a : (pre++one).length=pre.length+1 := by simp [one]
  have b : (pre++one++addr).length=pre.length+59 := by rw [List.length_append,a];rfl
  have e : (pre++one++addr++args).length=pre.length+67 := by rw [List.length_append,b];rfl
  have ad := first_address_append (pre++one) (args++scan++post)
  have sc := atBoundary_append (pre++one++addr++args) scanCountCode post 29 (by decide)
  rw [a] at ad
  rw [e] at sc
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [firstReadbackCode,one,addr,args,scan,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using
      inline_append pre one (addr++args++scan++post) 0 (by decide)
  · simpa only [firstReadbackCode,one,addr,args,scan,List.append_assoc] using ad
  · intro j hj
    have z := inline_append (pre++one++addr) args (scan++post) j (by exact hj)
    rw [b] at z
    simpa only [firstReadbackCode,one,addr,args,scan,List.append_assoc,List.getElem?_map] using z
  · simpa only [firstReadbackCode,one,addr,args,scan,List.append_assoc] using sc

attribute [local irreducible] DynBrooks.run

theorem first_readback {Q : Program} {w entry σ m j g : ℕ} (site : FirstReadbackAt Q entry)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (arity : (c.mem 258).toNat=j) (remaining : (c.mem 172).toNat+j=m)
    (alpha : (c.mem 171).toNat=σ) (group : (c.mem 194).toNat=g)
    (nonempty : 0< m+σ) (sizeFit : 4*(m+σ)<2^w) (countFit : 4*(j+2)<2^w)
    (constantFit : 544<2^w) (arenaFit : 512+68*(8*Nat.clog 2 (m+σ))+1<2^w)
    (headerFit : 2*Nat.clog 2 (j+2)+1<2^w) :
    let base := 512+68*(8*Nat.clog 2 (m+σ))/g+1
    HeaderImage c base 0 (countHeader j) → base+(countHeader j).length/w<2^w →
    ∃ t, let z:=run Q ω c t
      z.pc=entry+96 ∧ ReadbackResult c z j base (Nat.clog 2 (m+σ)) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪Finset.range 85 := by
  intro base im heapFit
  let a := c.assign 2 (c.mem 258)
  have stepA : step Q ω c=a := by rw [step,pc,site.load];simp [a]
  have runA : run Q ω c 1=a := by simpa only [run,stepA]
  have pcA : a.pc=entry+1 := congrArg (·+1) pc
  have keepA (r : ℕ) (hr : r≠2) : a.mem r=c.mem r := Function.update_of_ne hr _ _
  have at2 : (a.mem 2).toNat=j := by simpa only [a,Config.assign,Function.update_self] using arity
  obtain ⟨t,pos,_,width,heap,_,logSize,_,keepB,inB,outB,coinB,footB⟩ :=
    first_record_address_from_lock (g:=g) site.address ω a pcA at2
      (by rw [keepA 172 (by decide)];exact remaining) (by rw [keepA 171 (by decide)];exact alpha)
      (by rw [keepA 194 (by decide)];exact group) nonempty sizeFit countFit constantFit arenaFit headerFit
  let b := run Q ω a t
  have atB : b.pc=entry+59 := pos
  let d := run Q ω b 8
  obtain ⟨pd,md,id,od,kd,wd⟩ := reg_circuit Q ω firstScanArgs b (atB.symm ▸ site.args)
  change d.mem=regEval firstScanArgs b.mem at md
  have atD : d.pc=entry+67 := pd.trans (by rw [atB];rfl)
  have evaluation : (d.mem 1).toNat=0 ∧ d.mem 2=b.mem 66 ∧ d.mem 3=b.mem 67 ∧
      d.mem 32=b.mem 192 ∧ d.mem 37=b.mem 262 ∧ d.mem 39=b.mem 257 ∧
      d.mem 42=b.mem 256 ∧ d.mem 43=b.mem 258 := by
    rw [md]
    simp [firstScanArgs,regEval,Assignment.apply,RegOp.eval,Function.update]
  obtain ⟨zero,widthD,baseD,primeD,headD,uD,vD,jD⟩ := evaluation
  have argsSmall : regCells firstScanArgs ⊆ Finset.range 85 := by decide
  have largeB (i : ℕ) (hi : 85 ≤ i) : b.mem i=c.mem i := (keepB i (.inr (by omega))).trans (keepA i (by omega))
  have largeD (i : ℕ) (hi : 85 ≤ i) : d.mem i=c.mem i := by
    rw [md,regEval_preserves _ _ i (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp (argsSmall h)))]
    exact largeB i hi
  have high : 85≤ base := (show 85≤512 by decide).trans ((Nat.le_add_right 512 _).trans (Nat.le_succ _))
  have image : HeaderImage d base 0 (countHeader j) := by
    intro i hi
    rw [readBit,largeD _ (high.trans (Nat.le_add_right ..))]
    exact im i hi
  have size : (d.mem 2).toNat=w := (congrArg BitVec.toNat widthD).trans width
  have origin : (d.mem 3).toNat=base := (congrArg BitVec.toNat baseD).trans heap
  obtain ⟨s,_,pz,ptr,depth,num,_,iz,oz,kz,keepZ,wz⟩ :=
    inline_scan_count_header site.scan ω d base 0 j atD zero size origin (by omega) (by omega)
      (by omega) (by simpa only [Nat.zero_add,countHeader_len] using headerFit)
      (by simpa only [Nat.zero_add] using heapFit) image
  let z := run Q ω d s
  have small : scanCountCells ⊆ Finset.range 85 := by decide
  have frame (i : ℕ) (hi : 85 ≤ i) : z.mem i=c.mem i :=
    (keepZ _ (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp (small h)))).trans (largeD i hi)
  have logD : d.mem 75=b.mem 75 := by
    rw [md]
    exact regEval_preserves _ _ _ (by decide)
  have logZ := (congrArg BitVec.toNat ((keepZ 75 (by decide)).trans logD)).trans logSize
  have result : ReadbackResult c z j base (Nat.clog 2 (m+σ)) :=
    ⟨by simpa only [Nat.zero_add] using ptr,(congrArg BitVec.toNat (keepZ 2 (by decide))).trans size,
      (congrArg BitVec.toNat (keepZ 3 (by decide))).trans origin,depth,num,
      (keepZ 32 (by decide)).trans (primeD.trans (largeB _ (by decide))),
      (keepZ 37 (by decide)).trans (headD.trans (largeB _ (by decide))),
      (keepZ 39 (by decide)).trans (uD.trans (largeB _ (by decide))),
      (keepZ 42 (by decide)).trans (vD.trans (largeB _ (by decide))),
      (keepZ 43 (by decide)).trans (jD.trans (largeB _ (by decide))),logZ,frame⟩
  let R := c.written∪Finset.range 85
  have wa : a.written⊆R := Finset.insert_subset (Finset.mem_union_right _ (by decide)) Finset.subset_union_left
  have wb : b.written⊆R := (footB t le_rfl).trans (Finset.union_subset wa Finset.subset_union_right)
  have ed : d.written=b.written∪regCells firstScanArgs := wd
  have wz' : z.written⊆R := (wz s le_rfl).trans (Finset.union_subset
    (ed ▸ Finset.union_subset wb (argsSmall.trans Finset.subset_union_right)) (small.trans Finset.subset_union_right))
  have clock : run Q ω c (1+t+8+s)=z := by rw [run_add,run_add,run_add,runA]
  refine ⟨1+t+8+s,?_⟩
  dsimp only
  rw [clock]
  exact ⟨pz,result,iz.trans (id.trans inB),oz.trans (od.trans outB),kz.trans (kd.trans coinB),
    fun h hh=>(run_written_mono Q ω c hh).trans (clock.symm ▸ wz')⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPublicReadback -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_public_readback_layout (finish : ℕ) (post : Program) :
    let Q := firstPublicReadbackProgram finish post
    FirstReadbackAt Q 898 ∧ ∀ i,Q[994+i]?=post[i]? := by
  intro Q
  let pre := firstPublicRecordProgram finish []
  have size : pre.length=898 := first_public_record_length finish
  have phase := first_readback_append pre post
  rw [size] at phase
  have expand : Q=pre++firstReadbackCode 898++post := by
    rw [show Q=firstPublicRecordProgram finish (firstReadbackCode 898++post) from rfl,
      first_public_record_snoc,List.append_assoc]
  refine ⟨expand ▸ phase,?_⟩
  intro i
  have readSize : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take]
    rfl
  have combined : (pre++firstReadbackCode 898).length=994 := by rw [List.length_append,size,readSize]
  rw [expand, List.getElem?_append_right (by rw [combined];omega),combined,Nat.add_sub_cancel_left]

theorem FirstRecordSampler.of_frame {w σ m j g D : ℕ} {c z : Config w}
    (state : FirstRecordSampler c σ m j g D) (frame : ∀ i,85 ≤ i → z.mem i=c.mem i) :
    FirstRecordSampler z σ m j g D := by
  obtain ⟨a,b,c',d,e,f,h,i,t,u,bits,raw⟩ := state
  constructor <;>
    simp only [frame 171 (by decide),frame 172 (by decide),frame 192 (by decide),
      frame 193 (by decide),frame 194 (by decide),frame 202 (by decide),
      frame 203 (by decide),frame 205 (by decide),frame 141 (by decide),frame 142 (by decide)] <;> assumption

attribute [local irreducible] DynBrooks.run

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem first_public_readback_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth ≤ cw ∧ FirstPublicReadbackAt k cw K := by
  obtain ⟨A,fields⟩ := first_record_bounds k
  obtain ⟨cw,_,sufficient,installed⟩ := first_public_record_at_least k (max minWidth (max A (2048*(k+1))))
  obtain ⟨K,charge⟩ := first_record_charge k cw
  refine ⟨cw,K,(le_max_left ..).trans sufficient,?_⟩
  have room := (le_max_right minWidth (max A (2048*(k+1)))).trans sufficient
  intro σ P T finish post hm mn twice hn alphabet m n w pr g base Q head
  have wA : A*ell n≤ w := Nat.mul_le_mul_right _ ((le_max_left ..).trans room)
  have wide : (2048*(k+1))*ell n≤ w := Nat.mul_le_mul_right _ ((le_max_right ..).trans room)
  obtain ⟨Φ,canonical,law,good⟩ := installed P T finish (firstReadbackCode 898++post) hm mn twice hn alphabet
  refine ⟨Φ,canonical,law,?_⟩
  filter_upwards [good] with ω event
  intro nonconstant j B L row u v
  obtain ⟨live,pos,different,same,_⟩ := canonical_first_change P hm nonconstant
  obtain ⟨nonterminal,_,cj,_,_⟩ := canonical_first_trigger P T (Φ ω).1 j pos live head same different
  obtain ⟨c,τ,atC,pc,empty,quiet,image,tail,srcU,srcJ,srcV,srcH,x,rp,cursor,sampler,storage,foot,_,_⟩ :=
    event nonconstant
  change streamState Q P T ω j=some c at atC
  let f:=feed c [(streamWords P T).getD j 0]
  let d:=run Q ω f τ
  have fits : FirstRecordBounds w σ m n j (hashRounds L (hashB σ m)) :=
    fields P T (Φ ω).1 hm mn hn alphabet wA j live nonterminal cj
  have hs : 1≤ σ := (Nat.zero_le _).trans_lt head.isLt
  obtain ⟨_,constant,size,sumRoom,countRoom,arenaRoom,headerRoom⟩ :=
    first_record_address_bounds hm mn hn hs alphabet live.le wide
  have jRoom : j<2^w := (by omega : j<4*(j+2)).trans countRoom
  have observed : (d.mem 258).toNat=j := by
    rw [show d.mem 258=BitVec.ofNat w j from srcJ,BitVec.toNat_ofNat,Nat.mod_eq_of_lt jRoom]
  have remaining : (d.mem 172).toNat+j=m := by rw [show (d.mem 172).toNat=m-j from sampler.remaining];exact Nat.sub_add_cancel live.le
  have headImage : HeaderImage d base 0 (countHeader j) :=
    header_image_of_append d base 0 [] _ j image
  have endpoint : base+(countHeader j).length/w<2^w := by
    have H : base+((countHeader j).length+2*countHashBits σ m 0 j)/w+1<2^w := fits.wordEnd g
    exact (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) (Nat.le_add_right _ _)) base).trans_lt
      ((Nat.lt_succ_self _).trans H)
  obtain ⟨site,returned⟩ := first_public_readback_layout finish post
  obtain ⟨s,done,data,input,output,coins,footprint⟩ :=
    first_readback (σ:=σ) (m:=m) (g:=g) site ω d pc observed remaining sampler.alphabet sampler.group
      (Nat.zero_lt_of_lt size) sumRoom countRoom constant arenaRoom headerRoom headImage endpoint
  let z:=run Q ω d s
  have high : 512≤ base := (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  have sameBit (i : ℕ) : readBit z.mem base i=readBit d.mem base i := by
    unfold readBit
    rw [data.frame _ ((by decide : 85≤512).trans (high.trans (Nat.le_add_right ..)))]
  have finalFoot : z.written⊆firstRecordArena σ m n j w g :=
    (footprint s le_rfl).trans (Finset.union_subset foot
      (((Finset.range_mono (by decide : 85≤512)).trans Finset.subset_union_left).trans Finset.subset_union_left))
  have decoded : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) z u v :=
    ⟨data.offset,data.word,data.heap,data.depth,data.count,(congrArg BitVec.toNat data.prime).trans sampler.prime,
      data.head.trans srcH,data.runLabel.trans srcU,data.nextLabel.trans srcV,(congrArg BitVec.toNat data.runCount).trans observed,data.sizeLog,
      (congrArg BitVec.toNat (data.frame 258 (by decide))).trans observed⟩
  have atZ : run Q ω f (τ+s)=z := run_add ..
  have noInput : z.input=[] := input.trans empty
  have rate (h : ℕ) (hh : h≤ τ+s) : (spaceBits w (run Q ω f h):ℝ) ≤
      K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
    apply charge P T (Φ ω).1 hm mn hn alphabet nonterminal
    change (run Q ω f h).written ⊆ firstRecordArena σ m n (lvl B 0).c w g
    rw [show (lvl B 0).c=j from cj]
    exact (run_written_mono Q ω f hh).trans (atZ.symm ▸ finalFoot)
  refine ⟨c,τ+s,atC,?_⟩
  dsimp only
  rw [atZ]
  refine ⟨done,noInput,output.trans quiet,decoded,?_,?_,?_,?_,?_,sampler.of_frame data.frame,storage.frame (fun r hr=> data.frame r (by omega)),finalFoot,?_,rate⟩
  · intro i hi
    rw [sameBit];exact image i hi
  · intro i hi
    rw [sameBit];exact tail i hi
  · exact (congrArg BitVec.toNat (data.frame 272 (by decide))).trans x
  · exact (congrArg BitVec.toNat (data.frame 273 (by decide))).trans rp
  · exact coins.symm ▸ cursor
  · intro r ready
    have atRead : Q[z.pc]?=some (.read r) := by rw [show z.pc=994 from done];exact (returned 0).trans ready
    rw [streamState,atC,Option.bind_some]
    exact (complete_iff Q ω f z).mpr ⟨⟨⟨r,atRead⟩,noInput⟩,τ+s,atZ⟩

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

/- Stage.ProjectionWorkspaceWidth -/
section
namespace ExactPatternStream.HashProof

theorem projection_shared_width (k n m σ : ℕ) (hm : 1 ≤ m) (hσ : 1 ≤ σ)
    (hmn : m ≤ n) (alphabet : σ ≤ n^k) :
    let b := hashB σ m
    let w := (2*(64*(k+1)+33))*ell n
    4*hashQ b+2 ≤ w ∧ b ≤ w ∧ hashPrime b*hashPrime b ≤ 2^w := by
  let l := ell n
  let a := (k+1)*l
  let t := Nat.clog 2 (m+σ)
  let b := hashB σ m
  let w := (2*(64*(k+1)+33))*l
  have lpos : 1 ≤ l := MainProof.ell_pos n
  have hn : n ≤ 2^l := (MainProof.lt_pow_ell n).le
  have el : l ≤ a := by
    dsimp only [a]
    rw [Nat.succ_mul]
    omega
  have ek : k*l ≤ a := by
    dsimp only [a]
    rw [Nat.succ_mul]
    omega
  have nk : n^k ≤ 2^(k*l) := by
    rw [Nat.mul_comm k l,Nat.pow_mul]
    exact Nat.pow_le_pow_left hn k
  have x := hmn.trans (hn.trans (Nat.pow_le_pow_right (n:=2) (by decide) el))
  have y := alphabet.trans (nk.trans (Nat.pow_le_pow_right (n:=2) (by decide) ek))
  have sum : m+σ ≤ 2^(a+1) := by rw [Nat.pow_succ]; omega
  have atmost : a+1 ≤ (k+2)*l := by
    change (k+1)*l+1 ≤ (k+1+1)*l
    rw [Nat.succ_mul (k+1) l]
    omega
  have bound : t ≤ (k+2)*l := (Nat.clog_le_of_le_pow (b:=2) sum).trans atmost
  have big : bigL σ m ≤ 2^(t+3) := by
    change 8*t ≤ 2^(t+3)
    rw [Nat.pow_add,Nat.mul_comm 8 t]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have bcap : b ≤ 16*(t+3) :=
    Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (b:=2) big)
  have bmin : 4 ≤ b := by
    have hb := (ImplementationProof.packed_widths hσ hm).1
    change 1 ≤ 16*Nat.clog 2 (bigL σ m) at hb
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  have digits : 4*hashQ b+2 ≤ w := by
    have coefficients : 32*(k+2)+98 ≤ 2*(64*(k+1)+33) := by omega
    have left : 4*hashQ b+2 ≤ 32*((k+2)*l)+98 := by
      unfold hashQ
      omega
    calc
      _ ≤ 32*((k+2)*l)+98 := left
      _ ≤ (32*(k+2)+98)*l := by
        rw [Nat.add_mul (32*(k+2)) 98 l,Nat.mul_assoc 32 (k+2) l]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ ≤ w := Nat.mul_le_mul_right _ coefficients
  have b_le : b ≤ w := by
    apply le_trans _ digits
    unfold hashQ
    omega
  exact ⟨digits,b_le,hash_prime_square_fits b w bmin b_le⟩

end ExactPatternStream.HashProof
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

private theorem lemma92FirstPublicDigest_first_seeded_parent {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (j : ℕ) :
    let B:=seededBuild P T seed
    let L:=lvl B 0
    let r:=seededF seed 0 L.u L.v j (rootGroup j L.u L.v)
    0< topIndex B → L.c=j → (lvl B 1).P.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) := by
  intro B L r live count
  have root : L.i=0 ∧ (labels L.P).getD 0 default=.guard := by
    dsimp only [L,B,seededBuild,build]
    rw [buildFrom];dsimp only
    split_ifs <;> exact ⟨rfl,rfl⟩
  have actual := (promotion_at_level (seededF seed) (rawStr P) (rawStr T) 0 live).2.1
  let node (x : List Bool×(ℕ×ℕ)×Bool) := some (Label.node x.1 x.2.1 x.2.2)
  change (lvl B 1).P.head?.map ParseTree.label=node (seededF seed L.i L.u L.v L.c
    (([(labels L.P).getD 0 default]++List.replicate L.c L.u)++[L.v])) at actual
  rw [root.1,root.2,count] at actual
  exact actual

private theorem DecodedRoot.copy {w σ m j base : ℕ} {u v : Label} {c d : Config w}
    (h : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) c u v) (mem : d.mem=c.mem) :
    DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) d u v := by
  obtain ⟨a,b,e,f,g,k,l,o,p,t,v',x⟩:=h
  constructor <;> rw [mem] <;> assumption

private theorem lemma92FirstPublicDigest_sampler_low_frame {w σ m j g D : ℕ} {c d : Config w}
    (state : FirstRecordSampler c σ m j g D) (frame : ∀ i,60 ≤ i → i<512 → d.mem i=c.mem i) :
    FirstRecordSampler d σ m j g D := by
  obtain ⟨a,b,e,f,h,i,k,l,o,t,bits,raw⟩:=state
  constructor <;> simp only [frame 171 (by decide) (by decide),frame 172 (by decide) (by decide),
    frame 192 (by decide) (by decide),frame 193 (by decide) (by decide),frame 194 (by decide) (by decide),
    frame 202 (by decide) (by decide),frame 203 (by decide) (by decide),frame 205 (by decide) (by decide),
    frame 141 (by decide) (by decide),frame 142 (by decide) (by decide)] <;> assumption

attribute [local irreducible] DynBrooks.run

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem first_public_digest_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth≤ cw ∧ FirstPublicDigestAt k cw K := by
  obtain ⟨A,fieldWidth⟩:=first_record_bounds k
  let M:=max A (2048*(k+1))
  obtain ⟨cw,_,floor,decodedRun⟩:=first_public_readback_at_least k (max minWidth M)
  obtain ⟨K,charge⟩:=first_record_charge k cw
  refine ⟨cw,K,(le_max_left ..).trans floor,?_⟩
  have big : M≤ cw := (le_max_right ..).trans floor
  intro σ P T finish post hm mn twice hn alphabet m n w pr g Q head
  let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
  let b:=hashB σ m
  let q:=hashQ b
  have hs : 1≤ σ := (Nat.zero_le _).trans_lt head.isLt
  have wA : A*ell n≤ w := Nat.mul_le_mul_right _ ((le_max_left ..).trans big)
  have wide : 2048*(k+1)*ell n≤ w := Nat.mul_le_mul_right _ ((le_max_right ..).trans big)
  have param : (8*(64*(k+2)+2))*ell n≤ w := (Nat.mul_le_mul_right _ (by omega : (8*(64*(k+2)+2))≤2048*(k+1))).trans wide
  have hw : (2*(64*(k+1)+33))*ell n≤ w := (Nat.mul_le_mul_right _ (by omega : 2*(64*(k+1)+33)≤2048*(k+1))).trans wide
  obtain ⟨frameWidth,bWidth,_⟩:=projection_shared_width k n m σ hm hs mn alphabet
  have normal : 4≤ b := by
    have t:=Nat.clog_pos (by decide : 1<2) (by dsimp only [m];omega : 1< m+σ)
    have v:=Nat.clog_pos (by decide : 1<2) (by unfold bigL;omega : 1< bigL σ m)
    dsimp only [b,hashB];omega
  obtain ⟨Φ,canonical,law,aeRun⟩:=decodedRun P T finish (firstDigestCode 994++post) hm mn twice hn alphabet
  refine ⟨Φ,canonical,law,?_⟩
  filter_upwards [aeRun] with ω event
  intro nonconstant j B u v r
  let L:=(j+2)*levelBits σ m 0
  let row:=levelSeed (Φ ω).1 0 L
  let D:=hashRounds L b
  let cap:=countHashBits σ m 0 j
  let start:=(countHeader j).length
  let bits:=start+countPayloadBits σ m n 0 j
  obtain ⟨live,pos,different,same,_⟩:=canonical_first_change P hm nonconstant
  obtain ⟨nonterminal,ue,cj,ve,_⟩:=canonical_first_trigger P T (Φ ω).1 j pos live head same different
  change (lvl B 0).c=j at cj
  change u=.raw head.val at ue
  change v=.raw P[j].val at ve
  have length : hashInputWidth σ m B 0=L := by unfold hashInputWidth;rw [cj]
  have room0:=promoted_count_room P T (Φ ω).1 hm mn hn hs alphabet param nonterminal
  have room : 2*(L+b+4)<2^w := by
    change 2*(hashInputWidth σ m B 0+b+4)<2^w at room0
    rwa [length] at room0
  have fits:=fieldWidth P T (Φ ω).1 hm mn hn alphabet wA j live nonterminal cj
  change FirstRecordBounds w σ m n j (hashRounds (hashInputWidth σ m B 0) b) at fits
  rw [length] at fits
  have labelFits : levelBits σ m 0≤ w := by
    have widthsFit : 2*levelBits σ m 0+3*Nat.clog 2 (j+2)+1≤ w := fits.metadata
    omega
  obtain ⟨_,_,_,_,signed,_,_⟩:=first_record_address_bounds hm mn hn hs alphabet live.le wide
  have little : 2*(j+1)<2^w := (by omega : 2*(j+1)<4*(j+2)).trans signed
  have work (h : b< L) : D*(4*q+2)+4*q+(D+1)*(4*q+2)≤ cap := by
    have h' : hashB σ m< hashInputWidth σ m B 0 := length.symm ▸ h
    have z:=projection_workspace_fits hs hm B 0 h'
    dsimp only [projectionRegionBits,projectionJobBits] at z
    rwa [length,cj] at z
  have high : 512≤ base := (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  obtain ⟨c,τ,atC,pc,empty,quiet,dec,image,_,res,modulus,cursor,sampler,storage,foot,_,_⟩:=event nonconstant
  change streamState Q P T ω j=some c at atC
  let f:=feed c [(streamWords P T).getD j 0]
  let d:=run Q ω f τ
  let fresh : Config w:={d with written:=∅}
  have decF : DecodedRoot (σ:=σ) (m:=m) (j:=j) (base:=base) fresh u v := dec.copy rfl
  have img : HeaderImage fresh base 0 (countHeader j++firstRecordPayload (w:=w) n j row u v) := by
    change HeaderImage fresh base 0 (countHeader j++firstRecordPayload (w:=w) n j
      (levelSeed (Φ ω).1 0 (hashInputWidth σ m B 0)) u v) at image
    rwa [length] at image
  obtain ⟨site,back⟩:=first_public_digest_layout finish post
  obtain ⟨s,done,digest,input,output,coins,exterior,writes⟩:=first_digest_run site ω fresh pc decF
    sampler.hashWidth sampler.labelWidth (ue.symm ▸ Coded.raw head.isLt) (ve.symm ▸ Coded.raw P[j].isLt) row img
    hs (by omega : 60≤ base) labelFits normal (bWidth.trans hw) (frameWidth.trans hw) fits.seedBits
    work room little fits.bitEnd (fits.wordEnd g)
  let z:=run Q ω d s
  let core:=run Q ω fresh s
  have replay : z=withPriorWrites d.written core := by
    have restore : withPriorWrites d.written fresh=d := by simp [withPriorWrites,fresh]
    change run Q ω d s=_
    conv_lhs => rw [←restore]
    exact run_prior ..
  have region : core.written⊆Finset.range 60∪guardedRecordArea base bits w := by
    simpa only [fresh,Finset.empty_union] using writes
  have frame (i : ℕ) (lo : 60 ≤ i) (hi : i< base) : z.mem i=d.mem i := by
    rw [replay]
    apply run_mem_of_unwritten Q ω fresh s i
    intro hit
    rcases Finset.mem_union.mp (region hit) with small|cell
    · exact Nat.not_lt_of_ge lo (Finset.mem_range.mp small)
    · exact (Nat.not_lt_of_ge (packed_area_interval.mp cell).1) hi
  have fullStorage : FirstPromotionStorage P T (Φ ω).1 z := by
    apply storage.transport (fun r hr hi=> frame r (by omega) hi)
    intro x _ _ _ hx
    change x < trainedPayloadStart σ m n B 0 + countHashBits σ m 0 (lvl B 0).c ∨
      trainedPayloadStart σ m n B 0 + 2*countHashBits σ m 0 (lvl B 0).c ≤ x at hx
    simp only [trainedPayloadStart,startBit,Finset.sum_range_zero,Nat.zero_add,trainedCounts,cj] at hx
    rw [replay]
    exact exterior x hx
  have inR : z.written⊆firstRecordArena σ m n j w g := by
    rw [replay]
    apply Finset.union_subset _ foot
    exact region.trans (Finset.union_subset
      (((Finset.range_mono (by decide : 60≤512)).trans Finset.subset_union_left).trans Finset.subset_union_left)
      Finset.subset_union_right)
  have clock : run Q ω f (τ+s)=z := run_add ..
  have atZ : z.pc=3180 := by rw [replay];exact done
  have noInput : z.input=[] := by rw [replay];exact input.trans empty
  have noOutput : z.output=[] := by rw [replay];exact output.trans quiet
  have digestZ : (z.mem 41).toNat=(BitVec.ofBoolListBE r.1).toNat := by rw [replay];exact digest
  have coinEq : z.coinPos=d.coinPos := by rw [replay];exact coins
  have sD : FirstRecordSampler d σ m j g D := by
    change FirstRecordSampler d σ m j g (hashRounds (hashInputWidth σ m B 0) b) at sampler
    rwa [length] at sampler
  have rate (h : ℕ) (hh : h≤ τ+s) : (spaceBits w (run Q ω f h):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
    apply charge P T (Φ ω).1 hm mn hn alphabet nonterminal
    change (run Q ω f h).written⊆firstRecordArena σ m n (lvl B 0).c w g
    rw [cj]
    exact (run_written_mono Q ω f hh).trans (clock.symm ▸ inR)
  refine ⟨c,τ+s,atC,?_⟩
  dsimp only
  rw [clock]
  refine ⟨atZ,noInput,noOutput,lemma92FirstPublicDigest_first_seeded_parent P T (Φ ω).1 j nonterminal cj,digestZ,
    (congrArg BitVec.toNat (frame 258 (by decide) (by omega))).trans dec.savedCount,
    (congrArg BitVec.toNat (frame 272 (by decide) (by omega))).trans res,
    (congrArg BitVec.toNat (frame 273 (by decide) (by omega))).trans modulus,
    coinEq.symm ▸ cursor,lemma92FirstPublicDigest_sampler_low_frame sD (fun i lo hi=> frame i lo (hi.trans_le high)),fullStorage,inR,?_,rate⟩
  intro a read
  have atRead : Q[z.pc]?=some (.read a) := by rw [atZ];exact (back 0).trans read
  rw [streamState,atC,Option.bind_some]
  exact (complete_iff Q ω f z).mpr ⟨⟨⟨a,atRead⟩,noInput⟩,τ+s,clock⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem solution (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth≤ cw ∧ FirstPublicDigestAt k cw K :=
  @ExactPatternStream.ImplementationProof.first_public_digest_at_least k minWidth
