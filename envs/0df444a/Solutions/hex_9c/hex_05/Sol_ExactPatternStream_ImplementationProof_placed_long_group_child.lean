-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.placed_long_group_child
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:38:37.560983+00:00
-- url     : https://prove2.me/submissions/a73c474a-6589-43c8-bf38-ce9b63d0234c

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
import Theorems.hex_eb.hex_9c.Thm_ExactPatternStream_ImplementationProof_close_parked_emitted_group
import Theorems.hex_26.hex_0b.Thm_ExactPatternStream_ImplementationProof_persistent_long_child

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

/- Stage.CounterStackImage -/
section
namespace ExactPatternStream.CounterProof
open PackedRAM

theorem slot_read_exact {w : ℕ} {mem : ℕ→BitVec w} {base off width digit : ℕ}
    (xs : List ℕ) (image : SlotsAt mem base off width (digit::xs))
    (fit : digit < 2^width) (result : BitVec w)
    (bits : ∀ j,result.getLsbD j=if j < width then readBit mem base (off+j) else false) :
    result=BitVec.ofNat w digit := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  rw [bits,BitVec.getLsbD_ofNat]
  by_cases bound : j < width
  · simp [bound,h,image.1 j bound]
  · have above := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega : width ≤ j)))
    simp [bound,above]

end ExactPatternStream.CounterProof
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

private theorem lemma92StreamingTrigger_suffix_succ (u a : Label) (first : Bool) (S : List Label) (k : ℕ) :
    ActiveSuffix u first (S++[a]) (k+1) ↔ a=u ∧ ActiveSuffix u first S k := by
  have rep : List.replicate (k+1) u=List.replicate k u++[u] := List.replicate_succ'
  constructor
  · rintro ⟨U,he,hb⟩
    rw [rep,←List.append_assoc] at he
    have endp:=congrArg List.getLast? he
    have hu : a=u := by simpa using endp
    subst a
    exact ⟨rfl,U,List.append_cancel_right he,hb⟩
  · rintro ⟨rfl,U,he,hb⟩
    exact ⟨U,by rw [rep,←List.append_assoc,he],hb⟩

private theorem lemma92StreamingTrigger_eligible_succ (u a : Label) (c k : ℕ) (q : TriggerState c) (h : k < c) :
    eligible u (triggerRead u c q a) (k+1) ↔ a=u ∧ eligible u q k := by
  by_cases e : a=u
  · subst a
    change _ ↔ u=u ∧ _
    simp only [eligible,triggerRead,if_pos rfl,true_and]
    have hle : k+1 ≤ min (q.1.val+1) (c+1) ↔ k≤ q.1.val := by omega
    have hlt : k+1 < min (q.1.val+1) (c+1) ↔ k < q.1.val := by omega
    change (k+1 ≤ min (q.1.val+1) (c+1) ∧ (if k+1 < min (q.1.val+1) (c+1) then _ else _)=true) ↔ _
    by_cases small : k < q.1.val
    · simp [h,h.le,hle,small,hlt.mpr small]
    · simp [h,h.le,hle,small,mt hlt.mp small]
  · simp [eligible,triggerRead,e]

theorem trigger_suffix (u : Label) (c : ℕ) (first : Bool) (S : List Label) :
    ∀ k ≤ c, eligible u (S.foldl (triggerRead u c) (triggerStart c first)) k ↔ ActiveSuffix u first S k := by
  induction S using List.reverseRecOn with
  | nil =>
    intro k hk; cases k <;> simp [eligible,triggerStart,ActiveSuffix,boundary]
  | append_singleton S a ih =>
    intro k hk
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases k with
    | zero =>
      have act : ActiveSuffix u first (S++[a]) 0 ↔ alphaOf a=true := by simp [ActiveSuffix,boundary]
      rw [act]
      by_cases e : a=u
      · subst a; simp [eligible,triggerRead]
      · simp [eligible,triggerRead,e]
    | succ k => rw [lemma92StreamingTrigger_eligible_succ _ _ _ _ _ (by omega),lemma92StreamingTrigger_suffix_succ,ih k (by omega)]

theorem trigger_online (S : List Label) (A : List Bool) (u v a : Label) (c : ℕ) (first : Bool)
    (ann : ∀ j≤ S.length,A.getD j false=boundary first (S.take j)) :
    triggerHit u v c (S.foldl (triggerRead u c) (triggerStart c first)) a=true ↔
      ∃ x∈trigOcc (S++[a]) A u c v, x+c=S.length := by
  have hit (q : TriggerState c) : triggerHit u v c q a=true ↔ a=v ∧ eligible u q c := by
    simp [triggerHit,eligible,and_assoc]
  rw [hit,trigger_suffix _ _ _ _ _ le_rfl]
  constructor
  · rintro ⟨rfl,U,he,hb⟩
    have hx : U.length+c=S.length := by simp [he]
    refine ⟨U.length,List.mem_filter.mpr ⟨List.mem_range.mpr (by simp; omega),?_⟩,hx⟩
    apply decide_eq_true; constructor
    · simp [he,slice,List.append_assoc]; omega
    · rw [ann _ (by omega),he,List.take_left]; exact hb
  · rintro ⟨x,mem,fit⟩
    obtain ⟨eqn,on⟩:=of_decide_eq_true (List.mem_filter.mp mem).2
    have hle : x≤ S.length := by omega
    have hh : slice (S++[a]) x (x+c+1)=S.drop x++[a] := by
      unfold slice
      rw [List.drop_append_of_le_length hle,List.take_of_length_le (by simp; omega)]
    rw [hh] at eqn
    have ha : a=v := by simpa using congrArg List.getLast? eqn
    subst a
    refine ⟨rfl,S.take x,?_,?_⟩
    · rw [←List.append_cancel_right eqn,List.take_append_drop]
    · rw [←ann _ hle]; exact on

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

theorem counter_fields_length (width : ℕ) (ds : List ℕ) :
    (counterFields width ds).length = ds.length * width := by
  induction ds with
  | nil => simp [counterFields]
  | cons d ds ih =>
    change (counterField width d ++ counterFields width ds).length = _
    simp [ih,counterField,Nat.succ_mul,Nat.add_comm]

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

theorem counter_fields_image {w base off width : ℕ} (c : Config w) (ds : List ℕ) :
    HeaderImage c base off (counterFields width ds) ↔ SlotsAt c.mem base off width ds := by
  induction ds generalizing off with
  | nil => simp [counterFields,HeaderImage,SlotsAt]
  | cons d ds ih =>
    change HeaderImage c base off (counterField width d ++ counterFields width ds) ↔ _ ∧ _
    rw [header_image_append_iff, ih]
    have sz : (counterField width d).length = width := by simp [counterField]
    rw [sz]
    apply and_congr_left
    intro _
    constructor
    · intro image j hj
      simpa [counterField,List.getElem?_ofFn,hj] using image j (by rw [sz]; exact hj)
    · intro image j hj
      have inside : j < width := sz ▸ hj
      simpa [counterField,List.getElem?_ofFn,inside] using image j inside

theorem counter_record_prefix_length (h u c : ℕ) (seed hash : Fin h → Bool)
    (x y : Fin u → Bool) (tr : Fin (c+2) × Bool) (r q : Fin (c+2)) :
    (counterRecordPrefix h u c seed hash x y tr r q).length =
      2*h + 2*u + Nat.clog 2 (2*(c+2)) + 2*Nat.clog 2 (c+2) := by
  simp only [counterRecordPrefix,List.length_append,counterField,List.length_ofFn]
  omega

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

theorem counter_seed_position {D q : Nat} (r : Fin D) (second : Bool)
    {j : Nat} (hj : j< q) : q*(2*r.val+second.toNat)+j < q*(2*D) := by
  have h := r.isLt
  calc
    _ < q*(2*r.val+second.toNat)+q := Nat.add_lt_add_left hj _
    _ = q*(2*r.val+second.toNat+1) := by rw [Nat.mul_succ]
    _ ≤ _ := Nat.mul_le_mul_left q (by cases second <;> simp [Bool.toNat] <;> omega)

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

end ExactPatternStream.PackedRAM
end

/- Stage.PackedProjectionDigits -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92PackedProjectionDigits_join_lt {m n lo hi : Nat} (hlo : lo < m) (hhi : hi < n) :
    lo+m*hi < m*n := by
  have h := Nat.mul_le_mul_left m (show hi+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem frame_digits_fit (q tag first second alpha beta : Nat)
    (htag : tag < 4) (hf : first < 2^q) (hs : second < 2^q) (ha : alpha < 2^q) (hb : beta < 2^q) :
    frameDigits q tag first second alpha beta < 2^(4*q+2) := by
  have ab := lemma92PackedProjectionDigits_join_lt ha hb
  have sab := lemma92PackedProjectionDigits_join_lt hs ab
  have fsab := lemma92PackedProjectionDigits_join_lt hf sab
  refine Nat.lt_of_lt_of_le (lemma92PackedProjectionDigits_join_lt htag fsab) ?_
  rw [show 4*q+2=2+(q+(q+(q+q))) by omega]
  simp only [Nat.pow_add] <;> exact Nat.le_refl _

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

theorem job_bank_image_size (d q : Nat) (xs : List (Nat × Nat)) :
    (packedJobBankImage d q xs).length=(d+1)*(4*q+2) := by
  have size (rows : List Nat) :
      (rows.flatMap (fun i=> List.ofFn (fun j : Fin (4*q+2)=>
        (packedJobRecord q i xs).testBit j.val))).length=rows.length*(4*q+2) := by
    induction rows with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons]
        exact (Nat.add_comm (4*q+2) (rest.length*(4*q+2))).trans
          (Nat.succ_mul rest.length (4*q+2)).symm
  simpa only [packedJobBankImage,List.length_range] using size (List.range (d+1))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDriverWorkspace -/
section
namespace ExactPatternStream.HashProof

theorem projection_job_interval_fits (q d i : Nat) (inRange : i≤ d) :
    i*(4*q+2)+(4*q+2) ≤ (d+1)*(4*q+2) := by
  rw [←Nat.succ_mul i (4*q+2)]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ inRange)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBits -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobBits_row_bit {width : Nat} (f : Nat → Fin width → Bool) (rows : List Nat)
    (i j : Nat) (hi : i< rows.length) (hj : j< width) :
    (rows.flatMap (fun r=> List.ofFn (f r)))[i*width+j]?=some (f rows[i] ⟨j,hj⟩) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have inside : j<(List.ofFn (f r)).length := by simpa using hj
      rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside,List.getElem_ofFn]
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      have inside : (List.ofFn (f r)).length≤(i+1)*width+j := by
        rw [List.length_ofFn,Nat.succ_mul]
        omega
      rw [List.getElem?_append_right inside,List.length_ofFn,Nat.succ_mul]
      rw [show i*width+width+j-width=i*width+j by omega]
      exact ih i (by simpa using hi)

theorem projection_job_image_bit (d q i j : Nat) (jobs : List (Nat×Nat))
    (index : i≤ d) (bit : j<4*q+2) :
    (packedJobBankImage d q jobs)[i*(4*q+2)+j]?=some ((packedJobRecord q i jobs).testBit j) := by
  have inside : i<(List.range (d+1)).length := by simpa using Nat.lt_succ_of_le index
  simpa only [packedJobBankImage,List.getElem_range] using
    lemma92ProjectionJobBits_row_bit (fun r b=>(packedJobRecord q r jobs).testBit b.val) (List.range (d+1)) i j inside bit

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankImage -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_bank_image_iff {w base origin d q : ℕ} (c : Config w) (jobs : List (ℕ×ℕ)) :
    HeaderImage c base origin (packedJobBankImage d q jobs) ↔
    ∀ i≤ d,∀ j<4*q+2,readBit c.mem base (origin+i*(4*q+2)+j)=(packedJobRecord q i jobs).testBit j := by
  let width:=4*q+2
  have positive : 0< width := by dsimp [width]; omega
  constructor
  · intro image i live j bit
    have endAt := projection_job_interval_fits q d i live
    have room : i*width+j < (packedJobBankImage d q jobs).length := by
      rw [job_bank_image_size]
      change i*width+j<(d+1)*width
      change i*width+width≤(d+1)*width at endAt
      change j< width at bit
      omega
    rw [Nat.add_assoc,image _ room,projection_job_image_bit d q i j jobs live bit]
    rfl
  · intro rows s occupied
    rw [job_bank_image_size] at occupied
    let i:=s/width
    let j:=s%width
    have live : i≤ d := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr occupied)
    have bit : j< width := Nat.mod_lt _ positive
    have eqn : i*width+j=s := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod s width
    rw [←eqn,←Nat.add_assoc,rows i live j bit,projection_job_image_bit d q i j jobs live bit]
    rfl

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

theorem windowBits_bit {w o q : ℕ} (lo hi : BitVec w) (ho : o < w) (hq : q ≤ w) (j : ℕ) :
    (windowBits lo hi o q).getLsbD j =
      if j < q then if o+j < w then lo.getLsbD (o+j) else hi.getLsbD (o+j-w) else false := by
  rw [windowBits,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,lowBits_bit hq]
  by_cases hj : j < q
  · have jw : j < w := by omega
    by_cases h : o+j < w
    · simp [hj,h,jw,show j < w-o by omega]
    · simp [hj,h,jw,show ¬j < w-o by omega,BitVec.getLsbD_of_ge lo _ (by omega : w ≤ o+j),
        show j-(w-o)=o+j-w by omega]
  · simp [hj]

theorem heap_window {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ) (hq : q ≤ w) (j : ℕ) :
    (windowBits (mem (base+i/w)) (mem (base+i/w+1)) (i%w) q).getLsbD j =
      (if j < q then readBit mem base (i+j) else false) := by
  have ho:=Nat.mod_lt i hw
  rw [windowBits_bit _ _ ho hq]
  by_cases hj : j < q
  · rw [if_pos hj,if_pos hj]
    have pos : i+j=i%w+j+(i/w)*w := by have e:=Nat.div_add_mod' i w; omega
    rw [readBit,pos,Nat.add_mul_div_right _ _ hw,Nat.add_mul_mod_self_right]
    by_cases small : i%w+j < w
    · simp [small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
    · have rem : (i%w+j-w) < w := by omega
      have mod : (i%w+j)%w=i%w+j-w := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt rem]
      have div : (i%w+j)/w=1 := by
        have upper : (i%w+j)/w<2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
        have lower : 1≤(i%w+j)/w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        omega
      simp [small,mod,div]; congr 2 <;> omega
  · simp [hj]

theorem get_field_word {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) :
    (run getFieldCode ω c 16).mem 7=windowBits (c.mem (base+i/w)) (c.mem (base+i/w+1)) (i%w) q := by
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
    rw [val _ _ (by rw [field,sw]; exact hq),sw,field]
  have r0 (k : ℕ) (hk : k < 11) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 11) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 11) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 11) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 16=getFieldCode.length by rfl,own_instruction_fold ω getFieldCode c pc (by decide)]
  simp [getFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,windowBits,lowBits]

theorem packed_field_read {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    ((run getFieldCode ω c 16).mem 7).getLsbD j=if j < q then readBit c.mem base (i+j) else false := by
  rw [get_field_word hw hq ω c pc ix sw bs field safe cap,heap_window hw _ _ _ _ hq]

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

private theorem lemma92TriggerCircuit_trigger_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval triggerOps m
    let u:=eqWord (m 0) (m 1)
    let v:=eqWord (m 0) (m 2)
    let same:=eqWord (m 4) (m 3)
    let sat:=eqWord (m 4) (m 3+1)
    z 4=u*((m 4+1)-sat) ∧ z 5=u*m 5+(1-u)*m 7 ∧ z 14=v*(same*m 5+sat*m 6) := by
  let cmp := fun (x y : BitVec w) => m 8 - (x ^^^ y)/(x ^^^ y)
  let u := cmp (m 0) (m 1)
  let v := cmp (m 0) (m 2)
  let same := cmp (m 4) (m 3)
  let sat := cmp (m 4) (m 3+m 8)
  have h4 : regEval triggerOps m 4 = u*((m 4+m 8)-sat) := rfl
  have h5 : regEval triggerOps m 5 = u*m 5+(m 8-u)*m 7 := rfl
  have h14 : regEval triggerOps m 14 = v*(same*m 5+sat*m 6) := rfl
  simpa only [u,v,same,sat,cmp,one,eqWord] using And.intro h4 (And.intro h5 h14)

theorem trigger_registers {w c : ℕ} (mem : ℕ→BitVec w) (q : TriggerState c) (u v a : Label)
    (eu : mem 0=mem 1 ↔ a=u) (ev : mem 0=mem 2 ↔ a=v)
    (cnt : mem 3=BitVec.ofNat w c) (runlen : mem 4=BitVec.ofNat w q.1.val)
    (old : mem 5=bitWord w q.2) (au : mem 6=bitWord w (alphaOf u))
    (aa : mem 7=bitWord w (alphaOf a)) (unit : mem 8=1) (fit : c+1<2^w) :
    let z:=regEval triggerOps mem
    let next:=triggerRead u c q a
    z 4=BitVec.ofNat w next.1.val ∧ z 5=bitWord w next.2 ∧ z 14=bitWord w (triggerHit u v c q a) := by
  obtain ⟨n,b,hit⟩:=lemma92TriggerCircuit_trigger_eval mem unit
  dsimp only at n b hit ⊢
  have le:=q.1.isLt
  have unitCap : mem 3+1=BitVec.ofNat w (c+1) := by rw [cnt,BitVec.ofNat_add];rfl
  have word_inj (i j : ℕ) (hi : i<2^w) (hj : j<2^w) : BitVec.ofNat w i=BitVec.ofNat w j ↔ i=j := by
    constructor
    · intro h
      have eqn:=congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eqn
    · rintro rfl; rfl
  have equal : mem 4=mem 3 ↔ q.1.val=c := by rw [cnt,runlen]; exact word_inj _ _ (by omega) (by omega)
  have capped : mem 4=mem 3+1 ↔ q.1.val=c+1 := by rw [unitCap,runlen]; exact word_inj _ _ (by omega) fit
  have transition : triggerRead u c q a =
      if decide (a=u) then (⟨min (q.1.val+1) (c+1),by omega⟩,q.2) else (0,alphaOf a) := by
    simp [triggerRead]
  rw [n,b,hit]
  simp only [eqWord_correct,eu,ev,equal,capped]
  simp only [old,au,aa,runlen,transition,triggerHit]
  rcases lt_trichotomy q.1.val c with lt|eq|gt
  · have neq : q.1.val ≠ c := by omega
    have ns : q.1.val ≠ c+1 := by omega
    have minEq : min (q.1.val+1) (c+1)=q.1.val+1 := by omega
    cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,lt.not_ge,lt.not_gt,neq,ns,minEq,BitVec.ofNat_add]
  · cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,eq,BitVec.ofNat_add]
  · have eq : q.1.val=c+1 := by omega
    cases hu : decide (a=u) <;> cases hv : decide (a=v) <;>
      simp [bitWord,eq,BitVec.ofNat_add,Nat.min_eq_right (by omega : c+1 ≤ c+1+1)]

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

private theorem lemma92PadGeometry_slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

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

private theorem lemma92PadGeometry_piece_original {α : Type*} (S : List α) (u v z : α) (c p a : ℕ)
    (hp : p≤ a) (hend : a+c+1≤ S.length) (word : slice S a (a+c+1)=List.replicate c u++[v]) :
    lemma92PadGeometry_piece S u v z c p a=slice S p (a+c+1)++List.replicate (padCount c (a-p)) z := by
  dsimp only [lemma92PadGeometry_piece]
  rw [lemma92PadGeometry_slice_len S (by omega : a≤ S.length),←lemma92PadGeometry_slices_join S hp (show a≤ a+c+1 by omega),word]
  simp [List.append_assoc]

private theorem lemma92PadGeometry_loop_copy {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (k : ℕ) (hp : p≤ k) (hk : k< S.length) :
    (padLoop S u c v z p xs).1.getD (k-p+padShift c k p xs) z = S.getD k z := by
  induction xs generalizing p with
  | nil =>
    have hidx : k-p<(slice S p S.length).length := by simp [slice]; omega
    simpa [padLoop,padShift,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      show k-p< S.length-p by omega,show p+(k-p)=k by omega]
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    let e:=a+c+1
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:= (padLoop S u c v z e xs).1
    have hs : Y=slice S p e++List.replicate (padCount c (a-p)) z := lemma92PadGeometry_piece_original S u v z c p a hpa hen hw
    have hl : Y.length=e-p+padCount c (a-p) := by rw [hs,List.length_append,lemma92PadGeometry_slice_len S hen,List.length_replicate]
    change (Y++R).getD (k-p+padShift c k p (a::xs)) z=_
    by_cases hek : e≤ k
    · rw [padShift,if_pos hek]
      have hpos : k-p+(padCount c (a-p)+padShift c k e xs)=Y.length+(k-e+padShift c k e xs) := by
        dsimp [e] at *; omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ih e (lemma92PadGeometry_valid_tail hv) hek
    · rw [padShift,if_neg hek,Nat.add_zero,hs,List.append_assoc]
      have hi : k-p<(slice S p e).length := by rw [lemma92PadGeometry_slice_len S hen]; dsimp [e] at *; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
      simp [slice,show p+(k-p)=k by omega]

private theorem lemma92PadGeometry_loop_erase {α : Type*} [DecidableEq α] (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) :
    erase (padLoop S u c v z p xs).1 z=erase (slice S p S.length) z := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    change erase (lemma92PadGeometry_piece S u v z c p a++_) z=_
    rw [lemma92PadGeometry_piece_original S u v z c p a hpa hen hw,←lemma92PadGeometry_slices_join S (show p≤ a+c+1 by omega) hen]
    have hh:=ih (a+c+1) (lemma92PadGeometry_valid_tail hv)
    simpa [erase,List.filter_append,List.filter_replicate] using congrArg (erase (slice S p (a+c+1)) z ++ ·) hh

theorem copied_symbol {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c k : ℕ) (hne : u≠v) (hk : k< S.length) :
    (pad S A u c v z).1.getD (padRho S A u c v k) z=S.getD k z := by
  simpa only [pad,padRho,Nat.sub_zero] using lemma92PadGeometry_loop_copy S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) k (Nat.zero_le _) hk

theorem unpad_symbols {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c : ℕ) (hne : u≠v) (hz : z∉S) : erase (pad S A u c v z).1 z=S := by
  have hs : erase S z=S := List.filter_eq_self.mpr (fun y hy => by simpa using (show y≠z by rintro rfl; contradiction))
  simpa [pad,slice,hs] using lemma92PadGeometry_loop_erase S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne)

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

/- Stage.AnnotationPad -/
section
namespace ExactPatternStream.AnnotationProof

private theorem lemma92AnnotationPad_raw_block (S : List Label) (A : List Bool) (i c a : ℕ) (u v : Label)
    (h : Follows S A) (fresh : Label.marker i ∉ S) (fit : a+(c+2) ≤ S.length) :
    alphaGroup i u v c (slice S a (a+(c+2))) = decide (a+1 ∈ trigOcc S A u c v) := by
  let G := slice S a (a+(c+2))
  have len : G.length=c+2 := by simp [G,slice]; omega
  have last_ne : G.getD (c+1) default ≠ Label.marker i := by
    have hk : c+1< G.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    intro eqn
    exact fresh (eqn ▸ List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hk)))
  have first : G.getD 0 default = S.getD a default := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show a< S.length by omega),G,slice]
  have tail : G.drop 1 = slice S (a+1) (a+1+c+1) := by
    simp [G,slice,List.drop_take,List.drop_drop,Nat.add_assoc]; omega
  have prior := h (a+1) (by omega) (by omega)
  change alphaGroup i u v c G=_
  rw [alphaGroup, first, tail, ←show A.getD (a+1) false=alphaOf (S.getD a default) by simpa using prior]
  rw [decide_eq_false last_ne]
  simp [trigOcc,show a+1< S.length-c by omega]

private theorem lemma92AnnotationPad_raw_slice (S : List Label) (p e a b : ℕ) (hle : a+b ≤ e-p) :
    slice (slice S p e) a (a+b) = slice S (p+a) (p+a+b) := by
  simp only [slice,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem lemma92AnnotationPad_slice_left {α : Type*} (X Y : List α) (a b : ℕ) (h : a+b ≤ X.length) :
    slice (X++Y) a (a+b) = slice X a (a+b) := by
  simp only [slice,List.drop_append_of_le_length (show a≤ X.length by omega),Nat.add_sub_cancel_left,
    List.take_append_of_le_length (show b≤(X.drop a).length by simp; omega)]

private theorem lemma92AnnotationPad_slice_right {α : Type*} (X Y : List α) (a b : ℕ) (h : X.length≤ a) :
    slice (X++Y) a (a+b)=slice Y (a-X.length) (a-X.length+b) := by
  simp [slice,List.drop_append,List.drop_eq_nil_of_le h]

private theorem lemma92AnnotationPad_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hm := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hm
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ) := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact dvd_add (dvd_refl _) h
  exact_mod_cast hh

private theorem lemma92AnnotationPad_whole_gap {g a b : ℕ} (ha : g∣a) (hb : g∣b) (hlt : a< b) : a+g≤ b := by
  have := Nat.le_of_dvd (show 0< b-a by omega) (Nat.dvd_sub hb ha)
  omega

private theorem lemma92AnnotationPad_marks_len (n : ℕ) (hp : 0< n) : (lemma92AnnotationPad_marks n).length=n := by simp [lemma92AnnotationPad_marks]; omega

private theorem lemma92AnnotationPad_marks_at (n k : ℕ) (hk : k< n) : (lemma92AnnotationPad_marks n).getD k false=decide (k+1=n) := by
  by_cases h : k+1=n
  · subst n; simp [lemma92AnnotationPad_marks,List.getD]
  · have hl : k<(List.replicate (n-1) false).length := by simp; omega
    simp [lemma92AnnotationPad_marks,List.getD_eq_getElem?_getD,List.getElem?_append_left hl,h]

private theorem lemma92AnnotationPad_block_ending_marker (X : List Label) (i n b c : ℕ) (u v : Label)
    (h : b+(c+2)=X.length+n) (hn : 0< n) :
    alphaGroup i u v c (slice (X++List.replicate n (.marker i)) b (b+(c+2)))=true := by
  let W:=X++List.replicate n (Label.marker i)
  let G:=slice W b (b+(c+2))
  have hg : c+1< G.length := by simp [G,W,slice]; omega
  have hl : X.length≤ b+(c+1) := by omega
  have hx : G.getD (c+1) default=Label.marker i := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hg,Option.getD_some]
    simp only [G,W,slice,List.getElem_take,List.getElem_drop,List.getElem_append_right hl,List.getElem_replicate]
  change alphaGroup i u v c G=true
  rw [alphaGroup,hx]; simp

private theorem lemma92AnnotationPad_loop_blocks (S : List Label) (A : List Bool) (u v : Label) (i c : ℕ)
    (ann : Follows S A) (fresh : Label.marker i ∉ S)
    (xs : List ℕ) (p : ℕ)
    (sep : xs.Pairwise (fun a b => a+c+1≤ b))
    (rem : ∀ k, k∈xs ↔ p≤ k ∧ k∈trigOcc S A u c v) :
    let R:=padLoop S u c v (.marker i) p xs
    ∀ b, c+2∣b → b+(c+2)≤ R.1.length →
      R.2.getD (b+(c+1)) false = alphaGroup i u v c (slice R.1 b (b+(c+2))) := by
  induction xs generalizing p with
  | nil =>
    dsimp only
    intro b hb fit
    change b+(c+2) ≤ (slice S p S.length).length at fit
    have fit' : b+(c+2)≤ S.length-p := by simpa [slice] using fit
    have hraw:=lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by omega)
    have hno : p+b+1 ∉ trigOcc S A u c v := fun h =>
      List.not_mem_nil ((rem _).2 ⟨by omega,h⟩)
    change (List.replicate (slice S p S.length).length false).getD (b+(c+1)) false =
      alphaGroup i u v c (slice (slice S p S.length) b (b+(c+2)))
    rw [List.getD_replicate (h:=show b+(c+1)<(slice S p S.length).length by omega),
      lemma92AnnotationPad_raw_slice S p S.length b (c+2) fit',hraw,decide_eq_false hno]
  | cons x xs ih =>
    obtain ⟨px,xmem⟩:=(rem x).1 (.head _)
    obtain ⟨xb,xword,xact⟩ : x< S.length-c ∧ slice S x (x+c+1)=List.replicate c u++[v] ∧ A.getD x false=true := by
      simpa [trigOcc] using xmem
    let e:=x+c+1
    let g:=c+2
    let D:=slice S p e
    let n:=padCount c (x-p)
    let Y:=D++List.replicate n (.marker i)
    let R:=padLoop S u c v (.marker i) e xs
    have xl : (slice S p x).length=x-p := by simp [slice]; omega
    have dl : D.length=x-p+c+1 := by simp [D,e,slice]; omega
    have yl : Y.length=x-p+c+1+n := by simp [Y,dl]
    have yd : g∣Y.length := by rw [yl]; exact lemma92AnnotationPad_piece_dvd c (x-p)
    have yp : 0< Y.length := by omega
    have ng : n< g := by
      have hh:=Int.emod_lt_of_pos (1-((x-p:ℕ):ℤ)) (show (0:ℤ)< c+2 by omega)
      dsimp [n,g,padCount]; omega
    have xy : slice S p x ++ List.replicate c u ++ [v]=D := by
      rw [List.append_assoc,←xword]
      unfold D slice
      conv_rhs => rw [show e-p=(x-p)+(e-x) by dsimp [e]; omega,List.take_add,List.drop_drop]
      rw [show p+(x-p)=x by omega]
    have factor : padLoop S u c v (.marker i) p (x::xs) = (Y++R.1, lemma92AnnotationPad_marks Y.length++R.2) := by
      simp only [padLoop,xl,xy]
      rfl
    have sep' := List.pairwise_cons.mp sep
    have rem' : ∀ k, k∈xs ↔ e≤ k ∧ k∈trigOcc S A u c v := by
      intro k
      constructor
      · intro hk; exact ⟨sep'.1 _ hk,((rem _).1 (.tail _ hk)).2⟩
      · rintro ⟨h,hm⟩
        have hk := (rem k).2 ⟨by dsimp [e] at h; omega,hm⟩
        exact List.mem_cons.mp hk |>.resolve_left (by dsimp [e] at h; omega)
    dsimp only
    rw [factor]
    intro b hb fit
    change g∣b at hb
    change b+g≤(Y++R.1).length at fit
    change (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=alphaGroup i u v c (slice (Y++R.1) b (b+g))
    by_cases inPiece : b+g ≤ Y.length
    · rw [lemma92AnnotationPad_slice_left _ _ _ _ inPiece]
      have bitRange : b+(c+1)<(lemma92AnnotationPad_marks Y.length).length := by rw [lemma92AnnotationPad_marks_len _ yp]; dsimp [g] at inPiece; omega
      rw [show (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=(lemma92AnnotationPad_marks Y.length).getD (b+(c+1)) false by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left bitRange], lemma92AnnotationPad_marks_at _ _ (by simpa [lemma92AnnotationPad_marks_len _ yp] using bitRange)]
      by_cases last : b+g=Y.length
      · have be : b+(c+1)+1=Y.length := by dsimp [g] at last; omega
        rw [decide_eq_true be]
        by_cases hz : n=0
        · have eqY : Y=D := by simp [Y,hz]
          have rawFit : b+g≤ e-p := by dsimp [e]; omega
          rw [eqY,lemma92AnnotationPad_raw_slice S p e b g rawFit,lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by dsimp [g,e] at rawFit; omega)]
          have eqx : p+b+1=x := by dsimp [g] at last; omega
          simp [eqx,xmem]
        · exact (lemma92AnnotationPad_block_ending_marker D i n b c u v (by simpa [Y] using last) (by omega)).symm
      · have less : b+g< Y.length := by omega
        have gap:=lemma92AnnotationPad_whole_gap (dvd_add hb (dvd_refl g)) yd less
        have rawFit : b+g≤ D.length := by omega
        have fit' : b+g≤ e-p := by dsimp [e]; omega
        rw [show slice Y b (b+g)=slice D b (b+g) from lemma92AnnotationPad_slice_left D _ b g rawFit,
          lemma92AnnotationPad_raw_slice S p e b g fit', lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by dsimp [g,e] at fit'; omega)]
        have kx : p+b+1< x := by dsimp [g] at gap ng; omega
        have miss : p+b+1 ∉ trigOcc S A u c v := by
          intro hk
          rcases List.mem_cons.mp ((rem _).2 ⟨by omega,hk⟩) with he | ht
          · omega
          · have := sep'.1 _ ht; omega
        simp [miss,show b+(c+1)+1≠Y.length by dsimp [g] at less; omega]
    · have yb : Y.length≤ b := by
        have gap:=lemma92AnnotationPad_whole_gap yd (dvd_add hb (dvd_refl g)) (by omega)
        omega
      rw [lemma92AnnotationPad_slice_right Y R.1 b g yb]
      have bitAfter : (lemma92AnnotationPad_marks Y.length).length≤ b+(c+1) := by rw [lemma92AnnotationPad_marks_len _ yp]; omega
      have off : b+(c+1)-(lemma92AnnotationPad_marks Y.length).length=(b-Y.length)+(c+1) := by rw [lemma92AnnotationPad_marks_len _ yp]; omega
      rw [show (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=R.2.getD ((b-Y.length)+(c+1)) false by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right bitAfter,off]]
      have tailFit : (b-Y.length)+g≤ R.1.length := by
        simp only [List.length_append] at fit
        omega
      exact ih e sep'.2 rem' (b-Y.length) (Nat.dvd_sub hb yd) tailFit

theorem pad_block (S : List Label) (A : List Bool) (u v : Label) (i c b : ℕ)
    (distinct : u≠v) (ann : Follows S A) (fresh : Label.marker i ∉ S)
    (aligned : c+2∣b) (fit : b+(c+2)≤(pad S A u c v (.marker i)).1.length) :
    (pad S A u c v (.marker i)).2.getD (b+(c+2)) false =
      alphaGroup i u v c (slice (pad S A u c v (.marker i)).1 b (b+(c+2))) := by
  have sorted : (trigOcc S A u c v).Pairwise (·<·) := List.pairwise_lt_range.filter _
  have sep := sorted.imp_of_mem (fun hx hy hxy => ResidualProof.trigger_separation distinct hx hy hxy)
  exact lemma92AnnotationPad_loop_blocks S A u v i c ann fresh _ 0 sep (by simp) b aligned fit

end ExactPatternStream.AnnotationProof
end

/- Stage.PadCompare -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92PadCompare_card_other {A : Type*} [DecidableEq A] (W : List A) (z : A) :
    ((Finset.range W.length).filter (fun j => W.getD j z≠z)).card=(erase W z).length := by
  induction W with
  | nil => simp [erase]
  | cons a xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases ha : a=z <;> simp [erase,List.filter_cons,ha,Nat.add_comm]

theorem pad_support {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) (j : ℕ)
    (hval : (pad S C u c v z).1.getD j z≠z) :
    ∃ k< S.length, padRho S C u c v k=j := by
  classical
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let M:=(Finset.range W.length).filter (fun i => W.getD i z≠z)
  have hr : StrictMono r := rho_strict ..
  have len : W.length=r S.length := (pad_sizes S C u v z c hne).1
  have hsub : (Finset.range S.length).image r⊆M := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    have he:=Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hr he).trans_eq len.symm),?_⟩
    have e:=copied_symbol S C u v z c k hne he
    change W.getD (r k) z=S.getD k z at e
    rw [e]; simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he] using
      (show S[k]≠z by rintro eqn; exact hz (eqn ▸ List.getElem_mem he))
  have hcard : M.card=S.length := (lemma92PadCompare_card_other W z).trans (congrArg List.length (unpad_symbols S C u v z c hne hz))
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard,Finset.card_image_of_injective _ hr.injective,Finset.card_range])
  have hj : j< W.length := by
    by_contra! h
    change W.getD j z≠z at hval
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at hval
  have hm : j∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hval⟩
  rw [←he] at hm
  obtain ⟨k,hk,eqn⟩:=Finset.mem_image.mp hm
  exact ⟨k,Finset.mem_range.mp hk,eqn⟩

theorem padded_labels (S : List ParseTree) (C : List Bool) (u v : Label) (c i w : ℕ)
    (hne : u≠v) (hz : Label.marker i∉labels S) :
    labels (paddedNodes S C i w u c v)=(pad (labels S) C u c v (.marker i)).1 := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  let W:=(pad (labels S) C u c v (.marker i)).1
  have hr : StrictMono r := rho_strict ..
  have lh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have lw : W.length=r S.length := by simpa [labels,r,W] using (pad_sizes (labels S) C u v (.marker i) c hne).1
  change labels H=W
  apply List.ext_getElem (by simp [labels,lh,lw])
  intro j hj hy
  have hj' : j< H.length := by simpa [labels] using hj
  by_cases hit : ∃ k< S.length, r k=j
  · obtain ⟨k,hk,rfl⟩:=hit
    have hsym:=copied_symbol (labels S) C u v (.marker i) c k hne (by simpa [labels] using hk)
    have htree:=expand_eq S r (.padding i w) hr hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at htree
    change W.getD (r k) (.marker i)=(labels S).getD k (.marker i) at hsym
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk,
      Option.getD_some] at htree
    simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy,
      List.getElem?_eq_getElem hk,htree] using hsym.symm
  · have other:=expand_other S r (.padding i w) j (fun k hk eqn => hit ⟨k,hk,eqn⟩)
    change H.getD j (.padding i w)=.padding i w at other
    have hsym : W.getD j (.marker i)=.marker i := by
      by_contra hn
      obtain ⟨k,hk,he⟩:=pad_support (labels S) C u v (.marker i) c hne hz j hn
      exact hit ⟨k,by simpa [labels] using hk,he⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at other
    simpa [labels,other,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy] using hsym.symm

end ExactPatternStream.SoundProof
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

/- Stage.LeafDeterminesLabel -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem parent_at (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w j : ℕ) (hne : u≠v)
    (hj : j<(padGroup F i w u c v S C).2.2.2.2.1.length) :
    let G:=padGroup F i w u c v S C
    let g:=c+2
    let H:=paddedNodes S C i w u c v
    let groupNodes:=slice H (j*g) ((j+1)*g)
    G.2.2.2.2.1[j].leaves=leavesOf groupNodes ∧
      G.2.2.2.2.1[j].label=
        (let r:=F i u v c (labels groupNodes); Label.node r.1 r.2.1 r.2.2) := by
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let g:=c+2
  let f:=parentNode F i u v c
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  let zs:=slice Z (j*g) ((j+1)*g)
  have hm : zs.map Prod.snd=slice H (j*g) ((j+1)*g) := by simp [zs,slice,←hz]
  have hb : (chunks f Z g)[j]=f zs := by simp [chunks,zs]
  dsimp only
  change (chunks f Z g)[j].leaves=_ ∧ (chunks f Z g)[j].label=_
  rw [hb]
  constructor
  · exact (parent_leaves F i u v c zs).trans (congrArg leavesOf hm)
  · have hl : zs.map (fun x => x.2.label)=labels (slice H (j*g) ((j+1)*g)) := by
      rw [←hm]; simp [labels,List.map_map,Function.comp_def]
    exact congrArg (fun xs => let out:=F i u v c xs; Label.node out.1 out.2.1 out.2.2) hl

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

/- Stage.AnnotationLevels -/
section
namespace ExactPatternStream.AnnotationProof
open SoundProof CompletenessProof

theorem group_follows {σ m : ℕ} (ω : Seeds σ m) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (distinct : u≠v)
    (fresh : Label.marker i ∉ labels S) (ann : Follows (labels S) A) :
    let G:=padGroup (seededF ω) i w u c v S A
    Follows (labels G.2.2.2.2.1) G.2.2.2.2.2.1 := by
  let F:=seededF ω
  let G:=padGroup F i w u c v S A
  let Z:=payload S A i w u c v
  let g:=c+2
  let H:=paddedNodes S A i w u c v
  let D:=pad (labels S) A u c v (.marker i)
  have ph : labels H=D.1 := padded_labels S A u v c i w distinct fresh
  change Follows (labels G.2.2.2.2.1) G.2.2.2.2.2.1
  intro x hx fit
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
  have jq : j< G.2.2.2.2.1.length := by simpa [labels] using fit
  have q : j< Z.length/g := by
    change j<(chunks _ Z g).length at jq
    simpa only [chunks,List.length_map,List.length_range] using jq
  have size : Z.length=D.1.length := by
    rw [←ph,show (labels H).length=H.length by simp [labels]]
    exact (payload_spec S A i w u c v distinct).2.1
  have full : j*g+g≤ D.1.length := by
    rw [←size,←Nat.succ_mul]
    exact (Nat.mul_le_mul_right g q).trans (Nat.div_mul_le_self Z.length g)
  have pos := (parent_at F S A u v c i w j distinct jq).2
  let N:=slice H (j*g) ((j+1)*g)
  have lab : labels N=slice D.1 (j*g) (j*g+g) := by
    simp [N,slice,←ph,labels,Nat.succ_mul]
  change (groupedBits D.2 (Z.length/g) g).getD (j+1) false =
    alphaOf ((labels G.2.2.2.2.1).getD (j+1-1) default)
  have getb : (groupedBits D.2 (Z.length/g) g).getD (j+1) false = D.2.getD ((j+1)*g) false := by
    simp [groupedBits,List.getD_eq_getElem?_getD,show j+1< Z.length/g+1 by omega]
  have getl : (labels G.2.2.2.2.1).getD (j+1-1) default=G.2.2.2.2.1[j].label := by
    simp [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jq]
  rw [getb,getl,pos]
  change D.2.getD ((j+1)*g) false=alphaGroup i u v c (labels N)
  rw [lab,Nat.succ_mul]
  exact pad_block _ _ u v i c (j*g) distinct ann fresh (dvd_mul_left _ _) full

private theorem lemma92AnnotationLevels_root_annotations (F : GroupHash) (P T : List ℕ) :
    let L:=lvl (build F P T) 0
    Follows (labels L.P) L.AP ∧ Follows (labels L.T) L.AT := by
  let P0:=ParseTree.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true)
  let T0:=T.map (fun a => ParseTree.base (.sym a) true)
  let L:=lvl (build F P T) 0
  have core : Core L 1 P0 T0 (false::List.replicate (P.length+1) true)
      (List.replicate (T.length+1) true) [] [] := by
    unfold L build
    rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl
  change Follows (labels L.P) L.AP ∧ Follows (labels L.T) L.AT
  rw [core.pat,core.pbits,core.txt,core.tbits]
  constructor
  · intro x pos fit
    cases x with
    | zero => omega
    | succ j =>
      have hb : j< P.length+1 := by simpa [P0,labels] using fit
      cases j with
      | zero => simp [P0,labels,ParseTree.label,alphaOf,List.getD]
      | succ j =>
        simp [P0,labels,ParseTree.label,List.getD_eq_getElem?_getD,hb,alphaOf]
  · intro x pos fit
    have hb : x≤ T.length := by simpa [T0,labels] using fit
    simp [T0,labels,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show x-1< T.length by omega),
      show x< T.length+1 by omega,alphaOf]

theorem level_follows {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) :
    let B:=seededBuild P T ω
    ∀ i ≤ topIndex B, Follows (labels (lvl B i).P) (lvl B i).AP ∧ Follows (labels (lvl B i).T) (lvl B i).AT := by
  let B:=seededBuild P T ω
  dsimp only
  intro i
  induction i with
  | zero => intro _; exact lemma92AnnotationLevels_root_annotations (seededF ω) (rawStr P) (rawStr T)
  | succ i ih =>
    intro fit
    change i+1≤ topIndex B at fit
    have hi : i< topIndex B := by omega
    let L:=lvl B i
    let D:=lvl B (i+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) i hi
    change Adjacent (seededF ω) L D at adj
    have sh:=reachable_shape (seededF ω) (rawStr P) (rawStr T) i hi.le
    obtain ⟨pa,ta⟩:=ih hi.le
    change Follows (labels D.P) D.AP ∧ Follows (labels D.T) D.AT
    rw [adj.next.pat,adj.next.pbits,adj.next.txt,adj.next.tbits]
    exact ⟨group_follows ω L.P L.AP L.u L.v L.c L.i L.w adj.distinct (sh.1.noMarkers _) pa,
      group_follows ω L.T L.AT L.u L.v L.c L.i L.w adj.distinct (sh.2.noMarkers _) ta⟩

end ExactPatternStream.AnnotationProof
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

/- Stage.PackedFieldReadFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldReadFrame_get_field_straight (I : Instr) (h : I∈getFieldCode) :
    FallThrough I := by
  simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

private theorem lemma92PackedFieldReadFrame_get_field_local_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run getFieldCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧ d.written⊆c.written∪getFieldCells := by
  have once (z : Config w) :
      let d := step getFieldCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
    cases f : getFieldCode[z.pc]? with
    | none => simp [step,f,Finset.subset_union_left]
    | some I =>
      have found := List.mem_of_getElem? f
      simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at found
      have changeReg (r : ℕ) (v : BitVec w) (dst : r∈getFieldCells) :
          let d := z.assign r v
          d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
          (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
        refine ⟨rfl,rfl,rfl,?_,?_⟩
        · intro a away
          have ne : a≠r := fun h=> away (h.symm ▸ dst)
          exact Function.update_of_ne ne _ _
        · change insert r z.written⊆z.written∪getFieldCells
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ dst,Finset.subset_union_left⟩
      rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 6 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 8 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl,Finset.subset_union_left⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,keep,writes⟩ := once (run getFieldCode ω c t)
    refine ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(keep a ha).trans (ih.2.2.2.1 a ha),?_⟩
    exact writes.trans (Finset.union_subset ih.2.2.2.2 Finset.subset_union_right)

theorem inline_packed_field_read {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j < 16,Q[entry+j]?=getFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0 < w) (hq : q ≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1 < 2^w) :
    let d := run Q ω c 16
    d.pc=entry+16 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,(d.mem 7).getLsbD j = if j < q then readBit c.mem base (i+j) else false) ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧
    ∀ t ≤ 16,(run Q ω c t).written⊆c.written∪getFieldCells := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=getFieldCode)
    code lemma92PackedFieldReadFrame_get_field_straight z rfl 16 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,keeps,writes⟩ := lemma92PackedFieldReadFrame_get_field_local_frame ω z 16
  have bits (j : ℕ) := packed_field_read hw hq ω z rfl index width area field safe cap j
  generalize state : run getFieldCode ω z 16 = d at loc halt input output coin keeps writes bits
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
end

/- Stage.CounterSlots -/
section
namespace ExactPatternStream.CounterProof

theorem decode_cell {k N : ℕ} (x : Cell k N) : decodeDigit k (cellDigit x)=unpack x := by
  obtain ⟨m,e⟩:=x
  simp [cellDigit,decodeDigit,unpack,Nat.add_mul_div_left,Nat.mod_eq_of_lt m.isLt,
    Nat.div_eq_of_lt m.isLt]

theorem digit_bounded {k N : ℕ} (x : Cell k N) : cellDigit x<2^slotBits k N := by
  let b:=2^(k+1)
  let h:=Nat.clog 2 (Nat.log 2 N+1)
  have cap : Nat.log 2 N+1≤2^h := Nat.le_pow_clog (by decide) _
  have e : x.2.val+1≤2^h := (Nat.succ_le_of_lt x.2.isLt).trans cap
  have m : x.1.val< b := x.1.isLt
  have large:=Nat.mul_le_mul_left b e
  rw [Nat.mul_succ] at large
  have factor : 2^slotBits k N=2*(b*2^h) := by
    change 2^(k+2+h)=_; rw [pow_add,pow_succ]; dsimp [b]; ring
  rw [factor]; change 1+(x.1.val+b*x.2.val)< _
  have : 0< b*2^h := by dsimp [b]; positivity
  omega

theorem slots_init {k N : ℕ} (d : Cell k N) (t : ℕ) :
    slotsOf t (pipeInit d t)=(List.replicate t 0,cellDigit d) := by
  induction t <;> simp_all [slotsOf,pipeInit,List.replicate_succ]

theorem push_slots_correct {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) (x : Cell k N) :
    pushSlots k N (slotsOf t s).1 (slotsOf t s).2 (cellDigit x)=
      slotsOf t (pipeStep (cellMerge k N) t s x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨new,q⟩:=s
    cases new with
    | none => rfl
    | some y =>
      have pos : cellDigit y≠0 := by simp [cellDigit]
      have merge : mergeDigit k N (cellDigit y) (cellDigit x)=cellDigit (cellMerge k N y x) := by
        simp [mergeDigit,decode_cell,cellMerge]
      simp [slotsOf,pushSlots,pos,pipeStep,merge,ih]

theorem slots_fold (k N t : ℕ) (xs : List (ℕ×ℕ)) (s : Pipe (Cell k N) t) :
    xs.foldl (slotsRead k N) (slotsOf t s)=
      slotsOf t ((xs.map (pack k N)).foldl (pipeStep (cellMerge k N) t) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons z zs ih => simp [slotsRead,push_slots_correct,ih]

end ExactPatternStream.CounterProof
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

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_dispatch_cells {w base origin d q i : ℕ} (level : i≤ d) :
    jobSearchCells ∪ insert 16 (putFieldCells base (origin+i*(4*q+2)) w) ⊆
      jobKernelCells w base origin d q := by
  have lo : origin/w≤(origin+i*(4*q+2))/w := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hi : (origin+i*(4*q+2))/w≤(origin+d*(4*q+2))/w :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ level) _)
  intro j hj
  change j∈Finset.range 38 ∪ Finset.Icc _ _
  simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hj
  rcases hj with small|rfl|small|rfl|rfl
  · exact Finset.mem_union_left _ ((by decide : jobSearchCells⊆Finset.range 38) small)
  · exact Finset.mem_union_left _ (by decide)
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

theorem job_kernel_bits {w base origin d q : ℕ} (hw : 0< w) :
    (jobKernelCells w base origin d q).card*w≤ d*(4*q+2)+41*w := by
  let last:=origin+d*(4*q+2)
  have cells:=Finset.card_union_le (Finset.range 38) (Finset.Icc (base+origin/w) (base+last/w+1))
  change (jobKernelCells w base origin d q).card≤ _ at cells
  rw [Finset.card_range,Nat.card_Icc] at cells
  have carry : last/w≤ origin/w+d*(4*q+2)/w+1 := by
    rw [show last=origin+d*(4*q+2) from rfl,Nat.add_div hw]
    split <;> omega
  have ordered : origin/w≤ last/w := Nat.div_le_div_right (Nat.le_add_right _ _)
  have nonneg : 0≤ d*(4*q+2)/w := Nat.zero_le _
  have count : (jobKernelCells w base origin d q).card≤ d*(4*q+2)/w+41 := by omega
  have price:=Nat.mul_le_mul_right w count
  rw [Nat.add_mul] at price
  have payload:=Nat.div_mul_le_self (d*(4*q+2)) w
  omega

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

theorem projection_push_space {w base jobs frames d q : ℕ} {c z : Config w} (hw : 0< w)
    (used : z.written⊆c.written∪(jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q)) :
    spaceBits w z≤ spaceBits w c+2*(d*(4*q+2))+82*w := by
  let a:=jobKernelCells w base jobs d q
  let b:=jobKernelCells w base frames d q
  have count : z.written.card≤ c.written.card+(a.card+b.card) :=
    (Finset.card_le_card used).trans ((Finset.card_union_le c.written (a∪b)).trans
      (Nat.add_le_add_left (Finset.card_union_le a b) _))
  have charge:=Nat.mul_le_mul_right w count
  repeat rw [Nat.add_mul] at charge
  have j:=job_kernel_bits (base:=base) (origin:=jobs) (d:=d) (q:=q) hw
  have f:=job_kernel_bits (base:=base) (origin:=frames) (d:=d) (q:=q) hw
  change a.card*w≤ _ at j
  change b.card*w≤ _ at f
  unfold spaceBits
  rw [Nat.mul_comm w z.written.card,Nat.mul_comm w c.written.card]
  omega

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem ProjectionJobHeap.of_saved {w d q base jobs frames p : ℕ} {s : ProjectionJobs ProjectionWords}
    {c e : Config w} (old : ProjectionJobHeap c d q base jobs frames p s)
    (regs : ∀ j, j < 38 → j ≠ 16 → e.mem j=c.mem j)
    (heap : ∀ j,readBit e.mem base j=readBit c.mem base j) :
    ProjectionJobHeap e d q base jobs frames p s := by
  have n (j : ℕ) (small : j < 38) (away : j ≠ 16) := congrArg BitVec.toNat (regs j small away)
  have r:=old.regs
  exact ⟨⟨(n 12 (by decide) (by decide)).trans r.shift,(n 17 (by decide) (by decide)).trans r.depth,
    (n 21 (by decide) (by decide)).trans r.word,(n 22 (by decide) (by decide)).trans r.area,
    (n 23 (by decide) (by decide)).trans r.stride,(n 30 (by decide) (by decide)).trans r.originAt,
    (n 31 (by decide) (by decide)).trans r.framesAt,(n 32 (by decide) (by decide)).trans r.modulus⟩,
    fun i f member j hj=>(heap _).trans (old.frameBank i f member j hj),
    fun j hj=>(heap _).trans (old.jobBank j hj),(n 36 (by decide) (by decide)).trans old.first,
    (n 37 (by decide) (by decide)).trans old.second,old.length,old.fits,old.invariant⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPush -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem caller_outside_projection {w base jobs frames d q j : ℕ} (low : 38 ≤ j) (high : j < base) :
    j ∉ jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q := by
  have away (pos : ℕ) : j ∉ jobKernelCells w base pos d q := by
    rw [jobKernelCells,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    have ge:=Nat.le_add_right base (pos/w)
    omega
  exact fun m=>(Finset.mem_union.mp m).elim (away jobs) (away frames)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSavedDigits -/
section
namespace ExactPatternStream.HashProof
open DynBrooks CounterProof

private theorem lemma92ProjectionSavedDigits_low_join_lt {n d a b : Nat} (lo : a < n) (hi : b < d) : a+n*b < n*d := by
  have h:=Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at h
  omega

theorem saved_field_bounds {q : Nat} {s : ProjectionParserWords} (first : s.2.2.1 < 2^q)
    (second : s.2.2.2 < 2^q) (count : s.1.1 < q-1) (value : s.1.2 < 2^s.1.1) :
    s.1.1 < 2^q ∧ s.1.2 < 2^q ∧ projectionSavedWord q s < 2^(4*q) := by
  have small : s.1.1 < 2^q := (show s.1.1 ≤ q by omega).trans_lt Nat.lt_two_pow_self
  have val := value.trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show s.1.1 ≤ q by omega))
  have all:=lemma92ProjectionSavedDigits_low_join_lt first (lemma92ProjectionSavedDigits_low_join_lt second (lemma92ProjectionSavedDigits_low_join_lt small val))
  have exp : 2^(4*q)=(2^q)*((2^q)*((2^q)*(2^q))) := by
    rw [show 4*q=q+(q+(q+q)) by omega]
    simp only [Nat.pow_add]
  exact ⟨small,val,exp ▸ all⟩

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

private theorem lemma92ProjectionLabelPause_encode_saved_registers {w q : Nat} (a b cnt val : BitVec w)
    (s : ProjectionParserWords) (first : a.toNat=s.2.2.1) (second : b.toNat=s.2.2.2)
    (count : cnt.toNat=s.1.1) (value : val.toNat=s.1.2)
    (fit : projectionSavedWord q s < 2^w) :
    ((((((val <<< q)+cnt) <<< q)+b) <<< q)+a).toNat=projectionSavedWord q s := by
  let N:=2^q
  let v1:=s.1.1+N*s.1.2
  let v2:=s.2.2.2+N*v1
  have growth (x y : Nat) : x ≤ y+N*x :=
    (Nat.le_mul_of_pos_left x (Nat.two_pow_pos q)).trans (Nat.le_add_left ..)
  have v2Bound : v2 < 2^w := (growth v2 s.2.2.1).trans_lt fit
  have v1Bound : v1 < 2^w := (growth v1 s.2.2.2).trans_lt v2Bound
  have join (u v : BitVec w) (h : v.toNat+N*u.toNat < 2^w) :
      ((u <<< q)+v).toNat=v.toNat+N*u.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change (u.toNat*N%2^w+v.toNat)%2^w=_
    rw [Nat.mul_comm _ N,Nat.mod_eq_of_lt ((Nat.le_add_left ..).trans_lt h),Nat.add_comm,Nat.mod_eq_of_lt h]
  have one : ((val <<< q)+cnt).toNat=v1 := by rw [join _ _ (by rw [count,value]; exact v1Bound),count,value]
  have two : ((((val <<< q)+cnt) <<< q)+b).toNat=v2 := by
    rw [join _ _ (by rw [second,one]; exact v2Bound),second,one]
  rw [join _ _ (by rw [first,two]; exact fit),first,two]
  rfl

theorem pause_projection_label {P : Program} {w d b base jobs frames entry : Nat}
    (site : PauseLabelAt P entry) (ω : Nat→BitVec w) (c : Config w) (pc : c.pc=entry)
    (s : ProjectionParserWords) (old : ProjectionParserAt c d b base jobs frames s)
    (limits : ProjectionLimits w d b base jobs frames) (safe : 58 ≤ base)
    (gap : frames+d*(4*hashQ b+2)+4*hashQ b ≤ jobs)
    (first : s.2.2.1 < 2^hashQ b) (second : s.2.2.2 < 2^hashQ b) :
    let q:=hashQ b
    let offset:=frames+d*(4*q+2)
    let cells:=pauseLabelCells base offset w
    let z:=run P ω c 41
    z.pc=entry+41 ∧ SavedProjectionAt z d b base jobs frames s ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j, j < offset ∨ offset+4*q ≤ j → readBit z.mem base j=readBit c.mem base j) ∧
    (∀ j ∉ cells,z.mem j=c.mem j) ∧ ∀ u ≤ 41,(run P ω c u).written⊆c.written∪cells := by
  intro q offset cells z
  let a:=run P ω c 14
  let e:=run P ω a 26
  let v:=e.assign 12 (e.mem 19)
  obtain ⟨loc,mem,ins,outs,coins,written⟩:=reg_circuit P ω pauseLabelArgs c (by rw [pc]; exact site.args)
  have atA : a.pc=entry+14 := loc.trans (congrArg (·+14) pc)
  change a.mem=regEval pauseLabelArgs c.mem at mem
  have wide : 4*q+2 ≤ w := limits.wide
  have qq : 2 ≤ q := by dsimp [q,hashQ]; have:=limits.ordinary; omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have two : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by have:=Nat.lt_two_pow_self (n:=w); omega)]
  have r : JobLoopRegs c d q base jobs frames (hashPrime b) := old.heap.regs
  have endFit : offset < 2^w := limits.endFrames
  have off : (c.mem 31+c.mem 17*c.mem 23).toNat=offset := by
    have mulFit : d*(4*q+2) < 2^w := (Nat.le_add_left _ frames).trans_lt endFit
    rw [BitVec.toNat_add,BitVec.toNat_mul,r.depth,r.stride,r.framesAt,Nat.mod_eq_of_lt mulFit,Nat.mod_eq_of_lt endFit]
  have width : (c.mem 23-(1+1)).toNat=4*q := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,two,r.stride]; omega),r.stride,two]; omega
  have bounds:=saved_field_bounds first second old.countBound old.valueBound
  have code:=lemma92ProjectionLabelPause_encode_saved_registers (c.mem 36) (c.mem 37) (c.mem 50) (c.mem 51) s
    old.heap.first old.heap.second old.count old.value (bounds.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 4*q ≤ w)))
  have abi : (a.mem 1).toNat=offset ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=4*q ∧
      a.mem 19=c.mem 12 ∧ (a.mem 15).toNat=projectionSavedWord q s := by
    rw [mem]
    simpa [pauseLabelArgs,regEval,Assignment.apply,RegOp.eval,r.shift] using
      And.intro off (And.intro r.word (And.intro r.area (And.intro width (And.intro (rfl : c.mem 12=c.mem 12) code))))
  obtain ⟨ePc,inE,outE,coinE,field,keepE,usedE⟩:=inline_packed_field_store site.store ω a atA
    (by omega) (by omega : 4*q ≤ w) abi.1 abi.2.1 abi.2.2.1 abi.2.2.2.1 (by omega) limits.frameCap
  have locE : e.pc=entry+40 := ePc
  have ran : z=v := by
    change run P ω c ((14+26)+1)=_
    rw [run_succ,run_add P ω c 14 26]; change step P ω e=_
    rw [step,locE,site.restore]
    simp [v]
  have highA (j) (h : j∉regCells pauseLabelArgs) : a.mem j=c.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ h
  have atHeap : regCells pauseLabelArgs ⊆ Finset.range 20 := by decide
  have bitA (j : Nat) : readBit a.mem base j=readBit c.mem base j := by
    have far:=safe.trans (Nat.le_add_right base (j/w))
    unfold readBit; rw [highA]
    exact fun h=> Nat.not_lt_of_ge (show 20 ≤ base+j/w by omega) (Finset.mem_range.mp (atHeap h))
  have keptV (j : Nat) (h : j ≠ 12) : v.mem j=e.mem j := Function.update_of_ne h _ _
  have exactBits (j : Nat) : readBit v.mem base j=if offset ≤ j ∧ j < offset+4*q then
      (projectionSavedWord q s).testBit (j-offset) else readBit c.mem base j := by
    have eq : readBit v.mem base j=readBit e.mem base j := by
      have far:=safe.trans (Nat.le_add_right base (j/w))
      unfold readBit; rw [keptV]; omega
    rw [eq,field]
    split
    · exact congrArg (fun n:Nat=> n.testBit (j-offset)) abi.2.2.2.2.2
    · exact bitA j
  have away (j : Nat) (h : j < offset ∨ offset+4*q ≤ j) : readBit v.mem base j=readBit c.mem base j := by
    rw [exactBits,if_neg (by omega)]
  have wrd (j : Nat) (h : j∉cells) : v.mem j=c.mem j := by
    simp only [cells,pauseLabelCells,Finset.mem_insert,Finset.mem_union,not_or] at h
    exact (keptV j h.1).trans ((keepE j h.2.2).trans (highA j h.2.1))
  have free (j : Nat) (low : 16 ≤ j) (high : j < base) : j∉putFieldCells base offset w := by
    have ge := Nat.le_add_right base (offset/w)
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have saved (j : Nat) (lo : 16 ≤ j) (hi : j < base) (untouched : j∉regCells pauseLabelArgs) :=
    congrArg BitVec.toNat ((keptV j (by omega)).trans ((keepE j (free j lo hi)).trans (highA j untouched)))
  have restored : (v.mem 12).toNat=q := by
    change (Function.update e.mem 12 (e.mem 19) 12).toNat=_
    rw [Function.update_self,keepE 19 (free _ (by decide) (by omega)),abi.2.2.2.2.1,r.shift]
  have regV : JobLoopRegs v d q base jobs frames (hashPrime b) :=
    ⟨restored,(saved 17 (by decide) (by omega) (by decide)).trans r.depth,
     (saved 21 (by decide) (by omega) (by decide)).trans r.word,(saved 22 (by decide) (by omega) (by decide)).trans r.area,
     (saved 23 (by decide) (by omega) (by decide)).trans r.stride,(saved 30 (by decide) (by omega) (by decide)).trans r.originAt,
     (saved 31 (by decide) (by omega) (by decide)).trans r.framesAt,(saved 32 (by decide) (by omega) (by decide)).trans r.modulus⟩
  have im : SavedProjectionAt v d b base jobs frames s := by
    refine ⟨regV,?_,?_,old.heap.length,old.heap.fits,first,second,old.countBound,old.valueBound,?_,trivial⟩
    · intro idx f found j bound
      apply Eq.trans _ (old.heap.frameBank idx f found j bound)
      apply away
      left
      have index := (List.getElem?_eq_some_iff.mp found).1.trans_le old.heap.length.le
      have lim:=Nat.mul_le_mul_right (4*q+2) index
      rw [Nat.succ_mul] at lim
      change j < 4*q+2 at bound
      change frames+idx*(4*q+2)+j < frames+d*(4*q+2)
      omega
    · intro j hj
      exact (away _ (Or.inr (gap.trans (Nat.le_add_right ..)))).trans (old.heap.jobBank j hj)
    · intro j hj
      change j < 4*q at hj
      change readBit v.mem base (offset+j)=(projectionSavedWord q s).testBit j
      rw [exactBits,if_pos (by omega),Nat.add_sub_cancel_left]
  have earlier : a.written⊆c.written∪cells := by
    change (run P ω c pauseLabelArgs.length).written⊆_
    rw [written]
    exact Finset.union_subset_union_right (Finset.subset_union_left.trans (Finset.subset_insert ..))
  have finish:= (usedE 26 le_rfl).trans (Finset.union_subset earlier
    ((Finset.subset_union_right.trans (Finset.subset_insert ..)).trans (Finset.subset_union_right (s₁:=c.written) (s₂:=cells))))
  have allocated : v.written⊆c.written∪cells := Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),finish⟩
  rw [ran]
  exact ⟨congrArg (·+1) locE,im,inE.trans ins,outE.trans outs,coinE.trans coins,away,wrd,
    fun u hu=>(run_written_mono P ω c hu).trans (show z.written⊆_ by rw [ran]; exact allocated)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_seed_pair_fits {q : ℕ} (z : ℕ×ℕ) (fst : z.1<2^q) (snd : z.2<2^q) :
    projectionSeedPair q z<2^(2*q) := by
  rw [projectionSeedPair,Nat.two_mul,Nat.pow_add]
  have upper := Nat.mul_le_mul_left (2^q) (show z.2+1≤2^q by omega)
  rw [Nat.mul_add,Nat.mul_one] at upper
  omega

theorem projection_seed_pair_bits {w d q base origin : ℕ} {c : Config w} (row : Fin d→ℕ×ℕ)
    (image : ProjectionSeedsAt c base origin q row) (r : Fin d) (fst : (row r).1<2^q)
    (j : ℕ) (bit : j<2*q) :
    readBit c.mem base (origin+q*(2*r.val)+j)=(projectionSeedPair q (row r)).testBit j := by
  rw [Nat.add_assoc,projectionSeedPair,Nat.testBit_two_pow_mul_add _ fst]
  by_cases lo : j< q
  · have room := counter_seed_position (D:=d) r false lo
    simp only [Bool.toNat_false,Nat.add_zero] at room
    rw [image _ room,if_pos lo]
    simpa using counter_seed_coordinate row r false lo
  · have upper : j-q< q := by omega
    have pos : q*(2*r.val+1)+(j-q)=q*(2*r.val)+j := by rw [Nat.mul_add,Nat.mul_one]; omega
    have room := counter_seed_position (D:=d) r true upper
    simp only [Bool.toNat_true,pos] at room
    rw [image _ room,←pos,if_neg lo]
    simpa using counter_seed_coordinate row r true upper

theorem read_projection_seed {P : Program} {w d q base origin entry : ℕ} (row : Fin d→ℕ×ℕ)
    (r : Fin d) (fst : (row r).1<2^q) (snd : (row r).2<2^q)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (site : ∀ j<16,P[entry+j]?=getFieldCode[j]?)
    (image : ProjectionSeedsAt c base origin q row) (hw : 0< w) (wide : 2*q≤ w)
    (offset : (c.mem 1).toNat=origin+q*(2*r.val)) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=2*q)
    (safe : 11≤ base) (addr : base+(origin+q*(2*r.val))/w+1<2^w) :
    let z:=run P ω c 16
    z.pc=entry+16 ∧ (z.mem 7).toNat=projectionSeedPair q (row r) ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j∉getFieldCells,z.mem j=c.mem j) ∧
    ∀ u≤16,(run P ω c u).written⊆c.written∪getFieldCells := by
  obtain ⟨loc,ins,outs,coins,read,keep,writes⟩:=inline_packed_field_read site ω c pc hw wide offset word area field safe addr
  have slots : SlotsAt c.mem base (origin+q*(2*r.val)) (2*q) [projectionSeedPair q (row r)] :=
    ⟨projection_seed_pair_bits row image r fst,trivial⟩
  have fit:=projection_seed_pair_fits (row r) fst snd
  have eq:=slot_read_exact [] slots fit _ read
  have val : ((run P ω c 16).mem 7).toNat=projectionSeedPair q (row r) := by
    rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fit.trans_le (Nat.pow_le_pow_right (by decide) wide))]
  exact ⟨loc,val,ins,outs,coins,keep,writes⟩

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

theorem initial_projection_bits (q : ℕ) (z : ℕ×ℕ) :
    packedFrameValue q (initialProjectionFrame z)=projectionSeedPair q z*2^(2*q+2) := by
  simp only [packedFrameValue,initialProjectionFrame,frameDigits,projectionSeedPair,Nat.zero_add,Nat.two_mul q,Nat.pow_add]
  rw [show 2^2=4 from rfl]
  ac_rfl

theorem initialize_projection_slot {P : Program} {w d q base seedOrigin frameOrigin entry : ℕ}
    (site : SeedSlotAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (row : Fin d→ℕ×ℕ) (r : Fin d) (image : ProjectionSeedsAt c base seedOrigin q row)
    (fst : (row r).1<2^q) (snd : (row r).2<2^q) (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base)
    (readPos : (c.mem 18).toNat=seedOrigin+q*(2*r.val)) (writePos : (c.mem 19).toNat=frameOrigin+r.val*(4*q+2))
    (shift : (c.mem 12).toNat=q) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (stride : (c.mem 23).toNat=4*q+2) (srcCap : base+(seedOrigin+q*(2*r.val))/w+1<2^w)
    (dstCap : base+(frameOrigin+r.val*(4*q+2))/w+1<2^w) :
    let off:=frameOrigin+r.val*(4*q+2)
    let e:=run P ω c 54
    e.pc=entry+54 ∧
    (∀ j,readBit e.mem base j=if off≤ j ∧ j< off+(4*q+2) then
      (packedFrameValue q (initialProjectionFrame (row r))).testBit (j-off) else readBit c.mem base j) ∧
    e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
    (∀ j,16≤ j → j< base → e.mem j=c.mem j) ∧
    ∀ t≤54,(run P ω c t).written⊆c.written∪putFieldCells base off w := by
  intro off e
  let a:=run P ω c 4
  obtain ⟨pcA,memA,inA,outA,coinA,wrA⟩:=reg_circuit P ω seedLoadArgs c (by rw [pc]; exact site.args)
  change a.mem=regEval seedLoadArgs c.mem at memA
  have aPc : a.pc=entry+4 := pcA.trans (congrArg (·+4) pc)
  have double : q+q<2^w := by
    have bound:= (c.mem 23).isLt; rw [stride] at bound; omega
  have index : (a.mem 1).toNat=seedOrigin+q*(2*r.val) ∧ (a.mem 2).toNat=w ∧
      (a.mem 3).toNat=base ∧ (a.mem 4).toNat=2*q := by
    rw [memA]; simp [seedLoadArgs,regEval,Assignment.apply,RegOp.eval,readPos,word,area,
      BitVec.toNat_add,shift,Nat.mod_eq_of_lt double,Nat.two_mul]
  have saveA (j : ℕ) (h : 4< j) : a.mem j=c.mem j := by
    rw [memA]; apply regEval_preserves
    change j∉({1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have old : ProjectionSeedsAt a base seedOrigin q row := by
    intro j h
    apply Eq.trans _ (image j h); unfold readBit
    rw [saveA _ ((show 4< base by omega).trans_le (Nat.le_add_right _ _))]
  let b:=run P ω a 16
  obtain ⟨pcB,seed,inB,outB,coinB,keepB,wrB⟩:=read_projection_seed row r fst snd ω a aPc site.read old
    (by omega) (by omega) index.1 index.2.1 index.2.2.1 index.2.2.2 (by omega) srcCap
  have saveB (j : ℕ) (h : 10< j) : b.mem j=c.mem j :=
    (keepB j (by simp only [getFieldCells,Finset.mem_insert,Finset.mem_singleton,not_or]; omega)).trans (saveA j (by omega))
  have num (j : ℕ) (h : 10< j) := congrArg BitVec.toNat (saveB j h)
  have b4 : (b.mem 4).toNat=2*q := (congrArg BitVec.toNat (keepB 4 (by decide))).trans index.2.2.2
  let z:=run P ω b 8
  obtain ⟨pcZ,memZ,inZ,outZ,coinZ,wrZ⟩:=reg_circuit P ω seedStoreArgs b (by rw [show b.pc=entry+20 from pcB]; exact site.setup)
  change z.mem=regEval seedStoreArgs b.mem at memZ
  have zp : z.pc=entry+28 := pcZ.trans (congrArg (·+8) (show b.pc=entry+20 from pcB))
  have positive : 0<2^q := Nat.pow_pos (by decide)
  have size := (frame_digits_fit q 0 0 0 (row r).1 (row r).2 (by decide) positive positive fst snd).trans_le
    (Nat.pow_le_pow_right (by decide) wide)
  have valFit : projectionSeedPair q (row r)*2^(2*q+2)<2^w := by
    rw [←initial_projection_bits]; exact size
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have bound : 2*q+2<2^w := by have h:=(c.mem 23).isLt; rw [stride] at h; omega
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1<2^w by omega)]
  have amount : (b.mem 4+((1:BitVec w)+1)).toNat=2*q+2 := by rw [BitVec.toNat_add,b4,two,Nat.mod_eq_of_lt bound]
  have digit : (b.mem 7 <<< (b.mem 4+((1:BitVec w)+1)).toNat).toNat=packedFrameValue q (initialProjectionFrame (row r)) := by
    rw [BitVec.toNat_shiftLeft,amount,show (b.mem 7).toNat=projectionSeedPair q (row r) from seed,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt valFit,initial_projection_bits]
  have args : (z.mem 15).toNat=packedFrameValue q (initialProjectionFrame (row r)) ∧
      (z.mem 1).toNat=off ∧ (z.mem 2).toNat=w ∧ (z.mem 3).toNat=base ∧ (z.mem 4).toNat=4*q+2 := by
    rw [memZ]; refine ⟨digit,?_,?_,?_,?_⟩ <;> simp only [seedStoreArgs,regEval,List.foldl_cons,List.foldl_nil,
      Assignment.apply,RegOp.eval,Function.update,ite_true,ite_false,dite_true,dite_false,Nat.reduceEqDiff,BitVec.or_self]
    · exact (num 19 (by decide)).trans writePos
    · exact (num 21 (by decide)).trans word
    · exact (num 22 (by decide)).trans area
    · exact (num 23 (by decide)).trans stride
  have saveZ (j : ℕ) (h : 15< j) : z.mem j=c.mem j := by
    apply Eq.trans _ (saveB j (by omega)); rw [memZ]; apply regEval_preserves
    change j∉({10,11,14,15,1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨loc,ins,outs,coins,bits,keep,used⟩:=inline_packed_field_store site.store ω z zp (by omega) wide
    args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 (by omega) dstCap
  have finish : e=run P ω z 26 := by change run P ω c (((4+16)+8)+26)=_; rw [run_add,run_add,run_add]
  let bank:=putFieldCells base off w
  have low : Finset.range 16⊆bank := Finset.subset_union_left
  have uA : a.written⊆c.written∪bank := by
    change (run P ω c seedLoadArgs.length).written⊆_; rw [wrA]
    exact Finset.union_subset_union_right ((by decide : regCells seedLoadArgs⊆Finset.range 16).trans low)
  have uB := (wrB 16 le_rfl).trans (Finset.union_subset uA
    (((by decide : getFieldCells⊆Finset.range 16).trans low).trans Finset.subset_union_right))
  have uZ : z.written⊆c.written∪bank := by
    change (run P ω b seedStoreArgs.length).written⊆_; rw [wrZ]
    exact Finset.union_subset uB (((by decide : regCells seedStoreArgs⊆Finset.range 16).trans low).trans Finset.subset_union_right)
  have allUsed := (used 26 le_rfl).trans (Finset.union_subset uZ Finset.subset_union_right)
  rw [finish]
  refine ⟨loc,?_,ins.trans (inZ.trans (inB.trans inA)),outs.trans (outZ.trans (outB.trans outA)),
    coins.trans (coinZ.trans (coinB.trans coinA)),?_,?_⟩
  · intro j
    rw [bits]; split
    · change (z.mem 15).toNat.testBit _=_; rw [args.1]
    · unfold readBit; rw [saveZ _ ((show 15< base by omega).trans_le (Nat.le_add_right _ _))]
  · intro j lo hi
    apply (keep j ?_).trans (saveZ j (by omega))
    have g:=hi.trans_le (Nat.le_add_right base (off/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range,not_or]; omega
  · intro t ht
    exact (run_written_mono P ω c ht).trans (by change e.written⊆_; rw [finish]; exact allUsed)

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

theorem SeedInitRegs.transport {w d q base seeds frames jobs p i : ℕ} {c e : Config w}
    (r : SeedInitRegs c d q base seeds frames jobs p i) (safe : 38≤ base)
    (keep : ∀ j,16≤ j → j< base → e.mem j=c.mem j) : SeedInitRegs e d q base seeds frames jobs p i := by
  have num (j : ℕ) (lo : 16≤ j) (hi : j< base) := congrArg BitVec.toNat (keep j lo hi)
  exact ⟨(num 17 (by decide) (by omega)).trans r.depth,(num 18 (by decide) (by omega)).trans r.seedOffset,
    (num 19 (by decide) (by omega)).trans r.frameOffset,(num 20 (by decide) (by omega)).trans r.jobOffset,
    (num 21 (by decide) (by omega)).trans r.word,(num 22 (by decide) (by omega)).trans r.area,
    (num 23 (by decide) (by omega)).trans r.stride,(num 30 (by decide) (by omega)).trans r.jobBase,
    (num 31 (by decide) (by omega)).trans r.frameBase,(num 32 (by decide) (by omega)).trans r.modulus,
    (num 33 (by decide) (by omega)).trans r.current,(num 36 (by decide) (by omega)).trans r.zeroFst,
    (num 37 (by decide) (by omega)).trans r.zeroSnd⟩

theorem begin_projection_seed {P : Program} {w d q base seeds frames jobs p entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (args : JobLoopRegs c d q base jobs frames p) (seedBase : (c.mem 24).toNat=seeds) :
    let z:=run P ω c 6
    z.pc=entry+6 ∧ SeedInitRegs z d q base seeds frames jobs p 0 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
    (∀ j,38≤ j → z.mem j=c.mem j) ∧ z.written⊆c.written∪Finset.range 38 := by
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω seedBeginOps c (by rw [pc]; exact site.beginOps)
  let z:=run P ω c 6
  change z.mem=regEval seedBeginOps c.mem at mem
  have keep (j : ℕ) (outside : j∉regCells seedBeginOps) : z.mem j=c.mem j := by rw [mem]; exact regEval_preserves _ _ _ outside
  have num (j : ℕ) (out : j∉regCells seedBeginOps) := congrArg BitVec.toNat (keep j out)
  refine ⟨loc.trans (congrArg (·+6) pc),?_,ins,outs,coins,fun j hj=> keep j (fun h=> Nat.not_lt_of_ge hj
    (Finset.mem_range.mp ((by decide : regCells seedBeginOps⊆Finset.range 38) h))),?_⟩
  · refine ⟨(num 17 (by decide)).trans args.depth,?_,?_,?_,(num 21 (by decide)).trans args.word,
      (num 22 (by decide)).trans args.area,(num 23 (by decide)).trans args.stride,(num 30 (by decide)).trans args.originAt,
      (num 31 (by decide)).trans args.framesAt,(num 32 (by decide)).trans args.modulus,?_,?_,?_⟩ <;>
      change (z.mem _).toNat=_ <;> rw [mem] <;> simp [seedBeginOps,regEval,Assignment.apply,RegOp.eval,seedBase,args.framesAt,args.originAt]
  · change (run P ω c seedBeginOps.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells seedBeginOps⊆Finset.range 38)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedMoves -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedMoves_stride_shift {w q : ℕ} (v : BitVec w) (atWidth : v.toNat=4*q+2) (hw : 3≤ w) :
    ((1:BitVec w)+1).toNat=2 ∧ (v >>> ((1:BitVec w)+1).toNat).toNat=q := by
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have fit := Nat.pow_le_pow_right (n:=2) (by decide) hw
  have small : 2<2^w := (by decide : 2<2^3).trans_le fit
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt small]
  refine ⟨two,?_⟩
  rw [BitVec.toNat_ushiftRight,two,atWidth,Nat.shiftRight_eq_div_pow]
  change (4*q+2)/4=q
  omega

theorem choose_projection_seed {P : Program} {w d q base seeds frames jobs p i entry body done : ℕ}
    (site : SeedChooseAt P entry body done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (reg : SeedInitRegs c d q base seeds frames jobs p i) (hw : 3≤ w) (live : i≤ d) (dFit : 2*d<2^w) :
    let ticks:=if i< d then 5 else 6
    let z:=run P ω c ticks
    z.pc=(if i< d then body else done) ∧ SeedInitRegs z d q base seeds frames jobs p i ∧ (z.mem 12).toNat=q ∧
    z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ (∀ j,38≤ j → z.mem j=c.mem j) ∧
    z.written⊆c.written∪Finset.range 38 := by
  let a:=run P ω c 4
  obtain ⟨loc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω seedChooseOps c (by rw [pc]; exact site.args)
  change a.mem=regEval seedChooseOps c.mem at mem
  have atA : a.pc=entry+4 := loc.trans (congrArg (·+4) pc)
  have sign : (a.mem 35).msb=decide (i< d) := by
    rw [mem]
    change (c.mem 33-c.mem 17).msb=_
    rw [signed_compare _ _ (by rw [reg.current]; omega) (by rw [reg.depth]; omega),reg.current,reg.depth]
  have qval : (a.mem 12).toNat=q := by
    rw [mem]
    exact (lemma92ProjectionSeedMoves_stride_shift _ reg.stride hw).2
  have keep (j : ℕ) (h : j∉regCells seedChooseOps) : a.mem j=c.mem j := by rw [mem]; exact regEval_preserves _ _ _ h
  have val (j : ℕ) (h : j∉regCells seedChooseOps) := congrArg BitVec.toNat (keep j h)
  have newRegs (dst : ℕ) : SeedInitRegs {a with pc:=dst} d q base seeds frames jobs p i :=
    ⟨(val 17 (by decide)).trans reg.depth,(val 18 (by decide)).trans reg.seedOffset,(val 19 (by decide)).trans reg.frameOffset,
     (val 20 (by decide)).trans reg.jobOffset,(val 21 (by decide)).trans reg.word,(val 22 (by decide)).trans reg.area,
     (val 23 (by decide)).trans reg.stride,(val 30 (by decide)).trans reg.jobBase,(val 31 (by decide)).trans reg.frameBase,
     (val 32 (by decide)).trans reg.modulus,(val 33 (by decide)).trans reg.current,
     (val 36 (by decide)).trans reg.zeroFst,(val 37 (by decide)).trans reg.zeroSnd⟩
  have saveHigh (j : ℕ) (hi : 38≤ j) : a.mem j=c.mem j :=
    keep j (fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp ((by decide : regCells seedChooseOps⊆Finset.range 38) h)))
  have charge : a.written⊆c.written∪Finset.range 38 := by
    change (run P ω c seedChooseOps.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells seedChooseOps⊆Finset.range 38)
  dsimp only
  by_cases h : i< d
  · simp only [if_pos h]
    have eqn : run P ω c 5={a with pc:=body} := by
      change run P ω c (4+1)=_
      rw [run_succ,step,show (run P ω c 4).pc=entry+4 from atA,site.branch]
      change (if (a.mem 35).msb then _ else _) = _
      rw [sign,decide_eq_true h]; rfl
    rw [eqn]; exact ⟨rfl,newRegs _,qval,ins,outs,coins,saveHigh,charge⟩
  · simp only [if_neg h]
    have branch : run P ω c 5={a with pc:=entry+5} := by
      change run P ω c (4+1)=_
      rw [run_succ,step,show (run P ω c 4).pc=entry+4 from atA,site.branch]
      change (if (a.mem 35).msb then _ else _) = _
      rw [sign,decide_eq_false h]; rfl
    have eqn : run P ω c 6={a with pc:=done} := by
      change run P ω c (5+1)=_
      rw [run_succ,branch,step,site.finish]
    rw [eqn]; exact ⟨rfl,newRegs _,qval,ins,outs,coins,saveHigh,charge⟩

theorem advance_projection_seed {P : Program} {w d q base seeds frames jobs p i entry loop : ℕ}
    (site : SeedNextAt P entry loop) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (reg : SeedInitRegs c d q base seeds frames jobs p i) (hw : 3≤ w)
    (ix : i+1<2^w) (seedCap : seeds+q*(2*(i+1))<2^w) (frameCap : frames+(i+1)*(4*q+2)<2^w)
    (jobCap : jobs+(i+1)*(4*q+2)<2^w) :
    let z:=run P ω c 9
    z.pc=loop ∧ SeedInitRegs z d q base seeds frames jobs p (i+1) ∧ z.input=c.input ∧ z.output=c.output ∧
    z.coinPos=c.coinPos ∧ (∀ j,38≤ j → z.mem j=c.mem j) ∧ z.written⊆c.written∪Finset.range 38 := by
  let a:=run P ω c 8
  obtain ⟨pos,mem,ins,outs,coins,writes⟩:=reg_circuit P ω seedNextOps c (by rw [pc]; exact site.args)
  have atA : a.pc=entry+8 := pos.trans (congrArg (·+8) pc)
  have finish : run P ω c 9={a with pc:=loop} := by
    change run P ω c (8+1)=_; rw [run_succ,step,show (run P ω c 8).pc=entry+8 from atA,site.back]
  change a.mem=regEval seedNextOps c.mem at mem
  let delta:=c.mem 23 >>> ((1:BitVec w)+1).toNat
  have qval : delta.toNat=q := (lemma92ProjectionSeedMoves_stride_shift _ reg.stride hw).2
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have dval : (delta+delta).toNat=q+q := by
    rw [BitVec.toNat_add,qval,Nat.mod_eq_of_lt]
    have k:=(c.mem 23).isLt; rw [reg.stride] at k; omega
  have seedStep : seeds+q*(2*(i+1))=seeds+q*(2*i)+(q+q) := by
    rw [Nat.mul_succ 2 i,Nat.mul_add,Nat.mul_two]; omega
  have frameStep (v : ℕ) : v+(i+1)*(4*q+2)=v+i*(4*q+2)+(4*q+2) := by rw [Nat.succ_mul i]; omega
  have srcVal : (c.mem 18+(delta+delta)).toNat=seeds+q*(2*(i+1)) := by
    rw [BitVec.toNat_add,reg.seedOffset,dval,←seedStep,Nat.mod_eq_of_lt seedCap]
  have frVal : (c.mem 19+c.mem 23).toNat=frames+(i+1)*(4*q+2) := by
    rw [BitVec.toNat_add,reg.frameOffset,reg.stride,←frameStep,Nat.mod_eq_of_lt frameCap]
  have jobVal : (c.mem 20+c.mem 23).toNat=jobs+(i+1)*(4*q+2) := by
    rw [BitVec.toNat_add,reg.jobOffset,reg.stride,←frameStep,Nat.mod_eq_of_lt jobCap]
  have ixVal : (c.mem 33+1).toNat=i+1 := by rw [BitVec.toNat_add,reg.current,one,Nat.mod_eq_of_lt ix]
  have keep (j : ℕ) (h : j∉regCells seedNextOps) : a.mem j=c.mem j := by rw [mem]; exact regEval_preserves _ _ _ h
  have val (j : ℕ) (h : j∉regCells seedNextOps) := congrArg BitVec.toNat (keep j h)
  dsimp only; rw [finish]
  refine ⟨rfl,?_,ins,outs,coins,fun j hj=> keep j (fun h=> Nat.not_lt_of_ge hj
    (Finset.mem_range.mp ((by decide : regCells seedNextOps⊆Finset.range 38) h))),?_⟩
  · refine ⟨(val 17 (by decide)).trans reg.depth,?_,?_,?_,(val 21 (by decide)).trans reg.word,
      (val 22 (by decide)).trans reg.area,(val 23 (by decide)).trans reg.stride,(val 30 (by decide)).trans reg.jobBase,
      (val 31 (by decide)).trans reg.frameBase,(val 32 (by decide)).trans reg.modulus,?_,
      (val 36 (by decide)).trans reg.zeroFst,(val 37 (by decide)).trans reg.zeroSnd⟩ <;>
      change (a.mem _).toNat=_ <;> rw [mem]
    · exact srcVal
    · exact frVal
    · exact jobVal
    · exact ixVal
  · change (run P ω c seedNextOps.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells seedNextOps⊆Finset.range 38)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedPrefix -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

private theorem lemma92ProjectionSeedPrefix_separated {a n b m x off len : ℕ} (h : BitRangesApart a n b m)
    (lo : a≤ x) (hi : x< a+n) (start : b≤ off) (stop : off+len≤ b+m) : ¬(off≤ x ∧ x< off+len) := by
  rcases h with h|h <;> omega

private theorem lemma92ProjectionSeedPrefix_field_end (origin width i count : ℕ) (hi : i< count) :
    origin+i*width+width≤ origin+count*width := by
  have bound:=Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at bound
  omega

private theorem lemma92ProjectionSeedPrefix_earlier_field (origin width i k j : ℕ) (earlier : k < i) (inside : j< width) :
    ¬(origin+i*width≤ origin+k*width+j ∧ origin+k*width+j< origin+i*width+width) := by
  have bound:=lemma92ProjectionSeedPrefix_field_end origin width k i earlier
  omega

theorem SeedPrefix.transfer {w d base seeds frames jobs q m n : ℕ} {c e : Config w} {row : Fin d→ℕ×ℕ}
    (old : SeedPrefix c base seeds frames jobs q row m n) (same : ∀ j,readBit e.mem base j=readBit c.mem base j) :
    SeedPrefix e base seeds frames jobs q row m n :=
  ⟨fun j hj=>(same _).trans (old.retained j hj), fun r hr j hj=>(same _).trans (old.frameAt r hr j hj),
   fun k hk j hj=>(same _).trans (old.jobAt k hk j hj)⟩

theorem SeedPrefix.clear {w d base seeds frames jobs q i : ℕ} {c e : Config w} {row : Fin d→ℕ×ℕ}
    (old : SeedPrefix c base seeds frames jobs q row i i) (live : i≤ d)
    (sep : BitRangesApart seeds (q*(2*d)) jobs ((d+1)*(4*q+2)))
    (apart : ProjectionBanksApart d q frames jobs)
    (mask : ∀ j,readBit e.mem base j=if jobs+i*(4*q+2)≤ j ∧ j< jobs+i*(4*q+2)+(4*q+2) then false else readBit c.mem base j) :
    SeedPrefix e base seeds frames jobs q row i (i+1) := by
  let width:=4*q+2
  have stop:=lemma92ProjectionSeedPrefix_field_end jobs width i (d+1) (by omega)
  constructor
  · intro j hj
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated sep (Nat.le_add_right _ _) (Nat.add_lt_add_left hj seeds)
        (Nat.le_add_right jobs (i*width)) stop)]
    exact old.retained j hj
  · intro r hr j hj
    have fr:=lemma92ProjectionSeedPrefix_field_end frames width r.val d r.isLt
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated apart (by omega : frames≤ frames+r.val*width+j) (by dsimp [width] at fr ⊢; omega)
      (Nat.le_add_right jobs (i*width)) stop)]
    exact old.frameAt r hr j hj
  · intro k hk j hj
    by_cases eq : k=i
    · subst k
      rw [mask,if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩]
    · rw [mask,if_neg (lemma92ProjectionSeedPrefix_earlier_field jobs width i k j (by omega) hj)]
      exact old.jobAt k (by omega) j hj

theorem SeedPrefix.setFrame {w d base seeds frames jobs q i : ℕ} {c e : Config w} {row : Fin d→ℕ×ℕ}
    (old : SeedPrefix c base seeds frames jobs q row i (i+1)) (live : i< d)
    (sep : BitRangesApart seeds (q*(2*d)) frames (d*(4*q+2))) (apart : ProjectionBanksApart d q frames jobs)
    (mask : ∀ j,readBit e.mem base j=if frames+i*(4*q+2)≤ j ∧ j< frames+i*(4*q+2)+(4*q+2) then
      (packedFrameValue q (initialProjectionFrame (row ⟨i,live⟩))).testBit (j-(frames+i*(4*q+2))) else readBit c.mem base j) :
    SeedPrefix e base seeds frames jobs q row (i+1) (i+1) := by
  let width:=4*q+2
  have stop:=lemma92ProjectionSeedPrefix_field_end frames width i d live
  constructor
  · intro j hj
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated sep (Nat.le_add_right _ _) (Nat.add_lt_add_left hj seeds)
        (Nat.le_add_right frames (i*width)) stop)]
    exact old.retained j hj
  · intro r hr j hj
    by_cases eq : r.val=i
    · obtain rfl:=eq
      rw [mask,if_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩,Nat.add_sub_cancel_left]
    · rw [mask,if_neg (lemma92ProjectionSeedPrefix_earlier_field frames width i r.val j (by omega) hj)]
      exact old.frameAt r (by omega) j hj
  · intro k hk j hj
    have jr:=lemma92ProjectionSeedPrefix_field_end jobs width k (d+1) (by omega)
    have other : BitRangesApart jobs ((d+1)*width) frames (d*width):=apart.symm
    rw [mask,if_neg (lemma92ProjectionSeedPrefix_separated other (by omega : jobs≤ jobs+k*width+j) (by dsimp [width] at jr ⊢; omega)
      (Nat.le_add_right frames (i*width)) stop)]
    exact old.jobAt k hk j hj

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedInvariant -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem SeedRun.trans {w base frames jobs d q : ℕ} {P : Program} {ω : ℕ→BitVec w} {a b c : Config w}
    (ab : SeedRun P ω base frames jobs d q a b) (bc : SeedRun P ω base frames jobs d q b c) :
    SeedRun P ω base frames jobs d q a c := by
  obtain ⟨t,rfl⟩:=ab.reaches
  obtain ⟨u,rfl⟩:=bc.reaches
  exact ⟨⟨t+u,run_add P ω a t u⟩,bc.input.trans ab.input,bc.output.trans ab.output,bc.coin.trans ab.coin,
    bc.charge.trans (Finset.union_subset ab.charge Finset.subset_union_right),fun j h=>(bc.outside j h).trans (ab.outside j h)⟩

theorem seed_ram_bits {w base : ℕ} {c e : Config w} (safe : 38≤ base) (same : ∀ j,38≤ j → e.mem j=c.mem j) :
    ∀ j,readBit e.mem base j=readBit c.mem base j := by
  intro j; unfold readBit; rw [same _ (safe.trans (Nat.le_add_right _ _))]

theorem seed_regs_within {w base jobs frames d q : ℕ} : Finset.range 38⊆SeedCells w base jobs frames d q :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem seed_field_within {w base a d q i : ℕ} (hi : i≤ d) :
    putFieldCells base (a+i*(4*q+2)) w⊆jobKernelCells w base a d q :=
  (Finset.subset_insert ..).trans (Finset.subset_union_right.trans (job_dispatch_cells hi))

theorem seed_outside_field {a count width i j : ℕ} (hi : i< count) (out : j< a ∨ a+count*width≤ j) :
    ¬(a+i*width≤ j ∧ j< a+i*width+width) := by
  have endRow:=Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at endRow
  rcases out with x|x <;> omega

theorem seed_prefix_heap {w d base seeds frames jobs p q : ℕ} {c : Config w} {row : Fin d→ℕ×ℕ}
    (prefixOK : SeedPrefix c base seeds frames jobs q row d (d+1)) (regs : SeedInitRegs c d q base seeds frames jobs p d)
    (qAt : (c.mem 12).toNat=q) (pPos : 0< p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p) :
    ProjectionJobHeap c d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ := by
  have frameList : (initWords (List.ofFn row)).1=List.ofFn (fun r=> initialProjectionFrame (row r)) := by
    simp [initWords,initialProjectionFrame,List.map_ofFn,Function.comp_def]
  refine ⟨⟨qAt,regs.depth,regs.word,regs.area,regs.stride,regs.jobBase,regs.frameBase,regs.modulus⟩,?_,?_,
    regs.zeroFst,regs.zeroSnd,by change (initWords _).1.length=d; rw [frameList,List.length_ofFn],?_,?_⟩
  · change FrameBankAt c base frames q (initWords _).1
    rw [frameList]
    intro i f found
    have live : i< d := by simpa using (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp found).1,List.getElem_ofFn] at found
    have eqF:=Option.some.inj found
    rw [←eqF]
    exact prefixOK.frameAt ⟨i,live⟩ live
  · apply (job_bank_image_iff _ _).mpr
    intro i hi j hj
    rw [prefixOK.jobAt i (by omega) j hj]
    simp [packedJobRecord,jobsAt,frameDigits]
  · change ∀ f∈(initWords _).1,f.Fits p
    rw [frameList]
    intro f member
    obtain ⟨r,rfl⟩:=List.mem_ofFn.mp member
    exact ⟨(fits r).1,(fits r).2,by change 0≤2; decide,pPos,pPos⟩
  · exact ⟨trivial,fun _=> by change 0≤2; decide,by simp⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedLoop_smaller_cap {w base off bound : ℕ} (smaller : off≤ bound) (lim : base+bound/w+1<2^w) :
    base+off/w+1<2^w := by have h : off/w≤ bound/w := Nat.div_le_div_right smaller; omega

private theorem lemma92ProjectionSeedLoop_address_le (origin width : ℕ) {i d : ℕ} (h : i≤ d) : origin+i*width≤ origin+d*width :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem lemma92ProjectionSeedLoop_seed_address_le (origin q : ℕ) {i d : ℕ} (h : i≤ d) : origin+q*(2*i)≤ origin+q*(2*d) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _

theorem seed_loop_guard {P : Program} {w d q base seeds frames jobs p loop done i : ℕ}
    (site : SeedLoopAt P loop done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=loop)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (live : i≤ d)
    (reg : SeedInitRegs c d q base seeds frames jobs p i) (old : SeedPrefix c base seeds frames jobs q row i i) :
    ∃ b,SeedRun P ω base frames jobs d q c b ∧ b.pc=(if i< d then loop+37 else done) ∧
      SeedInitRegs b d q base seeds frames jobs p i ∧ (b.mem 12).toNat=q ∧ SeedPrefix b base seeds frames jobs q row i (i+1) := by
  let a:=run P ω c 31
  have small:=lemma92ProjectionSeedLoop_address_le jobs (4*q+2) live
  obtain ⟨atA,mask,ins,outs,coin,keep,writes⟩:=clear_projection_slot site.clear ω c pc reg.jobOffset reg.word reg.area reg.stride
    (by have:=lim.hw; omega) lim.wide (by have:=lim.safe; omega) (lemma92ProjectionSeedLoop_smaller_cap small lim.jobCap)
  have regA : SeedInitRegs a d q base seeds frames jobs p i := reg.transport lim.safe keep
  have oldA : SeedPrefix a base seeds frames jobs q row i (i+1) := old.clear live lim.seedJob lim.apart mask
  have trA : SeedRun P ω base frames jobs d q c a :=
    ⟨⟨31,rfl⟩,ins,outs,coin,(writes 31 le_rfl).trans (Finset.union_subset_union_right
      ((seed_field_within live).trans Finset.subset_union_left)),by
      intro j out; rw [mask,if_neg (seed_outside_field (Nat.lt_succ_of_le live) out.1)]⟩
  let n:=if i< d then 5 else 6
  let b:=run P ω a n
  obtain ⟨atB,regB,qB,inB,outB,coinB,keepB,chargeB⟩:=choose_projection_seed site.choose ω a atA regA lim.hw live (by have:=lim.count; omega)
  have bitsB:=seed_ram_bits lim.safe keepB
  have trB : SeedRun P ω base frames jobs d q a b :=
    ⟨⟨n,rfl⟩,inB,outB,coinB,chargeB.trans (Finset.union_subset_union_right seed_regs_within),fun j _=> bitsB j⟩
  exact ⟨b,trA.trans trB,atB,regB,qB,oldA.transfer bitsB⟩

theorem seed_loop_body {P : Program} {w d q base seeds frames jobs p loop done i : ℕ}
    (site : SeedLoopAt P loop done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=loop+37)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (live : i< d)
    (fits : ∀ r,(row r).1< p ∧ (row r).2< p) (reg : SeedInitRegs c d q base seeds frames jobs p i)
    (qAt : (c.mem 12).toNat=q) (old : SeedPrefix c base seeds frames jobs q row i (i+1)) :
    ∃ b,SeedRun P ω base frames jobs d q c b ∧ b.pc=loop ∧
      SeedInitRegs b d q base seeds frames jobs p (i+1) ∧ SeedPrefix b base seeds frames jobs q row (i+1) (i+1) := by
  let r : Fin d := ⟨i,live⟩
  let a:=run P ω c 54
  obtain ⟨atA,mask,ins,outs,coin,keep,writes⟩:=initialize_projection_slot site.frameSlot ω c pc row r old.retained
    ((fits r).1.trans_le lim.pWidth) ((fits r).2.trans_le lim.pWidth) lim.hw lim.wide lim.safe reg.seedOffset reg.frameOffset
    qAt reg.word reg.area reg.stride (lemma92ProjectionSeedLoop_smaller_cap (lemma92ProjectionSeedLoop_seed_address_le seeds q live.le) lim.seedCap)
    (lemma92ProjectionSeedLoop_smaller_cap (lemma92ProjectionSeedLoop_address_le frames (4*q+2) live.le) lim.frameCap)
  have regA : SeedInitRegs a d q base seeds frames jobs p i := reg.transport lim.safe keep
  have oldA : SeedPrefix a base seeds frames jobs q row (i+1) (i+1) := old.setFrame live lim.seedFrame lim.apart mask
  have trA : SeedRun P ω base frames jobs d q c a :=
    ⟨⟨54,rfl⟩,ins,outs,coin,(writes 54 le_rfl).trans (Finset.union_subset_union_right
      ((seed_field_within live.le).trans Finset.subset_union_right)),by
      intro j out; rw [mask,if_neg (seed_outside_field live out.2)]⟩
  let b:=run P ω a 9
  obtain ⟨atB,regB,inB,outB,coinB,keepB,chargeB⟩:=advance_projection_seed site.next ω a atA regA lim.hw
    (by have:=lim.count; omega) ((lemma92ProjectionSeedLoop_seed_address_le seeds q live).trans_lt lim.seedEnd)
    ((lemma92ProjectionSeedLoop_address_le frames (4*q+2) live).trans_lt lim.frameEnd) ((lemma92ProjectionSeedLoop_address_le jobs (4*q+2) live).trans_lt lim.jobEnd)
  have bitsB:=seed_ram_bits lim.safe keepB
  have trB : SeedRun P ω base frames jobs d q a b :=
    ⟨⟨9,rfl⟩,inB,outB,coinB,chargeB.trans (Finset.union_subset_union_right seed_regs_within),fun j _=> bitsB j⟩
  exact ⟨b,trA.trans trB,atB,regB,oldA.transfer bitsB⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedRAM_initialize_seed_suffix {P : Program} {w d q base seeds frames jobs p loop done : ℕ}
    (site : SeedLoopAt P loop done) (ω : ℕ→BitVec w) (row : Fin d→ℕ×ℕ)
    (lim : SeedLimits w d q base seeds frames jobs p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p) :
    ∀ n i,n+i=d → ∀ c : Config w,c.pc=loop → SeedInitRegs c d q base seeds frames jobs p i →
      SeedPrefix c base seeds frames jobs q row i i →
      ∃ e,SeedRun P ω base frames jobs d q c e ∧ e.pc=done ∧
        ProjectionJobHeap e d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ := by
  intro n
  induction n with
  | zero =>
    intro i hi c pc regs old
    have eq : i=d := by omega
    subst i
    obtain ⟨b,tr,loc,reg,qAt,image⟩:=seed_loop_guard site ω c pc row lim le_rfl regs old
    exact ⟨b,tr,by simpa using loc,seed_prefix_heap image reg qAt lim.pPos fits⟩
  | succ n ih =>
    intro i hi c pc regs old
    have live : i< d := by omega
    obtain ⟨b,guard,loc,reg,qAt,image⟩:=seed_loop_guard site ω c pc row lim live.le regs old
    obtain ⟨z,body,loopback,next,updated⟩:=seed_loop_body site ω b (by simpa only [if_pos live] using loc)
      row lim live fits reg qAt image
    obtain ⟨e,rest,doneAt,heap⟩:=ih (i+1) (by omega) z loopback next updated
    exact ⟨e,(guard.trans body).trans rest,doneAt,heap⟩

theorem run_projection_seed_init {P : Program} {w d q base seeds frames jobs p entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p)
    (image : ProjectionSeedsAt c base seeds q row) (args : JobLoopRegs c d q base jobs frames p)
    (seedBase : (c.mem 24).toNat=seeds) :
    ∃ t,let e:=run P ω c t
      e.pc=done ∧ ProjectionJobHeap e d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      (∀ j,OutsideSeedBanks d q frames jobs j → readBit e.mem base j=readBit c.mem base j) ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪SeedCells w base jobs frames d q := by
  let a:=run P ω c 6
  obtain ⟨atA,reg,ins,outs,coin,keep,used⟩:=begin_projection_seed site ω c pc args seedBase
  have bits:=seed_ram_bits lim.safe keep
  have beginAt : SeedRun P ω base frames jobs d q c a :=
    ⟨⟨6,rfl⟩,ins,outs,coin,used.trans (Finset.union_subset_union_right seed_regs_within),fun j _=> bits j⟩
  have prior : SeedPrefix c base seeds frames jobs q row 0 0 := ⟨image,by intros; omega,by intros; omega⟩
  obtain ⟨e,rest,loc,heap⟩:=lemma92ProjectionSeedRAM_initialize_seed_suffix site.loop ω row lim fits d 0 (Nat.add_zero d) a atA reg (prior.transfer bits)
  have total:=beginAt.trans rest
  obtain ⟨t,rfl⟩:=total.reaches
  exact ⟨t,loc,heap,total.input,total.output,total.coin,total.outside,fun s hs=>(run_written_mono P ω c hs).trans total.charge⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem seed_row_modulus {L b : ℕ} (s : HSeed L b) (r : Fin (hashRounds L b)) :
    (counterSeedRow s r).1< hashPrime b ∧ (counterSeedRow s r).2< hashPrime b :=
  ⟨ZMod.val_lt _,ZMod.val_lt _⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedFramed -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem run_projection_seed_init_framed {P : Program} {w d q base seeds frames jobs p entry done : ℕ}
    (site : ProjectionSeedInitAt P entry done) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (row : Fin d→ℕ×ℕ) (lim : SeedLimits w d q base seeds frames jobs p) (fits : ∀ r,(row r).1< p ∧ (row r).2< p)
    (image : ProjectionSeedsAt c base seeds q row) (args : JobLoopRegs c d q base jobs frames p)
    (seedBase : (c.mem 24).toNat=seeds) :
    let region:=SeedCells w base jobs frames d q
    ∃ t,let e:=run P ω c t
      e.pc=done ∧ ProjectionJobHeap e d q base jobs frames p ⟨initWords (List.ofFn row),[]⟩ ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      (∀ j,OutsideSeedBanks d q frames jobs j → readBit e.mem base j=readBit c.mem base j) ∧
      ∀ s≤ t,(run P ω c s).written⊆c.written∪region ∧ (∀ j∉region,(run P ω c s).mem j=c.mem j) ∧
        spaceBits w (run P ω c s)≤ spaceBits w c+2*(d*(4*q+2))+82*w := by
  intro region
  let clean:Config w:={c with written:=∅}
  have restore : withPriorWrites c.written clean=c := by simp [withPriorWrites,clean]
  have replay (u : ℕ) : run P ω c u=withPriorWrites c.written (run P ω clean u) := by
    conv_lhs => rw [←restore]
    exact run_prior P ω _ _ _
  obtain ⟨n,doneAt,heap,ins,outs,coins,high,used⟩:=run_projection_seed_init site ω clean pc row lim fits image
    ⟨args.shift,args.depth,args.word,args.area,args.stride,args.originAt,args.framesAt,args.modulus⟩ seedBase
  refine ⟨n,?_⟩
  dsimp only
  rw [replay n]
  refine ⟨doneAt,⟨⟨heap.regs.shift,heap.regs.depth,heap.regs.word,heap.regs.area,heap.regs.stride,heap.regs.originAt,heap.regs.framesAt,heap.regs.modulus⟩,
     heap.frameBank,heap.jobBank,heap.first,heap.second,heap.length,heap.fits,heap.invariant⟩,
    ins,outs,coins,high,?_⟩
  intro s hs
  have actual : (run P ω clean s).written⊆region := by simpa [clean] using used s hs
  have charge : (run P ω c s).written⊆c.written∪region := by
    rw [replay]
    exact Finset.union_subset (actual.trans Finset.subset_union_right) Finset.subset_union_left
  refine ⟨charge,?_,projection_push_space (by have:=lim.hw; omega) charge⟩
  intro j away; rw [replay]
  exact run_mem_of_unwritten P ω clean s j (fun h=> away (actual h))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedLayout -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem seed_limits_for_payload {w d q base seeds cap p : ℕ}
    (hw : 3≤ w) (wide : 4*q+2≤ w) (safe : 38≤ base) (pPos : 0< p) (pWidth : p≤2^q)
    (seedFits : q*(2*d)≤ cap) (workFits : d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ cap)
    (endFits : seeds+cap+cap<2^w) (heapFits : base+(seeds+cap+cap)/w+1<2^w) :
    SeedLimits w d q base seeds (seeds+cap) (seeds+cap+(d*(4*q+2)+4*q)) p := by
  let width:=4*q+2
  have stride : 2≤ width := by dsimp [width]; omega
  have countBound:=Nat.mul_le_mul_left (d+1) stride
  rw [Nat.mul_comm (d+1) 2] at countBound
  change d*width+4*q+(d+1)*width≤ cap at workFits
  dsimp only [width] at countBound workFits
  have finalJob : d*(4*q+2)≤(d+1)*(4*q+2) := Nat.mul_le_mul_right _ (Nat.le_succ d)
  have address (j : ℕ) (hi : j≤ seeds+cap+cap) : base+j/w+1<2^w := by
    have leq : j/w≤(seeds+cap+cap)/w := Nat.div_le_div_right hi
    omega
  refine ⟨hw,wide,safe,by omega,by omega,?_,?_,address _ (by omega),?_,?_,Or.inl ?_,Or.inl ?_,Or.inl ?_,pPos,pWidth⟩
  all_goals first
    | apply address; omega
    | omega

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

namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem group_start_cells (w base jobs frames d q : ℕ) :
    groupStartCells w base jobs frames d q ⊆
      insert 50 (insert 51 (SeedCells w base jobs frames d q)) := by
  let offset:=frames+d*(4*q+2)
  let region:=SeedCells w base jobs frames d q
  have old : region⊆insert 50 (insert 51 region) := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have small : Finset.range 38⊆region := Finset.subset_union_left.trans Finset.subset_union_left
  have kept : regCells emptyParserOps⊆insert 50 (insert 51 region) := by
    intro j hj
    simp only [emptyParserOps,regCells,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      Finset.mem_insert,Finset.notMem_empty,or_false] at hj ⊢
    rcases hj with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have reg : regCells pauseLabelArgs⊆Finset.range 38 := by decide
  have put : putFieldCells base offset w⊆jobKernelCells w base frames d q := by
    intro j hj
    have h:=job_dispatch_cells (w:=w) (base:=base) (origin:=frames) (d:=d) (q:=q) (i:=d) le_rfl
    exact h (Finset.mem_union_right _ (Finset.mem_insert_of_mem hj))
  have pause : pauseLabelCells base offset w⊆region := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|inside
    · exact small (by decide)
    rcases Finset.mem_union.mp inside with low|store
    · exact small (reg low)
    · exact Finset.mem_union_right _ (put store)
  exact Finset.union_subset (Finset.union_subset old kept) (pause.trans old)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCountedGroup -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem counted_group_footprints (w b base jobs frames d : ℕ) :
    groupStartCells w base jobs frames d (hashQ b)⊆countedGroupCells w b base jobs frames d ∧
    projectionGroupCells w b base jobs frames d⊆countedGroupCells w b base jobs frames d := by
  let q:=hashQ b
  let U:=countedGroupCells w b base jobs frames d
  have low : Finset.range 60 ⊆ U := Finset.subset_union_left
  have seed : SeedCells w base jobs frames d q ⊆ U := Finset.subset_union_right
  have begin : groupStartCells w base jobs frames d q ⊆ U := by
    intro j hj
    have mem:=group_start_cells w base jobs frames d q hj
    rw [Finset.mem_insert,Finset.mem_insert] at mem
    rcases mem with rfl|rfl|old
    · exact low (by decide)
    · exact low (by decide)
    · exact seed old
  have parser : projectionParserCells w base jobs frames d q⊆U :=
    Finset.union_subset ((by decide : projectionBitCells⊆Finset.range 60).trans low) seed
  have word : projectionWordCells ⊆ U := (by decide : projectionWordCells⊆Finset.range 60).trans low
  have resume : resumeLabelCells ⊆ U := (by decide : resumeLabelCells⊆Finset.range 60).trans low
  have pause : pauseLabelCells base (frames+d*(4*q+2)) w ⊆ U := Finset.subset_union_right.trans begin
  have cont : projectionContinueCells w b base jobs frames d⊆U :=
    Finset.union_subset (Finset.union_subset resume (Finset.union_subset word parser)) pause
  have done : projectionEndCells w b base jobs frames d⊆U :=
    Finset.union_subset resume (Finset.insert_subset_iff.mpr ⟨low (by decide),
      Finset.insert_subset_iff.mpr ⟨low (by decide),Finset.union_subset word parser⟩⟩)
  exact ⟨begin,Finset.union_subset (Finset.union_subset ((by decide : ({37,58,59} : Finset ℕ)⊆Finset.range 60).trans low) cont) done⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupHeader -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

theorem set_counted_group_header {P : Program} {w b c bits : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (site : ∀ j < groupHeaderOps.length,P[a.pc+j]?=groupHeaderOps[j]?.map Assignment.instr)
    (scale : a.mem 34=BitVec.ofNat w (340*b)) (counter : a.mem 12=BitVec.ofNat w c)
    (labelSize : (a.mem 36).toNat=bits) (pos : 0 < b)
    (noWrap : 340*b < 2^w) (nFit : c+2 < 2^w) :
    let z:=run P ω a 15
    z.pc=a.pc+15 ∧ (z.mem 45).toNat=b ∧ (z.mem 46).toNat=bits ∧ (z.mem 58).toNat=c+2 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j∉regCells groupHeaderOps,z.mem j=a.mem j) ∧
      ∀ j ≤ 15,(run P ω a j).written⊆a.written∪regCells groupHeaderOps := by
  intro z
  obtain ⟨pc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω groupHeaderOps a site
  change z.mem=regEval groupHeaderOps a.mem at mem
  have small : 340 < 2^w := (Nat.le_mul_of_pos_right _ pos).trans_lt noWrap
  have exactReg : z.mem 45=a.mem 34 / BitVec.ofNat w 340 ∧ z.mem 46=a.mem 36 ∧
      z.mem 58=a.mem 12+BitVec.ofNat w 2 := by
    rw [mem]
    simp only [groupHeaderOps,regEval,Assignment.apply,List.foldl_cons,List.foldl_nil,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : (46:ℕ) ≠ 58)]
    simp [groupHeaderOps,regEval,Assignment.apply,RegOp.eval,←BitVec.ofNat_add,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl]
  refine ⟨pc,?_,(congrArg BitVec.toNat exactReg.2.1).trans labelSize,?_,ins,outs,coins,?_,?_⟩
  · rw [exactReg.1,BitVec.toNat_udiv,scale,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
       Nat.mod_eq_of_lt noWrap,Nat.mod_eq_of_lt small,Nat.mul_div_cancel_left _ (by decide)]
  · rw [exactReg.2.2,counter,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nFit]
  · intro j hj
    rw [mem]
    exact regEval_preserves _ _ _ hj
  · intro j hj
    exact (run_written_mono P ω a hj).trans (by rw [show z.written=a.written∪regCells groupHeaderOps from writes])

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedScanArgs -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem PreparedHashArgs.saved {w b base seeds cap bits : ℕ} {a z : Config w} {label : BitVec w}
    (h : PreparedHashArgs a b base seeds cap bits label) (keep : ∀ j,7≤ j → z.mem j=a.mem j) :
    PreparedHashArgs z b base seeds cap bits label := by
  have num (j : ℕ) (hi : 7≤ j) := congrArg BitVec.toNat (keep j hi)
  exact ⟨(num 21 (by decide)).trans h.word,(num 22 (by decide)).trans h.heap,(num 24 (by decide)).trans h.seed,
    (num 31 (by decide)).trans h.frames,(num 32 (by decide)).trans h.modulus,(num 45 (by decide)).trans h.hashSize,
    (num 46 (by decide)).trans h.labelSize,(num 50 (by decide)).trans h.countZero,(num 51 (by decide)).trans h.valueZero,
    (keep 56 (by decide)).trans h.labelAt,(num 57 (by decide)).trans h.left⟩

theorem prepare_scanned_hash {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (placed : ∀ j<19,P[a.pc+j]?=scanSeedArgs[j]?.map Assignment.instr) (args : ScannedHashArgs a σ m i c base start bits)
    (hw : 3≤ w) (room : start+2*countHashBits σ m i c<2^w) (lenFit : (c+2)*bits<2^w) :
    let z:=run P ω a 19
    z.pc=a.pc+19 ∧ (z.mem 0).toNat=(c+2)*bits ∧ (z.mem 2).toNat=hashB σ m ∧
    PreparedHashArgs z (hashB σ m) base start (countHashBits σ m i c) bits (a.mem 37) ∧
    z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧ (∀ j,58≤ j → z.mem j=a.mem j) ∧
    z.written⊆a.written∪Finset.range 58 := by
  let z:=run P ω a 19
  obtain ⟨loc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω scanSeedArgs a placed
  change z.mem=regEval scanSeedArgs a.mem at mem
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have origin : (a.mem 1).toNat=start := by rw [args.pointer,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have factor : (a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)).toNat=2*countHashBits σ m i c := by
    rw [args.scale,args.root,args.depth,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat]
    have eqn : 340*hashB σ m*(Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))=
      2*countHashBits σ m i c := by unfold countHashBits; ring
    rw [eqn,Nat.mod_eq_of_lt (by omega)]
  have halved : ((a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)) >>> (1:BitVec w).toNat).toNat=countHashBits σ m i c := by
    rw [BitVec.toNat_ushiftRight,one,factor,Nat.shiftRight_eq_div_pow]; omega
  have frames : (a.mem 1+((a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)) >>> (1:BitVec w).toNat)).toNat=start+countHashBits σ m i c := by
    rw [BitVec.toNat_add,origin,halved,Nat.mod_eq_of_lt (by omega)]
  have bitsWord : a.mem 36=BitVec.ofNat w bits := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,←args.labelSize,Nat.mod_eq_of_lt (a.mem 36).isLt]
  have lenCalc : ((a.mem 12+((1:BitVec w)+1))*a.mem 36).toNat=(c+2)*bits := by
    rw [args.count,bitsWord]
    change ((BitVec.ofNat w c+(BitVec.ofNat w 1+BitVec.ofNat w 1))*BitVec.ofNat w bits).toNat=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lenFit]
  dsimp only
  refine ⟨loc,?_,?_,?_,ins,outs,coin,?_,?_⟩
  · change (z.mem 0).toNat=_; rw [mem]; exact lenCalc
  · change (z.mem 2).toNat=_; rw [mem]; simpa [scanSeedArgs,regEval,Assignment.apply,RegOp.eval] using args.hashSize
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (first | change (z.mem _).toNat=_ | change z.mem _=_) <;> rw [mem] <;>
      simp [scanSeedArgs,regEval,Assignment.apply,RegOp.eval,args.word,args.heap,origin,args.hashPrimeAt,args.hashSize,args.labelSize]
    simpa [origin] using frames
  · intro j hi
    change z.mem j=_
    rw [mem]; apply regEval_preserves
    exact fun h=> Nat.not_lt_of_ge hi (Finset.mem_range.mp ((by decide : regCells scanSeedArgs⊆Finset.range 58) h))
  · change (run P ω a scanSeedArgs.length).written⊆_
    rw [writes]; exact Finset.union_subset_union_right (by decide : regCells scanSeedArgs⊆Finset.range 58)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFromScan -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem prepare_group_from_scanner {P : Program} {w σ m i c base start : ℕ}
    (ω : ℕ→BitVec w) (a : Config w) (site : ∀ j < 34,P[a.pc+j]?=scannedGroupCode[j]?)
    (ptr : a.mem 1=BitVec.ofNat w start) (word : (a.mem 2).toNat=w) (area : (a.mem 3).toNat=base)
    (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2))) (counter : a.mem 12=BitVec.ofNat w c)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m)) (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (level : (a.mem 36).toNat=levelBits σ m i) (prime : (a.mem 32).toNat=hashPrime (hashB σ m))
    (nonempty : 1 ≤ σ) (bPos : 0 < hashB σ m) (room : start+2*countHashBits σ m i c < 2^w)
    (lenFit : (c+2)*levelBits σ m i < 2^w) :
    let z:=run P ω a 34
    z.pc=a.pc+34 ∧ (z.mem 0).toNat=(c+2)*levelBits σ m i ∧ (z.mem 2).toNat=hashB σ m ∧
      PreparedHashArgs z (hashB σ m) base start (countHashBits σ m i c) (levelBits σ m i) (a.mem 37) ∧
      (z.mem 58).toNat=c+2 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,59 ≤ j → z.mem j=a.mem j) ∧ ∀ h ≤ 34,(run P ω a h).written⊆a.written∪Finset.range 59 := by
  intro z
  have size : 2 ≤ levelBits σ m i := by
    by_cases leaf : i=0
    · simp only [levelBits,if_pos leaf]
      exact (show 2 ≤ Nat.clog 2 3 by decide).trans (Nat.clog_mono_right 2 (by omega))
    · simp only [levelBits,if_neg leaf];omega
  have signed : 2*(c+2) < 2^w := by
    simpa only [Nat.mul_comm 2] using (Nat.mul_le_mul_left (c+2) size).trans_lt lenFit
  let b:=hashB σ m
  have dPos : 0 < Nat.clog 2 (c+2) := Nat.clog_pos (by decide) (by omega)
  have mag : 340*b ≤ 2*countHashBits σ m i c := by
    have h : 1 ≤ 3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0) := by omega
    have x:=Nat.mul_le_mul_left (170*b) h
    rw [Nat.mul_one] at x
    change 340*b ≤ 2*(170*b*(3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0)))
    omega
  have cap : 340*b < 2^w := mag.trans_lt ((Nat.le_add_left ..).trans_lt room)
  have hw : 3 ≤ w := by
    have maxSize:= (Nat.le_mul_of_pos_right 340 bPos).trans_lt cap
    by_contra! small
    have bound:=Nat.pow_le_pow_right (n:=2) (by decide) (show w ≤ 2 by omega)
    omega
  let e:=run P ω a 15
  have placed : ∀ j < groupHeaderOps.length,P[a.pc+j]?=groupHeaderOps[j]?.map Assignment.instr := by
    intro j hj
    change j < 15 at hj
    rw [site j (by omega),scannedGroupCode,List.getElem?_append_left (by change j < 15;exact hj),
      List.getElem?_map]
  obtain ⟨pc,hash,_,num,ins,outs,coins,keep,used⟩:=set_counted_group_header ω a placed scale counter level bPos cap (by omega)
  have val (j : ℕ) (h : j∉regCells groupHeaderOps) := congrArg BitVec.toNat (keep j h)
  have ready : ScannedHashArgs e σ m i c base start (levelBits σ m i) :=
    ⟨(keep 1 (by decide)).trans ptr,(val 2 (by decide)).trans word,(val 3 (by decide)).trans area,
     (keep 10 (by decide)).trans depth,(keep 12 (by decide)).trans counter,(keep 34 (by decide)).trans scale,
     (keep 35 (by decide)).trans root,(val 36 (by decide)).trans level,hash,(val 32 (by decide)).trans prime⟩
  have inner : ∀ j < 19,P[e.pc+j]?=scanSeedArgs[j]?.map Assignment.instr := by
    intro j hj
    rw [show e.pc=a.pc+15 from pc,Nat.add_assoc,site (15+j) (by omega),scannedGroupCode,
      List.getElem?_append_right (by change 15 ≤ 15+j;omega)]
    simp only [List.length_map,show groupHeaderOps.length=15 from rfl,Nat.add_sub_cancel_left,List.getElem?_map]
  obtain ⟨atZ,len,primeSize,image,inZ,outZ,coinZ,remain,foot⟩:=prepare_scanned_hash ω e inner ready hw room lenFit
  have eqn : z=run P ω e 19 := run_add P ω a 15 19
  have full : z.written⊆a.written∪Finset.range 59 := by
    rw [eqn]
    have small : e.written⊆a.written∪Finset.range 59 :=
      (used 15 le_rfl).trans (Finset.union_subset_union_right (by decide : regCells groupHeaderOps⊆Finset.range 59))
    exact foot.trans (Finset.union_subset small ((Finset.range_mono (by decide : 58 ≤ 59)).trans Finset.subset_union_right))
  rw [eqn]
  refine ⟨atZ.trans (congrArg (·+19) pc),len,primeSize,?_,(congrArg BitVec.toNat (remain 58 le_rfl)).trans num,
    inZ.trans ins,outZ.trans outs,coinZ.trans coins,?_,fun h hh=>(run_written_mono P ω a hh).trans full⟩
  · rw [←keep 37 (by decide)]
    exact image
  · intro j hi
    exact (remain j (by omega)).trans (keep j (fun h=> Nat.not_lt_of_ge hi
      (Finset.mem_range.mp ((by decide : regCells groupHeaderOps⊆Finset.range 59) h))))

end ExactPatternStream.HashProof
end

/- Stage.ProjectionScannedBanks -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem install_scanned_banks {P : Program} {w b d base seeds cap bits : ℕ}
    (ω : ℕ→BitVec w) (a : Config w) (label : BitVec w)
    (site : ∀ j < 10,P[a.pc+j]?=scannedBankOps[j]?.map Assignment.instr)
    (ready : PreparedHashArgs a b base seeds cap bits label) (rounds : (a.mem 6).toNat=d)
    (wide : 4*hashQ b+2 ≤ w) (room : seeds+cap+cap < 2^w)
    (work : d*(4*hashQ b+2)+4*hashQ b ≤ cap) :
    let q:=hashQ b
    let frames:=seeds+cap
    let jobs:=frames+(d*(4*q+2)+4*q)
    let z:=run P ω a 10
    z.pc=a.pc+10 ∧ JobLoopRegs z d q base jobs frames (hashPrime b) ∧
      PreparedHashArgs z b base seeds cap bits label ∧ z.mem 58=a.mem 58 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j∉regCells scannedBankOps,z.mem j=a.mem j) ∧ ∀ h ≤ 10,(run P ω a h).written⊆a.written∪Finset.range 31 := by
  intro q frames jobs z
  obtain ⟨pc,mem,ins,outs,coins,writes⟩:=reg_circuit P ω scannedBankOps a site
  change z.mem=regEval scannedBankOps a.mem at mem
  have stay (j : ℕ) (h : j∉regCells scannedBankOps) : z.mem j=a.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ h
  have val (j : ℕ) (h : j∉regCells scannedBankOps) := congrArg BitVec.toNat (stay j h)
  have hw : 2 ≤ w := by change 4*q+2 ≤ w at wide;omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have u2 : ((1:BitVec w)+1).toNat=2 := by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by have:=Nat.lt_two_pow_self (n:=w);omega)]
  let qv:=a.mem 45/((1:BitVec w)+1)
  let four:=(qv+qv)+(qv+qv)
  let stride:=four+((1:BitVec w)+1)
  have qNat : qv.toNat=q := by rw [show qv=a.mem 45/((1:BitVec w)+1) from rfl,BitVec.toNat_udiv,u2,ready.hashSize]; rfl
  have limit : 4*q+2 < 2^w := wide.trans_lt Nat.lt_two_pow_self
  have twice : (qv+qv).toNat=q+q := by rw [BitVec.toNat_add,qNat,Nat.mod_eq_of_lt (by omega)]
  have fourNat : four.toNat=4*q := by dsimp only [four];rw [BitVec.toNat_add,twice,Nat.mod_eq_of_lt (by omega)];omega
  have strideNat : stride.toNat=4*q+2 := by dsimp only [stride];rw [BitVec.toNat_add,fourNat,u2,Nat.mod_eq_of_lt limit]
  have mulNat : (a.mem 6*stride).toNat=d*(4*q+2) := by
    rw [BitVec.toNat_mul,rounds,strideNat,Nat.mod_eq_of_lt (by change d*(4*q+2)+4*q ≤ cap at work; omega)]
  have subtotal : (a.mem 31+a.mem 6*stride).toNat=frames+d*(4*q+2) := by
    rw [BitVec.toNat_add,ready.frames,mulNat,Nat.mod_eq_of_lt (by change d*(4*q+2)+4*q ≤ cap at work;omega)]
  have total : (a.mem 31+a.mem 6*stride+four).toNat=jobs := by
    rw [BitVec.toNat_add,subtotal,fourNat,Nat.mod_eq_of_lt (by dsimp only [frames];change d*(4*q+2)+4*q ≤ cap at work;omega)]
    dsimp only [jobs];omega
  have registers : z.mem 12=qv ∧ z.mem 23=stride ∧ z.mem 17=a.mem 6 ∧ z.mem 30=a.mem 31+a.mem 6*stride+four := by
    rw [mem]
    simp [scannedBankOps,regEval,RegOp.eval,Assignment.apply,qv,stride,four]
  have next : JobLoopRegs z d q base jobs frames (hashPrime b) :=
    ⟨(congrArg BitVec.toNat registers.1).trans qNat,(congrArg BitVec.toNat registers.2.2.1).trans rounds,
     (val 21 (by decide)).trans ready.word,(val 22 (by decide)).trans ready.heap,
     (congrArg BitVec.toNat registers.2.1).trans strideNat,(congrArg BitVec.toNat registers.2.2.2).trans total,
     (val 31 (by decide)).trans ready.frames,(val 32 (by decide)).trans ready.modulus⟩
  have saved : PreparedHashArgs z b base seeds cap bits label :=
    ⟨(val 21 (by decide)).trans ready.word,(val 22 (by decide)).trans ready.heap,(val 24 (by decide)).trans ready.seed,
     (val 31 (by decide)).trans ready.frames,(val 32 (by decide)).trans ready.modulus,(val 45 (by decide)).trans ready.hashSize,
     (val 46 (by decide)).trans ready.labelSize,(val 50 (by decide)).trans ready.countZero,(val 51 (by decide)).trans ready.valueZero,
     (stay 56 (by decide)).trans ready.labelAt,(val 57 (by decide)).trans ready.left⟩
  refine ⟨pc,next,saved,stay 58 (by decide),ins,outs,coins,stay,?_⟩
  intro h hh
  apply (run_written_mono P ω a hh).trans
  rw [show z.written=a.written∪regCells scannedBankOps from writes]
  exact Finset.union_subset_union_right (by decide)

end ExactPatternStream.HashProof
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

/- Stage.OnlinePad -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

variable {α : Type*}

private theorem lemma92OnlinePad_residue_cast (c : ℕ) (z : ℤ) :
    ((padResidue c z).val : ℤ) = z % ((c:ℤ)+2) := by
  unfold padResidue
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by omega)

private theorem lemma92OnlinePad_residue_tick (c : ℕ) (z : ℤ) :
    padResidue c ((padResidue c z).val - (1:ℤ)) = padResidue c (z-1) := by
  apply Fin.ext
  rw [lemma92OnlinePad_residue_cast]
  simp [padResidue]

private theorem lemma92OnlinePad_quiet (c : ℕ) (marker : α) (hit : ℕ → Bool) (X rest : List α)
    (i : ℕ) (z : ℤ) (off : ∀ j, i ≤ j → j < i+X.length → hit j = false) :
    padSignals c marker hit i (padResidue c z) (X++rest) =
      lemma92OnlinePad_cat (X,List.replicate X.length false)
        (padSignals c marker hit (i+X.length) (padResidue c (z-X.length)) rest) := by
  induction X generalizing i z with
  | nil => simp [lemma92OnlinePad_cat]
  | cons a X ih =>
    have ho := off i le_rfl (by simp)
    simp only [List.cons_append, List.length_cons, padSignals, ho, padEmit, Bool.false_eq_true,
      ↓reduceIte, lemma92OnlinePad_residue_tick]
    rw [ih (i+1) (z-1) (by intro j h hj; apply off j <;> simp_all <;> omega)]
    rw [show i+1+X.length = i+(X.length+1) by omega,
        show z-1-↑X.length=z-↑(X.length+1) by push_cast; omega]
    simp [lemma92OnlinePad_cat,List.replicate_succ]

private theorem lemma92OnlinePad_residue_at_hit (c l : ℕ) :
    (padResidue c (-1-((l+c:ℕ):ℤ))).val = padCount c l := by
  unfold padResidue padCount
  rw [show -1-((l+c:ℕ):ℤ) = (1-(l:ℤ))-((c:ℤ)+2) by push_cast; omega]
  simp

private theorem lemma92OnlinePad_join_drop (S : List α) {i j : ℕ} (h : i≤ j) :
    slice S i j ++ S.drop j = S.drop i := by
  unfold slice
  simpa [List.drop_drop, show i+(j-i)=j by omega] using List.take_append_drop (j-i) (S.drop i)

private theorem lemma92OnlinePad_signals_loop (S : List α) (u v marker : α) (c prev : ℕ) (starts : List ℕ)
    (hit : ℕ → Bool)
    (sep : starts.Pairwise (fun x y => x+c+1≤ y))
    (ok : ∀ x∈starts, prev≤ x ∧ x+c+1≤ S.length ∧
      slice S x (x+c+1) = List.replicate c u ++ [v])
    (flags : ∀ j, prev≤ j → j< S.length → (hit j = true ↔ ∃ x∈starts, x+c=j)) :
    padSignals c marker hit prev (padResidue c (-1)) (S.drop prev) =
      padLoop S u c v marker prev starts := by
  induction starts generalizing prev with
  | nil =>
    have hq := lemma92OnlinePad_quiet c marker hit (S.drop prev) [] prev (-1) (by
      intro j hlo hhi
      have hb : j< S.length := by simp at hhi; omega
      simpa using (flags j hlo hb))
    have top : slice S prev S.length=S.drop prev := by
      unfold slice; apply List.take_of_length_le; simp
    simpa [lemma92OnlinePad_cat, padSignals, padLoop, top] using hq
  | cons x xs ih =>
    obtain ⟨lo,hi,word⟩ := ok x (.head _)
    obtain ⟨next,ord⟩ := List.pairwise_cons.mp sep
    let X := slice S prev x
    let W := X ++ List.replicate c u
    have lenX : X.length = x-prev := by simp [X,slice]; omega
    have lenW : W.length = x-prev+c := by simp [W,lenX]
    have split : S.drop prev = W ++ v :: S.drop (x+c+1) := by
      rw [←lemma92OnlinePad_join_drop S lo, ←lemma92OnlinePad_join_drop S (show x≤ x+c+1 by omega), word]
      simp [W,X,List.append_assoc]
    have off : ∀ j, prev≤ j → j< prev+W.length → hit j = false := by
      intro j lower upper
      simp only [lenW] at upper
      apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨y,mem,ey⟩ := (flags j lower (by omega)).mp on
      rcases List.mem_cons.mp mem with h|h
      · omega
      · have := next y h; omega
    have endidx : prev+W.length = x+c := by omega
    have on : hit (x+c)=true := (flags _ (by omega) (by omega)).mpr ⟨x,.head _,rfl⟩
    have tail := ih (x+c+1) ord (by
      intro y mem; exact ⟨next y mem,(ok y (.tail _ mem)).2⟩) (by
      intro j lower upper; rw [flags j (by omega) upper]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨y,h,hy⟩; rcases h with h|h
        · omega
        · exact ⟨y,h,hy⟩
      · rintro ⟨y,h,hy⟩; exact ⟨y,Or.inr h,hy⟩)
    rw [split, lemma92OnlinePad_quiet _ _ _ _ _ _ _ off, endidx, padSignals, on]
    simp only [padEmit, ↓reduceIte, tail]
    have count : (padResidue c (-1-↑W.length)).val = padCount c X.length := by
      rw [show W.length=X.length+c by simp [W],lemma92OnlinePad_residue_at_hit]
    rw [count]
    simp [padLoop,lemma92OnlinePad_cat,W,X,List.append_assoc,Nat.add_assoc]
    rw [←List.append_assoc,List.replicate_append_replicate]
    congr 2
    omega

theorem padSignals_eq_pad [DecidableEq α] (S : List α) (A : List Bool) (u v marker : α) (c : ℕ)
    (hne : u ≠ v) (hit : ℕ → Bool)
    (flags : ∀ j< S.length, hit j = true ↔ ∃ x∈trigOcc S A u c v, x+c=j) :
    let p := padSignals c marker hit 0 (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  have ord : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have loop := lemma92OnlinePad_signals_loop S u v marker c 0 _ hit
    (ord.imp_of_mem (fun hx hy hxy => ResidualProof.trigger_separation hne hx hy hxy))
    (by intro x hx; simp [trigOcc] at hx; exact ⟨Nat.zero_le _,by omega,hx.2.1⟩)
    (fun j _ => flags j)
  simp only [List.drop_zero] at loop
  simp [pad,loop]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadReader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem readPadded_append (u v marker : Label) (c : ℕ) (P X : List Label)
    (q : TriggerState c) (r : Fin (c+2)) :
    let p := readPadded u v marker c q r P
    let state := P.foldl (padNext u v c) (q,r)
    let x := readPadded u v marker c state.1 state.2 X
    readPadded u v marker c q r (P++X) = (p.1++x.1,p.2++x.2) := by
  induction P generalizing q r with
  | nil => simp [readPadded]
  | cons a P ih =>
    simp only [List.cons_append,readPadded,List.foldl_cons]
    rw [ih]
    cases h : triggerHit u v c q a <;> simp [padNext,padEmit,h,List.append_assoc]

private theorem lemma92OnlinePadReader_slice_prefix (P R : List Label) {x j : ℕ} (h₁ : x≤ j) (h₂ : j≤ P.length) :
    slice (P++R) x j = slice P x j := by
  simp [slice, List.drop_append_of_le_length (show x≤ P.length by omega),
    List.take_append_of_le_length (show j-x ≤ (P.drop x).length by simp; omega)]

private theorem lemma92OnlinePadReader_active_prefix (P R : List Label) (A : List Bool) (u v : Label) (c x : ℕ)
    (fit : x+c+1≤ P.length) :
    x ∈ trigOcc (P++R) A u c v ↔ x ∈ trigOcc P A u c v := by
  have h₁ : x< P.length-c := by omega
  have h₂ : x< P.length+R.length-c := by omega
  simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq,List.length_append,
    lemma92OnlinePadReader_slice_prefix P R (by omega : x≤ x+c+1) fit,h₁,h₂]

private theorem lemma92OnlinePadReader_fullHits_iff (S : List Label) (A : List Bool) (u v : Label) (c j : ℕ) :
    lemma92OnlinePadReader_fullHits S A u v c j = true ↔ ∃ x ∈ trigOcc S A u c v, x+c=j := by simp [lemma92OnlinePadReader_fullHits]

private theorem lemma92OnlinePadReader_reader_signals (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (first : Bool) (P X : List Label) (r : Fin (c+2)) (whole : S=P++X)
    (ann : ∀ j ≤ S.length, A.getD j false = boundary first (S.take j)) :
    readPadded u v marker c (P.foldl (triggerRead u c) (triggerStart c first)) r X =
      padSignals c marker (lemma92OnlinePadReader_fullHits S A u v c) P.length r X := by
  induction X generalizing P r with
  | nil => rfl
  | cons a xs ih =>
    have decomp : S=(P++[a])++xs := by simp [whole,List.append_assoc]
    have e : triggerHit u v c (P.foldl (triggerRead u c) (triggerStart c first)) a =
        lemma92OnlinePadReader_fullHits S A u v c P.length := by
      apply Bool.eq_iff_iff.mpr
      rw [trigger_online P A u v a c first (by
        intro j hj
        rw [ann j (by simp [whole]; omega),whole,List.take_append_of_le_length hj]),
        lemma92OnlinePadReader_fullHits_iff]
      constructor
      · rintro ⟨x,hx,ex⟩
        rw [decomp]
        exact ⟨x,(lemma92OnlinePadReader_active_prefix (P++[a]) xs A u v c x (by simp; omega)).mpr hx,ex⟩
      · rintro ⟨x,hx,ex⟩
        rw [decomp] at hx
        exact ⟨x,(lemma92OnlinePadReader_active_prefix (P++[a]) xs A u v c x (by simp; omega)).mp hx,ex⟩
    simp only [padSignals,readPadded,e]
    have tail_eq := ih (P++[a]) (padEmit c marker a (lemma92OnlinePadReader_fullHits S A u v c P.length) r).2 decomp
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,zero_add] at tail_eq
    rw [tail_eq]
    rfl

theorem readPadded_eq_pad (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (first : Bool) (hne : u≠v)
    (ann : ∀ j ≤ S.length, A.getD j false = boundary first (S.take j)) :
    let p := readPadded u v marker c (triggerStart c first) (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  have e := lemma92OnlinePadReader_reader_signals S A u v marker c first [] S (padResidue c (-1)) (by simp) ann
  simp only [List.foldl_nil, List.length_nil] at e
  dsimp only
  rw [e]
  exact padSignals_eq_pad S A u v marker c hne _ (fun j _ => lemma92OnlinePadReader_fullHits_iff S A u v c j)

theorem readPadded_of_following (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (hne : u≠v)
    (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default)) :
    let p := readPadded u v marker c (triggerStart c (A.getD 0 false)) (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  apply readPadded_eq_pad _ _ _ _ _ _ _ hne
  intro j hj
  cases j with
  | zero => simp [boundary]
  | succ j =>
    rw [follows (j+1) (by omega) hj]
    simp [boundary,List.getLast?_take,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j< S.length)]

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

/- Stage.FusedLevel -/
section
namespace ExactPatternStream.ImplementationProof
variable {I D B : Type}

theorem pad_reset (c : ℕ) : (padResidue c (-1)).val=c+1 := by
  change ((-1:ℤ)%((c:ℤ)+2)).toNat=c+1
  rw [show (-1:ℤ)=(c:ℤ)+1-((c:ℤ)+2) by ring,Int.sub_emod_right,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem fused_countdown (c : ℕ) (init : D) (step : D→Label→D) (finish : D→B)
    (marker a : Label) (hit : Bool) (r : Fin (c+2)) (d : D) :
    (fusedPacket c init step finish marker a hit r.val d).remaining=(padEmit c marker a hit r).2.val := by
  cases hit with
  | true => exact (pad_reset c).symm
  | false =>
    obtain ⟨n,hn⟩:=r
    cases n with
    | zero => exact (pad_reset c).symm
    | succ n =>
      change n=((((n+1:ℕ):ℤ)-1)%((c:ℤ)+2)).toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

end ExactPatternStream.ImplementationProof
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

/- Stage.ExpandWindows -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem pad_as_expand {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) :
    (pad S C u c v z).1=expand S (padRho S C u c v) z := by
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let H:=expand S r z
  have lh : H.length=r S.length := by simp [H,expand]
  change W=H
  apply List.ext_getElem ((pad_sizes S C u v z c hne).1.trans lh.symm)
  intro j hj hk
  change j< W.length at hj
  suffices W.getD j z=H.getD j z by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using this
  by_cases hit : ∃ k< S.length,r k=j
  · obtain ⟨k,hi,rfl⟩:=hit
    exact (copied_symbol S C u v z c k hne hi).trans (expand_eq S r z (rho_strict ..) hi).symm
  have he:=expand_other S r z j (fun k hk e => hit ⟨k,hk,e⟩)
  apply Eq.trans _ he.symm
  by_contra! h
  exact hit (pad_support S C u v z c hne hz j h)

theorem erase_before {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (hq : q≤ S.length) :
    erase ((expand S r z).take (r q)) z=S.take q := by
  induction q with
  | zero => simp [h0,erase]
  | succ q ih =>
    have hlt : q< S.length := hq
    have he:=position_split S r hr z q hlt
    rw [prefix_split _ (r q) (r (q+1)) (hr.monotone (by omega)),he,List.take_succ_eq_append_getElem hlt]
    have hh:=ih hlt.le
    have hne : S[q]≠z := by intro e; exact hz (e ▸ List.getElem_mem hlt)
    simpa [erase,List.filter_append,List.filter_cons,List.filter_replicate,hne] using congrArg (· ++ [S[q]]) hh

end ExactPatternStream.SoundProof
end

/- Stage.OnlineChunkDomain -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem padded_chunk_source {σ m : ℕ} (S : List ParseTree) (A : List Bool) (u v : Label)
    (c i w : ℕ) (hne : u≠v) (fresh : Label.marker i∉labels S)
    (coded : ∀ t∈S,Coded σ m i t.label) (X : List Label)
    (mem : X∈chunks id (pad (labels S) A u c v (.marker i)).1 (c+2)) :
    let g:=c+2
    let Z:=payload S A i w u c v
    X.length=g ∧ (∀ x∈X, Coded σ m i x) ∧
      ∃ q : ℕ, X=(slice Z (q*g) ((q+1)*g)).map (fun a=> a.2.label) := by
  let Z:=payload S A i w u c v
  let H:=paddedNodes S A i w u c v
  let W:=(pad (labels S) A u c v (.marker i)).1
  let g:=c+2
  have ph : labels H=W := padded_labels S A u v c i w hne fresh
  have zh : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
  have zw : Z.map (fun a=> a.2.label)=W := by
    rw [←ph,←zh]
    simp [labels,List.map_map,Function.comp_def]
  change X∈(List.range (W.length/g)).map (fun q=> id (slice W (q*g) ((q+1)*g))) at mem
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp mem
  have span : (q+1)*g≤ W.length := (Nat.mul_le_mul_right g (List.mem_range.mp hq)).trans (Nat.div_mul_le_self _ _)
  change (slice W (q*g) ((q+1)*g)).length=g ∧ (∀ x∈slice W (q*g) ((q+1)*g), Coded σ m i x) ∧ _
  refine ⟨?_,?_,q,?_⟩
  · simp [slice,Nat.succ_mul] at span ⊢; omega
  · intro x hx
    have hw : x∈W := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    rw [←ph] at hw
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hw
    exact expand_coded σ m i w S _ coded t ht
  · change slice W (q*g) ((q+1)*g)=_
    simp [←zw,slice,Z,g]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineParentCorrect -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem canonical_chunks {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    let keyLen:=L.g*levelBits σ P.length L.i
    let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
    ∀ (S : List ParseTree) (A : List Bool), ((S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT)) →
      ∀ X ∈ chunks id (pad (labels S) A L.u L.c L.v (.marker L.i)).1 L.g,
        ev.run (levelSeed ω L.i keyLen) X=seededF ω L.i L.u L.v L.c X := by
  let L:=lvl (seededBuild P T ω) j
  have computes:=(Classical.choose_spec (GroupReader.parent_evaluator (σ:=σ) (m:=P.length)
    L.i L.c T.length L.u L.v)).2
  dsimp only
  have idx : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j hj.le).1
  have coded := levels_coded P T ω hm j hj.le
  change (∀ t∈L.P,Coded σ P.length j t.label) ∧ (∀ t∈L.T,Coded σ P.length j t.label) at coded
  rw [←idx] at coded
  have sh : BothShapes L := reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj.le
  have hne : L.u≠L.v := (adjacent (seededF ω) (rawStr P) (rawStr T) j hj).distinct
  intro S A side X mem
  have valid : Label.marker L.i∉labels S ∧ (∀ t∈S, Coded σ P.length L.i t.label) := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨sh.1.noMarkers _,coded.1⟩
    · exact ⟨sh.2.noMarkers _,coded.2⟩
  obtain ⟨hl,hc,q,xq⟩:=padded_chunk_source S A L.u L.v L.c L.i L.w hne valid.1 valid.2 X mem
  have dom := reachable_payload_domain P T ω hm hmn hn j hj q S A side
  have cnts : X.map (cntOf σ P.length)=payloadCounterInputs σ P.length L S A q := by
    rw [xq]
    simp [payloadCounterInputs,List.map_map,Function.comp_def]
  have allc : ∀ a∈X,IsCounter (kCnt σ P.length) (cntOf σ P.length a) := by
    intro a ha
    apply dom.1
    change cntOf σ P.length a∈payloadCounterInputs σ P.length L S A q
    rw [←cnts]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have cap : ((X.map (cntOf σ P.length)).map val).sum≤ T.length := by rw [cnts]; exact dom.2
  exact computes ω X hl hc allc cap

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterSlotWidth -/
section
namespace ExactPatternStream.CounterProof

theorem counter_slot_width_fit (k n m σ : ℕ) (hmn : m ≤ n) (hσ : σ ≤ n^k) :
    let w := (2*(64*(k+1)+33))*ell n
    slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w := by
  let e := ell n
  let w := (2*(64*(k+1)+33))*e
  have ePos : 1 ≤ e := le_max_left _ _
  have nFit : n+1 ≤ 2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let b := (k+1)*e
  have nBound : n ≤ 2^b := by
    exact (Nat.le_of_succ_le nFit).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have sBound : σ ≤ 2^b := by
    calc
      σ ≤ n^k := hσ
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_of_succ_le nFit) _
      _ ≤ 2^b := by
        rw [←pow_mul,Nat.mul_comm e k]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have total : m+σ ≤ 2^(b+1) := by rw [pow_succ]; omega
  have big : bigL σ m ≤ 8*(b+1) := by
    unfold bigL
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow total)
  have prec : kCnt σ m ≤ 4*bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1<2)).le
  have exponent : Nat.clog 2 (Nat.log 2 n+1) ≤ e :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right (Nat.log_le_self 2 n) 1).trans nFit)
  have wf : w=128*b+66*e := by dsimp [w,b]; ring
  have extra : e+1 ≤ w := by omega
  change slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w
  constructor
  · unfold slotBits
    omega
  · have nBelow : n < 2^e := nFit
    calc
      2*n < 2*2^e := Nat.mul_lt_mul_of_pos_left nBelow (by decide)
      _ = 2^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) extra

end ExactPatternStream.CounterProof
end

/- Stage.SweepPassControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof SoundProof
open PackedRAM (run_written_mono)

private theorem lemma92SweepPassControl_finish_control {D B : Type} {w c : ℕ} (m : ℕ→BitVec w)
    (init : D) (step : D→Label→D) (finish : D→B) (marker a : Label)
    (hit : Bool) (r : Fin (c+2)) (d : D)
    (hr : m 20=BitVec.ofNat w r.val) (hh : m 14=MachineProof.bitWord w hit)
    (hc : m 3=BitVec.ofNat w c) (one : m 8=1) (fit : c+1<2^w) :
    let p:=fusedPacket c init step finish marker a hit r.val d
    let z:=regEval sweepFinishOps m
    z 21=BitVec.ofNat w p.padding ∧ z 22=MachineProof.bitWord w p.complete.isSome ∧
      z 23=BitVec.ofNat w p.remaining := by
  let zero:=m 8-((m 20 ^^^ (m 20-m 20))/(m 20 ^^^ (m 20-m 20)))
  let closed:=m 14+(m 8-m 14)*zero
  have z0 : zero=MachineProof.bitWord w (decide (r.val=0)) := by
    have fits : r.val<2^w:=by have := r.isLt;omega
    have iff0 : m 20=0 ↔ r.val=0 := by
      rw [hr]
      constructor
      · intro eq
        simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] using congrArg BitVec.toNat eq
      · rintro eq;rw [eq];rfl
    have hb : decide (m 20=0) = decide (r.val=0) := decide_eq_decide.mpr iff0
    exact (show zero=MachineProof.bitWord w (decide (m 20=0)) by
      simpa [zero,one,eqWord] using eqWord_correct (m 20) 0).trans (congrArg (MachineProof.bitWord w) hb)
  have values :
      regEval sweepFinishOps m 21=m 14*m 20 ∧ regEval sweepFinishOps m 22=closed ∧
      regEval sweepFinishOps m 23=closed*(m 3+m 8)+(m 8-closed)*(m 20-m 8) := by
    exact ⟨rfl,rfl,rfl⟩
  dsimp only
  rw [values.1,values.2.1,values.2.2]
  dsimp only [closed]
  rw [z0,hh,one,hc,hr]
  obtain ⟨n,hn⟩:=r
  cases hit <;> cases n <;>
    simp [fusedPacket,MachineProof.bitWord,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem sweep_pass_control {D B : Type} {σ m i w c : ℕ} (Q : Program) (ω : ℕ→BitVec w)
    (cfg : Config w) (site : ∀ j< sweepControlOps.length,
      Q[cfg.pc+j]?=sweepControlOps[j]?.map Assignment.instr)
    (u v a marker : Label) (q : TriggerState c) (r : Fin (c+2))
    (init : D) (step : D→Label→D) (finish : D→B) (d : D)
    (cu : Coded σ m i u) (cv : Coded σ m i v) (ca : Coded σ m i a)
    (bits : levelBits σ m i≤ w) (fit : c+1<2^w)
    (x : cfg.mem 0=packedLabelWord w σ m i a)
    (left : cfg.mem 1=packedLabelWord w σ m i u) (right : cfg.mem 2=packedLabelWord w σ m i v)
    (count : cfg.mem 3=BitVec.ofNat w c) (len : cfg.mem 4=BitVec.ofNat w q.1.val)
    (active : cfg.mem 5=MachineProof.bitWord w q.2) (au : cfg.mem 6=MachineProof.bitWord w (alphaOf u))
    (aa : cfg.mem 7=MachineProof.bitWord w (alphaOf a)) (one : cfg.mem 8=1)
    (res : cfg.mem 20=BitVec.ofNat w r.val) :
    let hit:=triggerHit u v c q a
    let q':=triggerRead u c q a
    let p:=fusedPacket c init step finish marker a hit r.val d
    let z:=run Q ω cfg sweepControlOps.length
    z.pc=cfg.pc+sweepControlOps.length ∧ z.input=cfg.input ∧ z.output=cfg.output ∧
    z.coinPos=cfg.coinPos ∧ z.mem 4=BitVec.ofNat w q'.1.val ∧ z.mem 5=MachineProof.bitWord w q'.2 ∧
    z.mem 14=MachineProof.bitWord w hit ∧ z.mem 21=BitVec.ofNat w p.padding ∧
    z.mem 22=MachineProof.bitWord w p.complete.isSome ∧ z.mem 23=BitVec.ofNat w p.remaining ∧
    (∀ j,24≤ j → z.mem j=cfg.mem j) ∧
    ∀ t≤ sweepControlOps.length,(run Q ω cfg t).written⊆cfg.written∪Finset.range 24 := by
  let mid:=regEval triggerOps cfg.mem
  let post:=regEval sweepFinishOps mid
  have untouched (j : ℕ) (hj : j∉regCells triggerOps) : mid j=cfg.mem j :=
    regEval_preserves _ _ _ hj
  obtain ⟨len',active',hit'⟩:=trigger_registers cfg.mem q u v a
    (by rw [x,left];exact packed_label_eq_iff ca cu bits)
    (by rw [x,right];exact packed_label_eq_iff ca cv bits)
    count len active au aa one fit
  have suffix:=lemma92SweepPassControl_finish_control mid init step finish marker a (triggerHit u v c q a) r d
    ((untouched 20 (by decide)).trans res) hit' ((untouched 3 (by decide)).trans count)
    ((untouched 8 (by decide)).trans one) fit
  obtain ⟨loc,mem,inp,out,coin,writes⟩:=reg_circuit Q ω sweepControlOps cfg site
  have compose : regEval sweepControlOps cfg.mem=post := by
    simp [sweepControlOps,regEval,List.foldl_append,mid,post]
  have keep (j : ℕ) (hj : j∉regCells sweepFinishOps) : post j=mid j := regEval_preserves _ _ _ hj
  dsimp only
  rw [mem,compose]
  refine ⟨loc,inp,out,coin,(keep 4 (by decide)).trans len',(keep 5 (by decide)).trans active',
    (keep 14 (by decide)).trans hit',suffix.1,suffix.2.1,suffix.2.2,?_,?_⟩
  · intro j hj
    apply (keep j _).trans (untouched j _)
    all_goals
      intro hit
      exact (Nat.not_lt_of_ge hj) (Finset.mem_range.mp ((by decide : _⊆Finset.range 24) hit))
  · intro t ht
    apply (run_written_mono Q ω cfg ht).trans
    rw [writes]
    exact Finset.union_subset_union_right (by decide)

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

theorem sweep_control_middle_zero {w c base pos g : ℕ} {a b : ℕ→BitVec w}
    (q : TriggerState c) (r : ℕ) (room : 3*g+1≤ w)
    (fits : q.1.val<2^g)
    (set : ∀ j,readBit b base j=if pos≤ j ∧ j< pos+(3*g+1)
      then (sweepControlWord w g q.1.val q.2 r).getLsbD (j-pos) else readBit a base j) :
    ∀ j< g,readBit b base (pos+(g+1)+j)=false := by
  have cap : 2*q.1.val+q.2.toNat<2^(g+1):=by
    rw [Nat.pow_succ];have hi : q.2.toNat≤1:=by cases q.2 <;> decide
    omega
  have add : BitVec.ofNat w (q.1.val+q.1.val)+MachineProof.bitWord w q.2 =
      BitVec.ofNat w (2*q.1.val+q.2.toNat):=by
    cases q.2 <;> simp [Nat.two_mul,BitVec.ofNat_add,MachineProof.bitWord]
  intro j hj
  let k:=g+1+j
  have kw : k< w:=by dsimp [k];omega
  have small : k< g+g+1:=by dsimp [k];omega
  have lo : (2*q.1.val+q.2.toNat).testBit k=false:=
    Nat.testBit_lt_two_pow (cap.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  rw [set,if_pos (by omega),show pos+(g+1)+j-pos=k by dsimp [k];omega,sweepControlWord,add,
    BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
  simp only [BitVec.getLsbD_ofNat,kw,small,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_or,Bool.true_and,lo]

end ExactPatternStream.MachineProof
end

/- Stage.CounterStackGroupTrace -/
section
namespace ExactPatternStream.CounterProof

theorem slots_layout {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) :
    (slotsOf t s).1.length = t ∧
      (∀ d ∈ (slotsOf t s).1, d < 2 ^ slotBits k N) ∧
      (slotsOf t s).2 < 2 ^ slotBits k N := by
  induction t with
  | zero => exact ⟨rfl, by simp [slotsOf], digit_bounded _⟩
  | succ t ih =>
    obtain ⟨x,s⟩ := s
    obtain ⟨len,fields,root⟩ := ih s
    refine ⟨congrArg Nat.succ len, ?_, root⟩
    intro d hd
    rcases List.mem_cons.mp hd with head | tail
    · subst d
      cases x with
      | none => exact pow_pos (by decide) _
      | some a => exact digit_bounded a
    · exact fields d tail

end ExactPatternStream.CounterProof
end

/- Stage.TrainingPayloadOrdinal -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem expanded_arrival_child (S : List ParseTree) (A : List Bool)
    (i w : ℕ) (u : Label) (c : ℕ) (v : Label) (ne : u≠v) (k : ℕ) (hk : k< S.length)
    (offset : ℕ) :
    let ρ:=padRho (labels S) A u c v
    let Z:=payload S A i w u c v
    offset< ρ (k+1)-ρ k →
      ∃ h : ρ k+offset< Z.length,
        (Z[ρ k+offset]'h).2=if offset=0 then S[k] else .padding i w := by
  intro ρ Z inside
  let marker:=ParseTree.padding i w
  have mono : StrictMono ρ:=rho_strict .. 
  have before : ρ k+offset< ρ (k+1):=by omega
  have last:=mono.monotone (show k+1≤ S.length from hk)
  obtain ⟨_,len,proj⟩:=payload_spec S A i w u c v ne
  change Z.map Prod.snd=expand S ρ marker at proj
  change Z.length=(expand S ρ marker).length at len
  have atPos : ρ k+offset< Z.length:=by simpa only [len,expand,List.length_map,List.length_range] using before.trans_le last
  refine ⟨atPos,?_⟩
  have same:=congrArg (fun xs : List ParseTree=> xs.getD (ρ k+offset) marker) proj
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem atPos,
    Option.map_some,Option.getD_some] at same
  by_cases zero : offset=0
  · subst offset
    simp only [Nat.add_zero,if_true] at same ⊢
    have eq:=expand_eq S ρ marker mono hk
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some] using same.trans eq
  · rw [if_neg zero]
    apply same.trans
    apply expand_other
    intro j _ eq
    by_cases left : j≤ k
    · have :=mono.monotone left
      omega
    · have :=mono.monotone (show k+1≤ j by omega)
      omega

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineArrivalPosition -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92OnlineArrivalPosition_erase_reader (u v z : Label) (c : ℕ) (S : List Label) (fresh : z∉S)
    (q : TriggerState c) (r : Fin (c+2)) :
    erase (readPadded u v z c q r S).1 z=S := by
  induction S generalizing q r with
  | nil => rfl
  | cons a S ih =>
    have ne : a≠z:=by intro e;exact fresh (by simp [e])
    have rest : z∉S:=by intro m;exact fresh (List.mem_cons_of_mem _ m)
    cases hit:triggerHit u v c q a with
    | false => simpa [readPadded,hit,padEmit,erase,ne] using ih rest (triggerRead u c q a) (padResidue c ((r.val:ℤ)-1))
    | true => simpa [readPadded,hit,padEmit,erase,List.filter_append,List.filter_replicate,ne] using ih rest (triggerRead u c q a) (padResidue c (-1))

private theorem lemma92OnlineArrivalPosition_same_boundary (z : Label) (xs ys : List Label) (a b : Label) (tail rest : List Label)
    (ha : a≠z) (hb : b≠z) (whole : xs++a::tail=ys++b::rest)
    (counts : (erase xs z).length=(erase ys z).length) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have eq : a=y:=(List.cons.inj whole).1
      subst y
      simp [erase,ha] at counts
  | cons x xs ih =>
    cases ys with
    | nil =>
      have eq : x=b:=(List.cons.inj whole).1
      subst x
      simp [erase,hb] at counts
    | cons y ys =>
      obtain ⟨rfl,cut⟩:=List.cons.inj whole
      have eq : (erase xs z).length=(erase ys z).length:=by
        by_cases same : x=z <;> simpa [erase,same] using counts
      simp [ih ys cut eq]

theorem reader_arrival_position (S : List Label) (A : List Bool) (u v z : Label) (c : ℕ) (hne : u≠v)
    (fresh : z∉S) (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default))
    (k : ℕ) (hk : k≤ S.length) :
    let q:=triggerStart c (A.getD 0 false)
    let r:=padResidue c (-1)
    (readPadded u v z c q r (S.take k)).1.length=padRho S A u c v k := by
  intro q r
  let ρ:=padRho S A u c v
  let X:=expand S ρ z
  let ys:=(readPadded u v z c q r (S.take k)).1
  have full : (readPadded u v z c q r S).1=X:=
    (congrArg Prod.fst (readPadded_of_following S A u v z c hne follows)).trans (pad_as_expand S A u v z c hne fresh)
  have Xlen : X.length=ρ S.length:=by simp [X,expand]
  by_cases endPos : k=S.length
  · subst k;rw [List.take_length,full];exact Xlen
  have live : k< S.length:=by omega
  have mono : StrictMono ρ:=rho_strict ..
  have raw : S[k]≠z:=by intro h;exact fresh (h ▸ List.getElem_mem live)
  have before : ρ k< X.length:=Xlen ▸ mono live
  have copied : X[ρ k]=S[k]:=by
    have eq : X.getD (ρ k) z=S.getD k z:=expand_eq S ρ z mono live
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem before,List.getElem?_eq_getElem live,Option.getD_some] using eq
  let cur:=(S.take k).foldl (padNext u v c) (q,r)
  have split:=congrArg Prod.fst (readPadded_append u v z c (S.take k) (S.drop k) q r)
  change (readPadded u v z c q r (S.take k++S.drop k)).1=ys++(readPadded u v z c cur.1 cur.2 (S.drop k)).1 at split
  rw [List.take_append_drop,full,List.drop_eq_getElem_cons live] at split
  obtain ⟨rest,rem⟩ : ∃ rest, X=ys++(S[k]::rest):=by
    cases hit:triggerHit u v c cur.1 S[k] <;> simp [readPadded,hit,padEmit,List.append_assoc] at split <;> exact ⟨_,split⟩
  have h0 : ρ 0=0:=by dsimp [ρ,padRho];cases trigOcc S A u c v <;> simp [padShift]
  have left : erase ys z=S.take k:=lemma92OnlineArrivalPosition_erase_reader u v z c (S.take k) (fun h=> fresh (List.mem_of_mem_take h)) q r
  have right:=erase_before S ρ z k mono h0 fresh hk
  have atX:=List.take_append_drop (ρ k) X
  rw [List.drop_eq_getElem_cons before,copied] at atX
  have eq:=lemma92OnlineArrivalPosition_same_boundary z ys (X.take (ρ k)) S[k] S[k] rest (X.drop (ρ k+1)) raw raw (rem.symm.trans atX.symm)
    (congrArg List.length (left.trans right.symm))
  simpa only [List.length_take,Nat.min_eq_left before.le] using eq

theorem reader_arrival_span (S : List Label) (A : List Bool) (u v z : Label) (c : ℕ) (hne : u≠v)
    (fresh : z∉S) (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default))
    (k : ℕ) (hk : k< S.length) :
    let ρ:=padRho S A u c v
    let q:=triggerStart c (A.getD 0 false)
    let r:=padResidue c (-1)
    let cur:=(S.take k).foldl (padNext u v c) (q,r)
    ρ (k+1)=ρ k+1+(if triggerHit u v c cur.1 S[k] then cur.2.val else 0) := by
  intro ρ q r cur
  have prev:=reader_arrival_position S A u v z c hne fresh follows k hk.le
  have next:=reader_arrival_position S A u v z c hne fresh follows (k+1) hk
  change _=ρ k at prev
  change _=ρ (k+1) at next
  rw [←next,List.take_succ_eq_append_getElem hk,readPadded_append,List.length_append,prev]
  change ρ k+(readPadded u v z c cur.1 cur.2 [S[k]]).1.length=_
  cases hit:triggerHit u v c cur.1 S[k] <;> simp [readPadded,hit,padEmit] <;> omega

end ExactPatternStream.ImplementationProof
end

/- Stage.ArrivalGroupCursor -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92ArrivalGroupCursor_step_residue (c : ℕ) (r : Fin (c+2)) :
    (padResidue c ((r.val:ℤ)-1)).val=(if r.val=0 then c+1 else r.val-1) := by
  have e:=fused_countdown c () (fun _ _=>()) (fun _=>()) .guard .guard false r ()
  cases h:r.val with
  | zero => simpa only [h,Nat.cast_zero,zero_sub,if_true,neg_mul,one_mul] using pad_reset c
  | succ n =>
    simpa [padEmit,fusedPacket,h] using e.symm

theorem reader_group_cursor (S : List Label) (u v z : Label) (c : ℕ) (first : Bool) (k : ℕ) (hk : k≤ S.length) :
    let q:=triggerStart c first
    let r:=padResidue c (-1)
    let cur:=(S.take k).foldl (padNext u v c) (q,r)
    let used:=(readPadded u v z c q r (S.take k)).1.length
    used%(c+2)+cur.2.val=c+1 := by
  intro q r cur used
  induction k with
  | zero => simpa [cur,used,r,readPadded] using pad_reset c
  | succ k ih =>
    have live : k< S.length:=hk
    let old:=(S.take k).foldl (padNext u v c) (q,r)
    let pre:=(readPadded u v z c q r (S.take k)).1.length
    have sum : pre%(c+2)+old.2.val=c+1:=ih live.le
    have cstep : cur=padNext u v c old S[k]:=by
      change (S.take (k+1)).foldl (padNext u v c) (q,r)=_
      rw [List.take_succ_eq_append_getElem live,List.foldl_append];rfl
    have ustep : used=pre+(readPadded u v z c old.1 old.2 [S[k]]).1.length:=by
      change (readPadded u v z c q r (S.take (k+1))).1.length=_
      rw [List.take_succ_eq_append_getElem live,readPadded_append,List.length_append]
    rw [cstep,ustep]
    cases hit:triggerHit u v c old.1 S[k] with
    | true =>
      simp only [padNext,readPadded,hit,padEmit,if_true,List.nil_append,List.append_nil,List.length_cons,
        List.length_replicate,pad_reset]
      rw [←Nat.mod_add_mod]
      rw [show pre%(c+2)+(old.2.val+1)=c+2 by omega,Nat.mod_self,zero_add]
    | false =>
      simp only [padNext,readPadded,hit,padEmit,Bool.false_eq_true,if_false,List.append_nil,List.length_cons,
        List.length_nil,zero_add,lemma92ArrivalGroupCursor_step_residue]
      rw [←Nat.mod_add_mod]
      by_cases done : old.2.val=0
      · rw [if_pos done,show pre%(c+2)+1=c+2 by omega,Nat.mod_self,zero_add]
      · rw [if_neg done,Nat.mod_eq_of_lt (show pre%(c+2)+1< c+2 by omega)]
        omega

theorem reader_canonical_group_cursor (S : List Label) (A : List Bool) (u v z : Label) (c : ℕ) (hne : u≠v)
    (fresh : z∉S) (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default))
    (k : ℕ) (hk : k≤ S.length) :
    let ρ:=padRho S A u c v
    let cur:=(S.take k).foldl (padNext u v c) (triggerStart c (A.getD 0 false),padResidue c (-1))
    ρ k%(c+2)+cur.2.val=c+1 ∧ (ρ k/(c+2))*(c+2)+(c+1-cur.2.val)=ρ k := by
  intro ρ cur
  have actual:=reader_group_cursor S u v z c (A.getD 0 false) k hk
  have pos:=reader_arrival_position S A u v z c hne fresh follows k hk
  dsimp only at pos actual
  rw [pos] at actual
  change ρ k%(c+2)+cur.2.val=c+1 at actual
  refine ⟨actual,?_⟩
  rw [show c+1-cur.2.val=ρ k%(c+2) by omega,Nat.mul_comm,Nat.div_add_mod]

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedCounterGroup -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92EmittedCounterGroup_aligned_slice_size {α : Type*} (Z : List α) (g q : ℕ) (hg : 0< g) :
    (slice Z (q*g) ((q+1)*g)).length =
      if q< Z.length/g then g else if q=Z.length/g then Z.length%g else 0 := by
  simp only [slice,List.length_take,List.length_drop,Nat.succ_mul,Nat.add_sub_cancel_left]
  split_ifs with full last
  · have inside := (Nat.le_div_iff_mul_le hg).mp (Nat.succ_le_of_lt full)
    rw [Nat.succ_mul] at inside
    omega
  · subst q
    have eqn := Nat.div_add_mod Z.length g
    rw [Nat.mul_comm g] at eqn
    have rest := Nat.mod_lt Z.length hg
    omega
  · have past : Z.length< q*g := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
    omega

theorem emitted_counter_group_length {F : GroupHash} {L D : Level}
    (h : Adjacent F L D) (σ m q : ℕ) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) :
    let Z := payload S A L.i L.w L.u L.c L.v
    let xs := payloadCounterInputs σ m L S A q
    xs.length=(if q< parents.length then L.c+2 else if q=parents.length then Z.length%(L.c+2) else 0) ∧
      (xs.length=L.c+2 ↔ q< parents.length) := by
  intro Z xs
  have plen : parents.length=Z.length/(L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have p := h.next.pat
      change D.P=chunks _ Z (L.c+2) at p
      simp only [p,chunks,List.length_map,List.length_range]
    · have t := h.next.txt
      change D.T=chunks _ Z (L.c+2) at t
      simp only [t,chunks,List.length_map,List.length_range]
  have hlen : xs.length=(if q< Z.length/(L.c+2) then L.c+2
      else if q=Z.length/(L.c+2) then Z.length%(L.c+2) else 0) := by
    change ((slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map
      (fun a=> cntOf σ m a.2.label)).length=_
    rw [List.length_map]
    exact lemma92EmittedCounterGroup_aligned_slice_size Z (L.c+2) q (by omega)
  simp only [←plen] at hlen
  refine ⟨hlen,?_⟩
  by_cases yes : q< parents.length
  · exact ⟨fun _=> yes,fun _=> by simpa only [if_pos yes] using hlen⟩
  · have short : xs.length< L.c+2 := by
      by_cases last : q=parents.length
      · have eqn : xs.length=Z.length%(L.c+2) := by
          simpa only [if_neg yes,if_pos last] using hlen
        exact eqn ▸ Nat.mod_lt _ (by omega)
      · have eqn : xs.length=0 := by simpa only [if_neg yes,if_neg last] using hlen
        omega
    exact ⟨fun eqn=> False.elim ((Nat.ne_of_lt short) eqn),fun hq=> False.elim (yes hq)⟩

theorem reachable_emitted_counter_domain {σ : ℕ} (P T : List (Fin σ))
    (ω : Seeds σ P.length) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) (q : ℕ) :
    let B := seededBuild P T ω
    let L := lvl B j
    let D := lvl B (j+1)
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
      q< parents.length →
      let xs := payloadCounterInputs σ P.length L S A q
      xs.length=L.c+2 ∧ (∀ z∈xs,IsCounter (kCnt σ P.length) z) ∧ (xs.map val).sum≤ T.length := by
  intro B L D S A parents side emitted xs
  have adj : Adjacent (seededF ω) L D := adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  refine ⟨(emitted_counter_group_length adj σ P.length q S A parents side).2.mpr emitted,?_⟩
  exact reachable_payload_domain P T ω hm hmn hn j hj q S A
    (side.imp (fun s=>⟨s.1,s.2.1⟩) (fun s=>⟨s.1,s.2.1⟩))

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedParentWord -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof MachineProof SoundProof CompletenessProof DynBrooks

theorem emitted_label_fields {σ m : ℕ} (seed : Seeds σ m) {L D : Level}
    (adj : Adjacent (seededF seed) L D) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T))
    (q : ℕ) (hit : q< parents.length) :
    let Z := payload S A L.i L.w L.u L.c L.v
    let group := (slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map (fun pair=> pair.2.label)
    let result := seededF seed L.i L.u L.v L.c group
    (parents[q]).label=.node result.1 result.2.1 result.2.2 := by
  let Z := payload S A L.i L.w L.u L.c L.v
  have eqn : parents=chunks (parentNode (seededF seed) L.i L.u L.v L.c) Z (L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact adj.next.pat
    · exact adj.next.txt
  subst parents
  simp only [chunks,List.getElem_map,List.getElem_range,parentNode,ParseTree.label,Z]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterPackedAlphaInput -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM GroupReader

private theorem lemma92CounterPackedAlphaInput_alphaSelect_bit {w : ℕ} (b : Bool) (x y : BitVec w) :
    lemma92CounterPackedAlphaInput_alphaSelect (MachineProof.bitWord w b) x y = if b then x else y := by
  cases b <;> simp [lemma92CounterPackedAlphaInput_alphaSelect,MachineProof.bitWord,BitVec.sub_add_cancel]

private theorem lemma92CounterPackedAlphaInput_minus_bit {w : ℕ} (b : Bool) :
    1-MachineProof.bitWord w b = MachineProof.bitWord w (!b) := by cases b <;> simp [MachineProof.bitWord]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem prepare_packed_alpha {w σ m i : ℕ} (mem : ℕ → BitVec w) (x u v : Label)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (fit : levelBits σ m i ≤ w)
    (arriving : mem 37=packedLabelWord w σ m i x)
    (first : mem 44=packedLabelWord w σ m i u) (second : mem 45=packedLabelWord w σ m i v)
    (level : (mem 40).toNat=i) (size : (mem 39).toNat=σ) (width : (mem 46).toNat=levelBits σ m i) :
    let d := regEval packedAlphaInputOps mem
    d 0=MachineProof.bitWord w (alphaOf x) ∧ d 1=MachineProof.bitWord w (decide (x=u)) ∧
    d 2=MachineProof.bitWord w (decide (x=v)) ∧ d 3=MachineProof.bitWord w (decide (x=.marker i)) ∧
    d 4=mem 4 ∧ d 5=mem 5 := by
  let d := regEval packedAlphaInputOps mem
  let rz := eqWord (mem 40) 0
  let shifted := (1:BitVec w) <<< (mem 46-1).toNat
  let marker := lemma92CounterPackedAlphaInput_alphaSelect rz (mem 39+1) shifted
  have positive : 0 < levelBits σ m i := by
    cases i with
    | zero => exact Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < σ+2)
    | succ => simp [levelBits]
  have hw := positive.trans_le fit
  have unit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have rzero : mem 40=0 ↔ i=0 := by rw [←BitVec.toNat_inj,level]; rfl
  have flag : rz=MachineProof.bitWord w (decide (i=0)) := by simp only [rz,eqWord_correct,rzero]
  have larg : (1 : BitVec w) ≤ mem 46 := by rw [BitVec.le_def,unit,width]; exact positive
  have shift : (mem 46-1).toNat=levelBits σ m i-1 := by rw [BitVec.toNat_sub_of_le larg,width,unit]
  have sig : mem 39+1=BitVec.ofNat w (σ+1) := by rw [←size,BitVec.ofNat_add]; simp
  have mark : marker = packedLabelWord w σ m i (.marker i) := by
    simp only [marker,flag,lemma92CounterPackedAlphaInput_alphaSelect_bit,sig,shifted,shift,packed_marker_word w σ m i fit,decide_eq_true_eq]
  have equal (p : Label) (hp : Coded σ m i p) :
      eqWord (packedLabelWord w σ m i x) (packedLabelWord w σ m i p)=MachineProof.bitWord w (decide (x=p)) := by
    simp only [eqWord_correct,packed_label_eq_iff xGood hp fit]
  have e3 : eqWord (mem 37) marker=MachineProof.bitWord w (decide (x=.marker i)) := by
    rw [arriving,mark]; exact equal _ (Coded.marker _)
  have h0 : d 0=lemma92CounterPackedAlphaInput_alphaSelect rz (1-eqWord (mem 37) marker) (mem 37 &&& 1) := by
    simp [d,packedAlphaInputOps,eqOps,regEval,Assignment.apply,RegOp.eval,lemma92CounterPackedAlphaInput_alphaSelect,eqWord,marker,rz,shifted]
  have h1 : d 1=eqWord (mem 37) (mem 44) := rfl
  have h2 : d 2=eqWord (mem 37) (mem 45) := rfl
  have h3 : d 3=eqWord (mem 37) marker := by
    simp [d,packedAlphaInputOps,eqOps,regEval,Assignment.apply,RegOp.eval,lemma92CounterPackedAlphaInput_alphaSelect,eqWord,marker,rz,shifted]
  refine ⟨?_,h1.trans (by rw [arriving,first]; exact equal _ uGood),
    h2.trans (by rw [arriving,second]; exact equal _ vGood),h3.trans e3,rfl,rfl⟩
  change d 0=MachineProof.bitWord w (alphaOf x)
  rw [h0,e3,lemma92CounterPackedAlphaInput_minus_bit,flag,lemma92CounterPackedAlphaInput_alphaSelect_bit,arriving]
  simpa only [decide_eq_true_eq] using packed_alpha_source xGood fit

end ExactPatternStream.MachineProof
end

/- Stage.CounterTrainedLabels -/
section
namespace ExactPatternStream.SoundProof

private theorem lemma92CounterTrainedLabels_training_values (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree)
    (A C : List Bool) (RP RT sP sT : List ParseTree) :
    let B := buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j < topIndex B, let L := lvl B j
      L.u=(labels L.P).getD 1 default ∧ L.v=(labels L.P).getD (L.c+1) default := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs
    · simp [topIndex]
    · simp [topIndex]
    · intro j hj
      cases j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j =>
        apply ih
        simp only [topIndex,List.length_cons] at hj ⊢
        omega

theorem trained_labels_coded {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1 ≤ P.length) (j : ℕ) (active : j < topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    Coded σ P.length L.i L.u ∧ Coded σ P.length L.i L.v := by
  intro L
  have trained := lemma92CounterTrainedLabels_training_values (seededF seed) ((rawStr P).length+2) 0 1 _ _ _ _ [] [] [] [] j active
  change L.u=(labels L.P).getD 1 default ∧ L.v=(labels L.P).getD (L.c+1) default at trained
  have valid := (levels_coded P T seed hm j (Nat.le_of_lt active)).1
  have index : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j (Nat.le_of_lt active)).1
  have span : L.c+2 ≤ L.P.length := (adjacent (seededF seed) (rawStr P) (rawStr T) j active).span
  have len : (labels L.P).length=L.P.length := by simp [labels]
  have lookup (a : ℕ) (h : a < (labels L.P).length) :
      Coded σ P.length L.i ((labels L.P).getD a default) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some,index]
    obtain ⟨z,hz,eqn⟩ := List.mem_map.mp (List.getElem_mem h : (labels L.P)[a] ∈ labels L.P)
    rw [←eqn]
    exact valid z hz
  exact ⟨trained.1 ▸ lookup 1 (by omega),trained.2 ▸ lookup (L.c+1) (by omega)⟩

end ExactPatternStream.SoundProof
end

/- Stage.CounterArrivalIndex -/
section
namespace ExactPatternStream.ImplementationProof
open CompletenessProof

theorem aligned_child_cut {α β : Type*} (f : α→β) (Z : List α) (g r : ℕ)
    (positive : 0< g) (live : r< Z.length) :
    let q := r/g
    let i := r%g
    let xs := (slice Z (q*g) ((q+1)*g)).map f
    i< xs.length ∧ xs.length≤ g ∧ xs[i]?=some (f Z[r]) ∧
      xs=xs.take i++f Z[r]::xs.drop (i+1) := by
  intro q i xs
  have split : q*g+i=r := Nat.div_add_mod' r g
  have limit : i< g := Nat.mod_lt r positive
  have size : xs.length=min g (Z.length-q*g) := by
    simp [xs,slice,Nat.succ_mul]
  have valid : i< xs.length := by rw [size]; omega
  have elt : xs[i]=f Z[r] := by
    simp only [xs,slice,List.getElem_map,List.getElem_take,List.getElem_drop]
    simp only [split]
  refine ⟨valid,by omega,by rw [List.getElem?_eq_getElem valid,elt],?_⟩
  rw [←elt,←List.drop_eq_getElem_cons valid,List.take_append_drop]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterPackedArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM

theorem arriving_label_coded {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) → Coded σ P.length L.i (Z[r]'hr).2.label := by
  intro L S A side Z r hr
  have ind : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j hj.le).1
  have coded := levels_coded P T seed hm j hj.le
  change (∀ t∈L.P, Coded σ P.length j t.label) ∧ (∀ t∈L.T, Coded σ P.length j t.label) at coded
  rw [←ind] at coded
  have legal : ∀ t∈S, Coded σ P.length L.i t.label := by
    rcases side with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact coded.1
    · exact coded.2
  have hz : Z[r]∈Z := List.getElem_mem hr
  exact expand_coded σ P.length L.i L.w S _ legal _ (List.of_mem_zip hz).2

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassLaneWork -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem lane_state_step {b : ℕ} (u v marker : Label) (c : ℕ) (item : LeafItem)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (q : TriggerState c) (r : Fin (c+2)) (d : Fin b→Bool) (x : Label) :
    let f:=laneStage u v marker c item init step finish (packLane q r.val d)
    let out:=fusedPacket c init step finish marker x (triggerHit u v c q x) r.val d
    f.update f.state x=(packLane (triggerRead u c q x) out.remaining out.state.1,out.padding,out.complete.map Prod.fst) := by
  have dec : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
    Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
  have unpack : (fun j : Fin b=>(List.ofFn d).getD j.val false)=d := by
    funext j; simp [List.getD_eq_getElem?_getD,j.isLt]
  simp only [laneStage,packLane,dec,Prod.mk.eta,unpack]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem payload_label_list (L : Level) (S : List ParseTree) (A : List Bool) (ne : L.u≠L.v)
    (fresh : Label.marker L.i∉labels S) :
    (payload S A L.i L.w L.u L.c L.v).map (fun a=> a.2.label)=
      (pad (labels S) A L.u L.c L.v (.marker L.i)).1 := by
  have zs := (payload_spec S A L.i L.w L.u L.c L.v ne).2.2
  have ph:=padded_labels S A L.u L.v L.c L.i L.w ne fresh
  rw [←ph,←zs]
  simp [labels,List.map_map,Function.comp_def]

theorem packet_group_parent {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (active : i< topIndex (seededBuild P T s)) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let D:=lvl B (i+1)
    let g:=L.c+2
    let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
    let rowSeed:=levelSeed s L.i (g*levelBits σ P.length L.i)
    ∀ (S : List ParseTree) (A : List Bool) (parent : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parent=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parent=D.T) →
      ∀ q, (emitted : q< parent.length) →
      let work:=(counterChildLabels L S A q).foldl ev.step (ev.init rowSeed)
      .node (ev.out work).1 (ev.out work).2.1 (ev.out work).2.2=parent[q].label := by
  intro B L D g ev rowSeed S A parent side q emitted work
  have adj : Adjacent (seededF s) L D:=adjacent (seededF s) (rawStr P) (rawStr T) i active
  have fresh : Label.marker L.i∉labels S := by
    have sh:=reachable_shape (seededF s) (rawStr P) (rawStr T) i active.le
    rcases side with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact sh.1.noMarkers _
    · exact sh.2.noMarkers _
  let Z:=payload S A L.i L.w L.u L.c L.v
  let W:=(pad (labels S) A L.u L.c L.v (.marker L.i)).1
  have zw : Z.map (fun a=> a.2.label)=W := payload_label_list L S A adj.distinct fresh
  have span : parent.length=Z.length/g := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have hp:=adj.next.pat
      change D.P=chunks _ Z g at hp
      simp [hp,chunks]
    · have ht:=adj.next.txt
      change D.T=chunks _ Z g at ht
      simp [ht,chunks]
  have qlt : q< W.length/g := by rw [←zw,List.length_map,←span];exact emitted
  have mem : counterChildLabels L S A q∈chunks id W g := by
    apply List.mem_map.mpr
    refine ⟨q,List.mem_range.mpr qlt,?_⟩
    rw [←zw]
    simp [counterChildLabels,slice,Z,g]
  have out:=canonical_chunks P T s hm mn twice i active S A
    (side.imp (fun e=>⟨e.1,e.2.1⟩) (fun e=>⟨e.1,e.2.1⟩)) _ mem
  have label:=emitted_label_fields s adj S A parent side q emitted
  exact (congrArg (fun z : List Bool×(ℕ×ℕ)×Bool=> Label.node z.1 z.2.1 z.2.2) out).trans label.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassCanonicalLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem marker_fold {D : Type} (step : D→Label→D) (z : Label) (r : ℕ) (d : D) :
    addMarkers step z r d=(List.replicate r z).foldl step d := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ];exact ih _

theorem unfinished_lane_update {σ m : ℕ} (s : Seeds σ m) (n : ℕ) (L : Level) (q : TriggerState L.c)
    (r : Fin (L.c+2)) (known : List Label) (x : Label) :
    let e:=canonicalParent σ m L.i L.c n L.u L.v
    let t:=e.init (levelSeed s L.i ((L.c+2)*levelBits σ m L.i))
    let hit:=triggerHit L.u L.v L.c q x
    let complete:=hit || decide (r.val=0)
    let count:=if hit then r.val else 0
    let buf:=known++(x::List.replicate count (.marker L.i))
    let result:=e.out (buf.foldl e.step t)
    let f:=unfinishedLane s n L q r known
    let next:=padNext L.u L.v L.c (q,r) x
    let out:=f.update f.state x
    out.2.1=count ∧ out.2.2=(if complete then some (.node result.1 result.2.1 result.2.2) else none) ∧
      {f with state:=out.1}=unfinishedLane s n L next.1 next.2 (if complete then [] else known++[x]) := by
  intro e t hit complete count buf result f next out
  let finish (work : Fin e.bits→Bool):=let z:=e.out work;Label.node z.1 z.2.1 z.2.2
  let d:=known.foldl e.step t
  let packet:=fusedPacket L.c t e.step finish (.marker L.i) x hit r.val d
  have stepEq:out=(packLane (triggerRead L.u L.c q x) packet.remaining packet.state.1,packet.padding,packet.complete.map Prod.fst) := by
    exact lane_state_step L.u L.v (.marker L.i) L.c (.padding L.w) t e.step finish q r d x
  have rem : packet.remaining=next.2.val := by
    have val:=fused_countdown L.c t e.step finish (.marker L.i) x hit r d
    have same : next.2=(padEmit L.c (.marker L.i) x hit r).2 := by
      cases yes:triggerHit L.u L.v L.c q x <;> simp [hit,next,padNext,padEmit,yes]
    exact val.trans (congrArg Fin.val same.symm)
  rw [stepEq]
  dsimp only [Prod.fst,Prod.snd]
  rw [rem]
  cases hhit:hit with
  | true =>
    simp [count,complete,hhit,packet,fusedPacket,buf,result,marker_fold,List.foldl_append,finish,d,
      unfinishedLane,f,next,padNext,hit,e,t] <;> rfl
  | false =>
    cases hrem:r.val with
    | zero => simp [count,complete,hhit,hrem,packet,fusedPacket,buf,result,List.foldl_append,finish,d,unfinishedLane,f,next,padNext,hit,e,t] <;> rfl
    | succ k => simp [count,complete,hhit,hrem,packet,fusedPacket,buf,result,List.foldl_append,finish,d,unfinishedLane,f,next,padNext,hit,e,t] <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionDormantRecords -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem SavedProjectionAt.park {w d b base jobs frames : Nat} {c : Config w} {s : ProjectionParserWords}
    (saved : SavedProjectionAt c d b base jobs frames s) : DormantProjectionAt c d b base jobs frames s :=
  ⟨c,saved,by intros; rfl⟩

theorem DormantProjectionAt.during {w d b base jobs frames : Nat} {c e : Config w} {s : ProjectionParserWords}
    (stored : DormantProjectionAt c d b base jobs frames s)
    (stable : ∀ j,frames ≤ j → j < jobs+(d+1)*(4*hashQ b+2) → readBit e.mem base j=readBit c.mem base j) :
    DormantProjectionAt e d b base jobs frames s := by
  obtain ⟨old,image,prior⟩:=stored
  exact ⟨old,image,fun j lo hi=>(stable j lo hi).trans (prior j lo hi)⟩

end ExactPatternStream.HashProof
end

/- Stage.LongChildRecordImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM SoundProof HashProof CounterProof

theorem long_child_record_prefix {w base start σ m i c : ℕ} (a z : Config w) :
    let h:=countHashBits σ m i c
    let b:=levelBits σ m i
    ∀ (s old : Fin h→Bool) (u v : Fin b→Bool) (q : TriggerState c) (res rem : Fin (c+2)),
    let front:=counterRecordPrefix h b c s old u v q res rem
    let work:=fun x : Fin h=> readBit z.mem base (start+h+x.val)
    HeaderImage a base start front → childProjectionEnd σ m i c start≤ start+2*h →
    (∀ bit, (bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
        bit< start+front.length → readBit z.mem base bit=readBit a.mem base bit) →
    HeaderImage z base start (counterRecordPrefix h b c s work u v q res rem) := by
  intro h b s old u v q res rem front work image fits frame
  let tail:=List.ofFn u ++ List.ofFn v ++ counterField (Nat.clog 2 (2*(c+2))) (2*q.1.val+q.2.toNat) ++
    counterField (Nat.clog 2 (c+2)) res.val ++ counterField (Nat.clog 2 (c+2)) rem.val
  have flat (f : Fin h→Bool) : counterRecordPrefix h b c s f u v q res rem=
      List.ofFn s++(List.ofFn f++tail) := by simp only [counterRecordPrefix,tail,List.append_assoc]
  rw [flat]
  rw [show front=List.ofFn s++(List.ofFn old++tail) from flat old] at image
  have length : front.length=2*h+tail.length := by simp only [front,flat,List.length_append,List.length_ofFn];omega
  obtain ⟨seed,rest⟩:=(header_image_append_iff a _ _).mp image
  obtain ⟨_,extra⟩:=(header_image_append_iff a _ _).mp rest
  simp only [List.length_ofFn] at extra
  apply (header_image_append_iff z _ _).mpr
  rw [List.length_ofFn]
  refine ⟨?_,(header_image_append_iff z _ _).mpr ⟨?_,?_⟩⟩
  · intro l hl
    have inside : l< h := by simpa only [List.length_ofFn] using hl
    apply (frame _ (.inl (by change start+l< start+h;omega)) (by rw [length];omega)).trans (seed l hl)
  · intro l hl
    have inside : l< h := by simpa only [List.length_ofFn] using hl
    simp [List.getElem?_ofFn,inside,work]
  · simp only [List.length_ofFn]
    intro l hl
    exact (frame _ (.inr (by omega)) (by rw [length];omega)).trans (extra l hl)

theorem long_child_record_image {w base start σ m i c width : ℕ} (a z : Config w) :
    let h:=countHashBits σ m i c
    let b:=levelBits σ m i
    ∀ (s old : Fin h→Bool) (u v : Fin b→Bool) (q : TriggerState c) (res rem : Fin (c+2))
      (before after : List ℕ) (tail : List Bool),
    let front:=counterRecordPrefix h b c s old u v q res rem
    let stack:=start+front.length
    let work:=fun x : Fin h=> readBit z.mem base (start+h+x.val)
    after.length=before.length →
    HeaderImage a base start (front++(counterFields width before++tail)) →
    SlotsAt z.mem base stack width after → childProjectionEnd σ m i c start≤ start+2*h →
    (∀ bit, (bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
      (bit< stack ∨ stack+before.length*width≤ bit) → readBit z.mem base bit=readBit a.mem base bit) →
    HeaderImage z base start (counterRecordPrefix h b c s work u v q res rem++(counterFields width after++tail)) := by
  intro h b s old u v q res rem before after tail front stack work size image slots fit frame
  have fixed : (counterRecordPrefix h b c s work u v q res rem).length=front.length := by
    simp only [front,counter_record_prefix_length]
  have large : start+2*h≤ stack := by
    dsimp only [stack,front]
    rw [counter_record_prefix_length]
    omega
  obtain ⟨head,body⟩:=(header_image_append_iff a _ _).mp image
  obtain ⟨_,flags⟩:=(header_image_append_iff a _ _).mp body
  apply (header_image_append_iff z _ _).mpr
  refine ⟨long_child_record_prefix a z s old u v q res rem head fit (fun bit out ht=> frame bit out (.inl ht)),?_⟩
  rw [fixed]
  apply (header_image_append_iff z _ _).mpr
  refine ⟨(counter_fields_image z _).mpr slots,?_⟩
  rw [counter_fields_length,size]
  rw [counter_fields_length] at flags
  intro l hl
  have ge : stack+before.length*width≤ start+front.length+before.length*width+l := Nat.le_add_right .. 
  exact (frame _ (.inr (fit.trans (large.trans (by omega)))) (.inr ge)).trans (flags l hl)

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterLoadTrained -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof

theorem trained_words_at {w base off h u c : ℕ} (a : Config w)
    (seed hash : Fin h → Bool) (first second : BitVec w)
    (tr : Fin (c+2) × Bool) (r q : Fin (c+2)) (tail : List Bool)
    (image : HeaderImage a base off (counterRecordPrefix h u c seed hash
      (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r q ++ tail)) :
    SlotsAt a.mem base (off+2*h) u [first.toNat,second.toNat] := by
  let pre := List.ofFn seed ++ List.ofFn hash
  let rest := counterField (Nat.clog 2 (2*(c+2))) (2*tr.1.val+tr.2.toNat) ++
    counterField (Nat.clog 2 (c+2)) r.val ++ counterField (Nat.clog 2 (c+2)) q.val ++ tail
  have all : HeaderImage a base off (pre ++ (counterFields u [first.toNat,second.toNat] ++ rest)) := by
    simpa [counterRecordPrefix,pre,rest,counterField,counterFields,List.append_assoc] using image
  obtain ⟨_,suffix⟩ := (header_image_append_iff a pre _).mp all
  have sz : pre.length=2*h := by simp [pre]; omega
  rw [sz] at suffix
  exact (counter_fields_image a _).mp ((header_image_append_iff a _ rest).mp suffix).1

set_option maxHeartbeats 800000 in

theorem load_trained_words {Q : Program} {w base off width entry : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (u v : BitVec w) (pc : c.pc=entry)
    (code : ∀ j < 36,Q[entry+j]?=loadTrainedCode[j]?)
    (image : SlotsAt c.mem base off width [u.toNat,v.toNat])
    (uFits : u.toNat < 2^width) (vFits : v.toNat < 2^width) (safe : 47 ≤ base)
    (hw : 0 < w) (fit : width ≤ w) (cursor : off+width < 2^w) (cap : base+(off+width)/w+1 < 2^w)
    (position : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width) :
    let d := run Q tape c 36
    d.pc=entry+36 ∧ d.mem 44=u ∧ d.mem 45=v ∧ (d.mem 46).toNat=width ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i ∉ (Finset.range 11∪{44,45,46}:Finset ℕ), d.mem i=c.mem i) ∧
    ∀ t ≤ 36,(run Q tape c t).written ⊆ c.written∪(Finset.range 11∪{44,45,46}) := by
  let touched : Finset ℕ := Finset.range 11∪{44,45,46}
  have small : getFieldCells ⊆ Finset.range 11 := by decide
  have cells : getFieldCells ⊆ touched := small.trans Finset.subset_union_left
  have first (j : ℕ) (hj : j < 16) : Q[entry+j]?=getFieldCode[j]? := by
    rw [code j (by omega)]
    simp only [loadTrainedCode,List.append_assoc,List.getElem?_append_left (show j < getFieldCode.length from hj)]
  have get1 := inline_packed_field_read first tape c pc hw fit position word area field (by omega)
    ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_add_right off width)) base) 1).trans_lt cap)
  obtain ⟨pcA,inpA,outA,coinA,bitsA,keepA,usedA⟩ := get1
  let a := run Q tape c 16
  have uAt : a.mem 7=u := (slot_read_exact _ image uFits _ bitsA).trans (by simp)
  have copy (j : ℕ) (hj : j < 3) :
      Q[a.pc+j]?=saveTrainedFirstOps[j]?.map Assignment.instr := by
    rw [show a.pc=entry+16 from pcA,Nat.add_assoc,code (16+j) (by omega)]
    interval_cases j <;> rfl
  obtain ⟨pcB,mB,inB,outB,coinB,usedB⟩ := reg_circuit Q tape saveTrainedFirstOps a copy
  let b := run Q tape a 3
  change b.mem=regEval saveTrainedFirstOps a.mem at mB
  have addrB : (b.mem 1).toNat = off+width := by
    rw [mB]
    change (a.mem 1+a.mem 4).toNat=_
    rw [BitVec.toNat_add,show a.mem 1=c.mem 1 from keepA 1 (by decide),
      show a.mem 4=c.mem 4 from keepA 4 (by decide),position,field,Nat.mod_eq_of_lt cursor]
  have savedB : b.mem 44=u := by rw [mB]; change (a.mem 7 ||| a.mem 7)=u; simpa using uAt
  have widthB : (b.mem 46).toNat=width := by
    rw [mB]
    change (a.mem 4 ||| a.mem 4).toNat=width
    simpa only [BitVec.or_self,show a.mem 4=c.mem 4 from keepA 4 (by decide)] using field
  have lowB (i : ℕ) (hi : i ∉ ({1,44,46}:Finset ℕ)) : b.mem i=a.mem i := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [mB]
    simp [saveTrainedFirstOps,regEval,Assignment.apply,Function.update_of_ne,hi.1,hi.2.1,hi.2.2]
  have heap (j : ℕ) : readBit b.mem base j=readBit c.mem base j := by
    have ge := safe.trans (Nat.le_add_right base (j/w))
    unfold readBit
    rw [lowB,keepA]
    · exact fun h=>(Nat.not_lt_of_ge (show 11 ≤ base+j/w by omega)) (Finset.mem_range.mp (small h))
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have second (j : ℕ) (hj : j < 16) : Q[entry+19+j]?=getFieldCode[j]? := by
    rw [Nat.add_assoc,code (19+j) (by omega)]
    interval_cases j <;> rfl
  have pcB' : b.pc=entry+19 := pcB.trans (congrArg (·+3) pcA)
  have next := slots_same (b:=b.mem) _ image.2 (fun j _=> heap j)
  obtain ⟨pcE,inE,outE,coinE,bitsE,keepE,usedE⟩ := inline_packed_field_read second tape b pcB' hw fit
    addrB (by rw [lowB 2 (by decide),keepA 2 (by decide)]; exact word)
    (by rw [lowB 3 (by decide),keepA 3 (by decide)]; exact area)
    (by rw [lowB 4 (by decide),keepA 4 (by decide)]; exact field) (by omega) cap
  let e := run Q tape b 16
  have vAt : e.mem 7=v := (slot_read_exact [] next vFits _ bitsE).trans (by simp)
  let d := e.assign 45 v
  have final : step Q tape e=d := by
    have inst : Q[entry+35]?=some (.bor 45 7 7) := code 35 (by decide)
    rw [step,show e.pc=entry+35 from pcE,inst]
    simp [d,vAt]
  have total : run Q tape c 36=d := by
    change run Q tape c (16+(3+(16+1)))=_
    rw [run_add,run_add,run_succ]; exact final
  have ba : b.written ⊆ c.written∪touched := usedB.le.trans (Finset.union_subset
    ((usedA 16 le_rfl).trans (Finset.union_subset_union_right cells))
    ((by decide : regCells saveTrainedFirstOps ⊆ touched).trans Finset.subset_union_right))
  have ea := (usedE 16 le_rfl).trans (Finset.union_subset ba (cells.trans Finset.subset_union_right))
  dsimp only
  rw [total]
  refine ⟨congrArg (·+1) pcE,?_,?_,?_,inE.trans (inB.trans inpA),outE.trans (outB.trans outA),
    coinE.trans (coinB.trans coinA),?_,?_⟩
  · exact (show d.mem 44=e.mem 44 from rfl).trans ((keepE 44 (by decide)).trans savedB)
  · simp [d,Config.assign]
  · exact (congrArg BitVec.toNat (show d.mem 46=b.mem 46 from keepE 46 (by decide))).trans widthB
  · intro i hi
    have nc : i ∉ getFieldCells := fun h=> hi (cells h)
    have n45 : i ≠ 45 := by
      intro h
      subst i
      exact hi (by decide)
    have nB : i ∉ ({1,44,46}:Finset ℕ) := fun h=> hi ((by decide : ({1,44,46}:Finset ℕ) ⊆ touched) h)
    change Function.update e.mem 45 v i=c.mem i
    exact (Function.update_of_ne n45 _ _).trans ((keepE i nc).trans ((lowB i nB).trans (keepA i nc)))
  · intro t ht
    apply (run_written_mono Q tape c ht).trans
    rw [total]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by decide : 45 ∈ touched),ea⟩

end ExactPatternStream.CounterProof
end

/- Stage.CounterTrainedAddress -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof

theorem trained_address {Q : Program} {w σ m i c start : ℕ} (tape : ℕ → BitVec w) (a : Config w)
    (code : ∀ j < 6,Q[a.pc+j]?=trainedAddressOps[j]?.map Assignment.instr)
    (ptr : a.mem 1=BitVec.ofNat w start) (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2)))
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m))
    (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (labelSize : (a.mem 36).toNat=levelBits σ m i)
    (room : start+2*countHashBits σ m i c < 2^w) :
    let d := run Q tape a 6
    d.pc=a.pc+6 ∧ (d.mem 1).toNat=start+2*countHashBits σ m i c ∧
    (d.mem 4).toNat=levelBits σ m i ∧ d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
    (∀ j ∉ ({1,4,9}:Finset ℕ),d.mem j=a.mem j) ∧ d.written=a.written∪{1,4,9} := by
  obtain ⟨loc,mem,inp,out,coin,wr⟩ := reg_circuit Q tape trainedAddressOps a code
  let d := run Q tape a 6
  change d.mem=regEval trainedAddressOps a.mem at mem
  have index : (d.mem 1).toNat=start+2*countHashBits σ m i c := by
    rw [mem]
    change (a.mem 1+a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)).toNat=_
    rw [ptr,scale,depth,root,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,
      ←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
    have size : start+(340*hashB σ m)*(Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+
        Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))=start+2*countHashBits σ m i c := by
      unfold countHashBits; ring
    rw [size,Nat.mod_eq_of_lt room]
  have field : (d.mem 4).toNat=levelBits σ m i := by
    rw [mem]; change (a.mem 36 ||| a.mem 36).toNat=_; simpa using labelSize
  refine ⟨loc,index,field,inp,out,coin,?_,wr.trans (congrArg (a.written ∪ ·)
    (by decide : regCells trainedAddressOps=({1,4,9}:Finset ℕ)))⟩
  intro j h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rw [show (run Q tape a 6).mem=regEval trainedAddressOps a.mem from mem]
  simp [trainedAddressOps,regEval,Assignment.apply,Function.update_of_ne,h.1,h.2.1,h.2.2]

end ExactPatternStream.CounterProof
end

/- Stage.CounterReadTrainedRecord -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof SoundProof

private theorem lemma92CounterReadTrainedRecord_packed_label_fits_field {w σ m i : ℕ} {x : Label}
    (legal : Coded σ m i x) (fit : levelBits σ m i ≤ w) :
    (packedLabelWord w σ m i x).toNat < 2^levelBits σ m i := by
  rw [packedLabelWord,BitVec.toNat_setWidth_of_le ((code_width legal).trans_le fit),←code_width legal]
  exact (BitVec.ofBoolListBE _).isLt

theorem read_trained_record {Q : Program} {w σ m i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (u v : Label)
    (site : ∀ j < 42,Q[a.pc+j]?=trainedRecordCode[j]?)
    (legalU : Coded σ m i u) (legalV : Coded σ m i v) (safe : 47 ≤ base) (hw : 0 < w) :
    let h := countHashBits σ m i count
    let width := levelBits σ m i
    let pos := start+2*h
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r q : Fin (count+2)) (tail : List Bool),
      HeaderImage a base start (counterRecordPrefix h width count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r q ++ tail) →
      width ≤ w → pos+width < 2^w → base+(pos+width)/w+1 < 2^w →
      a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
      a.mem 10=BitVec.ofNat w (Nat.clog 2 (count+2)) →
      a.mem 34=BitVec.ofNat w (340*hashB σ m) → a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) →
      (a.mem 36).toNat=width →
      let d := run Q tape a 42
      d.pc=a.pc+42 ∧ d.mem 44=first ∧ d.mem 45=second ∧ (d.mem 46).toNat=width ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j ∉ (Finset.range 11∪{44,45,46}:Finset ℕ), d.mem j=a.mem j) ∧
      ∀ t ≤ 42,(run Q tape a t).written ⊆ a.written∪(Finset.range 11∪{44,45,46}) := by
  intro h width pos first second seed hash tr r q tail encoded fit cursor cap ptr word heap depth scale root size
  let touched : Finset ℕ := Finset.range 11∪{44,45,46}
  have addrCode (j : ℕ) (hj : j < 6) : Q[a.pc+j]?=trainedAddressOps[j]?.map Assignment.instr := by
    rw [site j (by omega)]
    simp only [trainedRecordCode,List.getElem?_append_left (show j < (trainedAddressOps.map Assignment.instr).length from hj),List.getElem?_map]
  have readCode (j : ℕ) (hj : j < 36) : Q[a.pc+6+j]?=loadTrainedCode[j]? := by
    rw [Nat.add_assoc,site (6+j) (by omega),trainedRecordCode,List.getElem?_append_right
      (show (trainedAddressOps.map Assignment.instr).length ≤ 6+j from Nat.le_add_right 6 j)]
    simp only [show (trainedAddressOps.map Assignment.instr).length=6 from rfl,Nat.add_sub_cancel_left]
  let b := run Q tape a 6
  obtain ⟨pc,addr,field,inp,out,coin,frame,writes⟩ := trained_address tape a addrCode ptr depth
    scale root size ((Nat.le_add_right pos width).trans_lt cursor)
  have image := trained_words_at a seed hash first second tr r q tail encoded
  have slots : SlotsAt b.mem base pos width [first.toNat,second.toNat] := by
    apply slots_same _ image
    intro j _
    unfold readBit
    rw [frame]
    have large := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨done,uAt,vAt,wAt,in',out',coin',keep,used⟩ := load_trained_words tape b first second pc readCode slots
    (lemma92CounterReadTrainedRecord_packed_label_fits_field legalU fit) (lemma92CounterReadTrainedRecord_packed_label_fits_field legalV fit) safe hw fit cursor cap
    addr ((congrArg BitVec.toNat (frame 2 (by decide))).trans word)
    ((congrArg BitVec.toNat (frame 3 (by decide))).trans heap) field
  have affected : ({1,4,9}:Finset ℕ) ⊆ touched := by decide
  have initial : b.written ⊆ a.written∪touched := writes.le.trans (Finset.union_subset_union_right affected)
  have endCharge := (used 36 le_rfl).trans (Finset.union_subset initial Finset.subset_union_right)
  dsimp only
  rw [show 42=6+36 by rfl,run_add]
  refine ⟨done,uAt,vAt,wAt,in'.trans inp,out'.trans out,coin'.trans coin,
    fun j hj=>(keep j hj).trans (frame j (fun h=> hj (affected h))),?_⟩
  intro t ht
  exact (run_written_mono Q tape a ht).trans (by rw [run_add]; exact endCharge)

end ExactPatternStream.CounterProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

theorem emitted_child_word_bounds {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length) (hn : 3≤ T.length)
    (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let g := L.c+2
    let n := T.length
    levelBits σ P.length L.i≤ w ∧ hashB σ P.length≤ w ∧ slotBits (kCnt σ P.length) n+1≤ w ∧
    n<2^w ∧ 4*P.length<2^w ∧ 2*Nat.clog 2 g<2^w := by
  intro L g n
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have f0 := (MachineProof.seeded_label_word_fits exponent n P.length σ L.i hmn hn short nonempty alphabet).trans word
  have f1 := (MachineProof.seeded_label_word_fits exponent n P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  have hash : hashB σ P.length≤ w := by simp [levelBits] at f1; omega
  have slot := (counter_slot_width_fit exponent n P.length σ hmn alphabet).1.trans word
  have size : L.P.length≤ P.length+1 := by
    simpa [L,seededBuild,rawStr] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have ar : g≤ n+1 := (adjacent (seededF seed) (rawStr P) (rawStr T) j live).span.trans
    (size.trans (Nat.succ_le_succ hmn))
  have low : Nat.clog 2 g≤ g := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ep := MainProof.ell_pos n
  have four : 4*ell n≤ w := (Nat.mul_le_mul_right (ell n) (show 4≤2*(64*(exponent+1)+33) by omega)).trans word
  have cap : n+1≤2^ell n := MainProof.lt_pow_ell n
  have big : 4*(n+1)<2^w := by
    calc
      4*(n+1)≤4*2^ell n := Nat.mul_le_mul_left _ cap
      _ = 2^(ell n+2) := by rw [Nat.pow_add,Nat.mul_comm]
      _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨f0,hash,slot,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.LongPersistentChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

theorem long_child_counter_length (save entry : ℕ) : (longChildCounterCode save entry).length=763 := by
  have p : (childProjectionCode (entry+48)).length=480 := rfl
  have dec : (counterDispatchCode (entry+576)).length=15 := rfl
  have push : (stackChildCode (entry+591) (entry+715) 10 11).length=124 := rfl
  have cp (s d : ℕ) : (childBankCopy s d).length=48 := by simp [childBankCopy]
  simp only [longChildCounterCode,protectedChildCode,List.length_append,p,dec,push,cp]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassMeaning -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

theorem counter_child_inputs_map (σ m : ℕ) (L : Level) (S : List ParseTree) (A : List Bool) (q : ℕ) :
    (counterChildLabels L S A q).map (cntOf σ m)=payloadCounterInputs σ m L S A q := by
  simp [counterChildLabels,payloadCounterInputs,List.map_map,Function.comp_def]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildInitialize -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof ImplementationProof SoundProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem start_group_from_seed_field {P : Program} {w L b base seeds cap entry : ℕ}
    (site : ProjectionGroupStartAt P entry) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=entry)
    (seed : HSeed L b)
    (im : ProjectionSeedsAt a base seeds (hashQ b) (counterSeedRow seed))
    (ordinary : 4 ≤ b) (wide : 4*hashQ b+2 ≤ w) (safe : 58 ≤ base)
    (seedFits : hashQ b*(2*hashRounds L b) ≤ cap)
    (workFits : hashRounds L b*(4*hashQ b+2)+4*hashQ b+(hashRounds L b+1)*(4*hashQ b+2) ≤ cap)
    (endFits : seeds+cap+cap < 2^w) (heapFits : base+(seeds+cap+cap)/w+1 < 2^w)
    (seedBase : (a.mem 24).toNat=seeds) :
    let d:=hashRounds L b
    let q:=hashQ b
    let frames:=seeds+cap
    let offset:=frames+d*(4*q+2)
    let jobs:=frames+(d*(4*q+2)+4*q)
    let row:=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val))
    let region:=SeedCells w base jobs frames d q∪regCells emptyParserOps∪pauseLabelCells base offset w
    JobLoopRegs a d q base jobs frames (hashPrime b) →
    ∃ t,let z:=run P ω a t
      z.pc=entry+149 ∧ SavedProjectionAt z d b base jobs frames ((0,0),initWords row) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,j < frames ∨ jobs+(d+1)*(4*q+2) ≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ j∉region,z.mem j=a.mem j) ∧ ∀ h ≤ t,(run P ω a h).written ⊆ a.written∪region := by
  intro d q frames offset jobs row region args
  have qq : 2 ≤ q := by dsimp [q,hashQ]; omega
  have hw : 3 ≤ w := by change 4*q+2 ≤ w at wide; omega
  have sl:=seed_limits_for_payload hw wide (by omega : 38 ≤ base) (hashPrime_prime b).pos
    (prime_interval b ordinary).2 seedFits workFits endFits heapFits
  have mul : hashPrime b*hashPrime b ≤ 2^w := calc
    _ ≤ 2^q*2^q := Nat.mul_le_mul (prime_interval b ordinary).2 (prime_interval b ordinary).2
    _ = 2^(q+q) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change 4*q+2 ≤ w at wide; omega)
  have limits : ProjectionLimits w d b base jobs frames :=
    ⟨sl.apart,ordinary,wide,by omega,mul,sl.count,sl.jobEnd,sl.jobCap,sl.frameEnd,sl.frameCap⟩
  obtain ⟨n,loc,heap,inE,outE,coinE,saved,used⟩:=run_projection_seed_init_framed site.seed ω a pc (counterSeedRow seed) sl (seed_row_modulus seed) im args seedBase
  let e:=run P ω a n
  let f:=run P ω e 2
  have place : ∀ j < emptyParserOps.length,P[e.pc+j]?=emptyParserOps[j]?.map Assignment.instr := by
    intro j hj
    rw [show e.pc=entry+106 from loc]; exact site.empty j hj
  obtain ⟨atF,mem,inF,outF,coinF,wrote⟩:=reg_circuit P ω emptyParserOps e place
  change f.mem=regEval emptyParserOps e.mem at mem
  have preserved (j : ℕ) (outside : j∉regCells emptyParserOps) : f.mem j=e.mem j := by
    rw [mem]; exact regEval_preserves _ _ _ outside
  have other (j : ℕ) (lo : j ≠ 50) (hi : j ≠ 51) : f.mem j=e.mem j :=
    preserved j (by simp [emptyParserOps,regCells,lo,hi])
  have bits (j : ℕ) : readBit f.mem base j=readBit e.mem base j := by
    have high:=safe.trans (Nat.le_add_right base (j/w))
    unfold readBit
    rw [other _ (by omega) (by omega)]
  have rowEq : row=List.ofFn (counterSeedRow seed) := by rw [show row=(List.ofFn seed).map (fun z=>(z.1.val,z.2.val)) from rfl,List.map_ofFn]; rfl
  have init : ProjectionParserAt f d b base jobs frames ((0,0),initWords row) := by
    refine ⟨?_,?_,?_,by change 0 < q-1; omega,show 0 < (2:ℕ)^0 by decide⟩
    · rw [rowEq]
      exact heap.of_saved (fun j hj _ => other _ (by omega) (by omega)) bits
    · rw [mem]; simp [emptyParserOps,regEval,RegOp.eval,Assignment.apply]
    · rw [mem]; simp [emptyParserOps,regEval,RegOp.eval,Assignment.apply]
  have atF' : f.pc=entry+108 := atF.trans (congrArg (·+2) loc)
  have gap : frames+d*(4*q+2)+4*q ≤ jobs := by dsimp [jobs]; omega
  obtain ⟨atZ,state,inZ,outZ,coinZ,frameZ,keepZ,wrZ⟩:=pause_projection_label site.pause ω f atF'
    ((0,0),initWords row) init limits safe gap (Nat.two_pow_pos q) (Nat.two_pow_pos q)
  have mid : f.written⊆a.written∪region := by
    change f.written=e.written∪regCells emptyParserOps at wrote
    rw [wrote]
    refine Finset.union_subset ((used n le_rfl).1.trans (Finset.union_subset_union_right ?_)) ?_
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have total : run P ω a (n+2+41)=run P ω f 41 := by rw [run_add,run_add P ω a n 2]
  refine ⟨n+2+41,?_⟩
  dsimp only
  rw [total]
  refine ⟨atZ,state,inZ.trans (inF.trans inE),outZ.trans (outF.trans outE),coinZ.trans (coinF.trans coinE),?_,?_,?_⟩
  · intro j away
    have endAt : offset+4*q=jobs := by dsimp [offset,jobs]; omega
    have high : jobs ≤ jobs+(d+1)*(4*q+2) := Nat.le_add_right .. 
    have left : frames ≤ offset := Nat.le_add_right ..
    have outside : OutsideSeedBanks d q frames jobs j := by
      change (j < jobs ∨ jobs+(d+1)*(4*q+2) ≤ j) ∧ (j < frames ∨ offset ≤ j)
      constructor <;> omega
    exact (frameZ j (by change j < offset ∨ offset+4*q ≤ j; omega)).trans ((bits j).trans (saved j outside))
  · intro j hj
    simp only [region,Finset.mem_union,not_or] at hj
    exact (keepZ j hj.2).trans ((preserved j hj.1.2).trans ((used n le_rfl).2.1 j hj.1.1))
  · intro h hh
    have bound:=(wrZ 41 le_rfl).trans (Finset.union_subset mid (Finset.subset_union_right.trans Finset.subset_union_right))
    exact (run_written_mono P ω a hh).trans (total ▸ bound)

end ExactPatternStream.HashProof
end

/- Stage.LongChildScannedRestart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem scanned_fresh_group_append (pre post : Program) :
    ScannedFreshGroupAt (pre++scannedFreshGroupCode pre.length++post) pre.length := by
  let a:=scannedGroupCode
  let b:=(hashRoundCountCode.take 21).map (offsetInstr (pre.length+34))
  let c:=scannedBankOps.map Assignment.instr
  let g:=projectionGroupStartCode (pre.length+65)
  have al:a.length=34 := rfl
  have bl:b.length=21 := rfl
  have cl:c.length=10 := rfl
  have atA:(pre++a).length=pre.length+34 := by rw [List.length_append,al]
  have atB:(pre++a++b).length=pre.length+55 := by rw [List.length_append,atA,bl]
  have atC:(pre++a++b++c).length=pre.length+65 := by rw [List.length_append,atB,cl]
  constructor
  · intro j hj
    simpa only [scannedFreshGroupCode,a,b,c,g,List.append_assoc] using inline_append pre a (b++c++g++post) j (al ▸ hj)
  · have h:=atBoundary_append (pre++a) hashRoundCountCode (c++g++post) 21 (by decide)
    rw [atA] at h
    simpa only [a,b,c,g,scannedFreshGroupCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (g++post) j (cl ▸ hj)
    rw [atB] at h
    simpa only [a,b,c,g,scannedFreshGroupCode,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_group_start_append (pre++a++b++c) post
    rw [atC] at h
    simpa only [a,b,c,g,scannedFreshGroupCode,List.append_assoc] using h

theorem restart_scanned_long_group {w σ m i c base start : ℕ} (pre post : Program)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=pre.length) (safe : 60≤ base) (x : Label)
    (args : LongChildArgs a σ m i c base start x) (fit : ChildProjectionFits w σ m i c base start) :
    let b:=hashB σ m
    let L:=(c+2)*levelBits σ m i
    let h:=countHashBits σ m i c
    let d:=childProjectionDepth σ m i c
    let q:=hashQ b
    let Q:=pre++scannedFreshGroupCode pre.length++post
    ∀ seed : HSeed L b,
      q*(2*d)≤ h → d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ h → base+(start+h+h)/w+1<2^w →
      HeaderImage a base start (List.ofFn (counterRecordSeed (cap:=h) seed)) →
      let row:=(List.ofFn seed).map (fun t=>(t.1.val,t.2.val))
      ∃ clocks,let z:=run Q ω a clocks
        z.pc=pre.length+214 ∧ ParkedChild z σ m i c base start row [] ∧
        z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
        (∀ j,j< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ j →
          readBit z.mem base j=readBit a.mem base j) ∧
        (∀ j,60≤ j → j< base → z.mem j=a.mem j) ∧
        ∀ t≤ clocks,(run Q ω a t).written⊆a.written∪childProjectionCells w σ m i c base start := by
  intro b L h d q Q seed seedFits workFits addr img row
  let R:=childProjectionCells w σ m i c base start
  let site:=scanned_fresh_group_append pre post
  let clean : Config w:={a with written:=∅}
  let f:=run Q ω clean 34
  have pos : 0< b:=by have:=fit.limits.ordinary;dsimp [b];omega
  have atScan : ∀ j<34,Q[clean.pc+j]?=scannedGroupCode[j]? := by rw [show clean.pc=pre.length from pc];exact site.prep
  obtain ⟨pcF,lenF,widthF,ready,_,inF,outF,coinF,frameF,writesF⟩:=prepare_group_from_scanner ω clean atScan
    args.ptr args.word args.heap args.depth args.count args.scale args.root args.wid args.prime fit.alphabet pos
    (by have:=fit.endFit; change start+2*h< _;change start+h+h< _ at this;omega)
    (by have:=fit.key;change 2*(L+b+4)< _ at this;change L< _;omega)
  have fLoc : f.pc=pre.length+34:=pcF.trans (congrArg (·+34) pc)
  obtain ⟨n,pcG,rounds,inG,outG,coinG,frameG,writesG⟩:=inline_hash_round_count site.rounds ω f fLoc lenF widthF fit.key
  let g:=run Q ω f n
  let e:=run Q ω g 10
  have atBanks : ∀ j<10,Q[g.pc+j]?=scannedBankOps[j]?.map Assignment.instr:=by rw [show g.pc=pre.length+55 from pcG];exact site.banks
  obtain ⟨loc,banks,installed,_,inH,outH,coinH,frameH,writesH⟩:=install_scanned_banks ω g (a.mem 37) atBanks
    (ready.saved frameG) rounds fit.limits.wide fit.endFit fit.work
  have landed : e.pc=pre.length+65:=loc.trans (congrArg (·+10) pcG)
  have regE (j : ℕ) (lo : 60≤ j) : e.mem j=a.mem j:=by
    have exc : j∉regCells scannedBankOps:=fun hi=>(Finset.mem_range.mp ((by decide : regCells scannedBankOps⊆Finset.range 60) hi)).not_ge lo
    exact (frameH j exc).trans ((frameG j (by omega)).trans (frameF j (by omega)))
  have heapE (j : ℕ) : readBit e.mem base j=readBit a.mem base j:=by
    unfold readBit;rw [regE _ (safe.trans (Nat.le_add_right base (j/w)))]
  have actual : ProjectionSeedsAt e base start q (counterSeedRow seed) := by
    intro j jh
    have ok : j< h:=jh.trans_le seedFits
    have image:=img j (by simpa using ok)
    apply (heapE _).trans
    simpa only [List.getElem?_eq_getElem (by simpa using ok : j<(List.ofFn (counterRecordSeed (cap:=h) seed)).length),
      List.getElem_ofFn,Option.getD_some,counterRecordSeed] using image
  obtain ⟨u,stop,park,iz,oz,cz,mask,_,used⟩:=start_group_from_seed_field site.runGroup ω e landed seed actual
    fit.limits.ordinary fit.limits.wide (by omega) seedFits workFits fit.endFit addr installed.seed banks
  let z:=run Q ω e u
  have sum : run Q ω clean (34+(n+(10+u)))=z:=by rw [run_add,run_add Q ω f,run_add Q ω g]
  have lr : Finset.range 60⊆R:=Finset.subset_union_left
  have fb : f.written⊆R:=(writesF 34 le_rfl).trans (Finset.union_subset (Finset.empty_subset _)
    ((Finset.range_mono (by decide : 59≤60)).trans lr))
  have gb : g.written⊆R:=(writesG n le_rfl).trans (Finset.union_subset fb ((Finset.range_mono (by decide : 7≤60)).trans lr))
  have eb : e.written⊆R:=(writesH 10 le_rfl).trans (Finset.union_subset gb ((Finset.range_mono (by decide : 31≤60)).trans lr))
  have zb : z.written⊆R:=(used u le_rfl).trans (Finset.union_subset eb (counted_group_footprints ..).1)
  have rep (k : ℕ) : run Q ω a k=withPriorWrites a.written (run Q ω clean k) := by
    conv_lhs => rw [←show withPriorWrites a.written clean=a from by simp [clean,withPriorWrites]]
    exact run_prior Q ω _ _ _
  refine ⟨34+(n+(10+u)),?_⟩
  dsimp only
  rw [rep,sum]
  refine ⟨stop,park.park.during (by intros;rfl),iz.trans (inH.trans (inG.trans inF)),oz.trans (outH.trans (outG.trans outF)),
    cz.trans (coinH.trans (coinG.trans coinF)),fun j hj=>(mask j hj).trans (heapE j),?_,?_⟩
  · intro j lo hi
    have free : j∉R:=fun h=>(Finset.mem_union.mp h).elim (fun s=> Nat.not_lt_of_ge lo (Finset.mem_range.mp s))
      (caller_outside_projection (by omega) hi)
    change z.mem j=clean.mem j
    rw [←sum]
    exact run_mem_of_unwritten Q ω clean _ j (fun hj=> free (zb (sum ▸ hj)))
  · intro u hu
    rw [rep]
    exact Finset.union_subset (((run_written_mono Q ω clean hu).trans (sum ▸ zb)).trans Finset.subset_union_right) Finset.subset_union_left

end ExactPatternStream.HashProof
end

/- Stage.PatternPassNormalizedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof PackedRAM

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem NormalizedCodeAt.split {Q code : Program} {e : ℕ} (h : NormalizedCodeAt Q e code) (pos : 0< code.length) :
    ∃ pre post,pre.length=e ∧ Q=pre++code++post:=by
  have at0:=h 0 pos
  rw [Nat.add_zero,List.getElem?_eq_getElem pos] at at0
  have inside:= (List.getElem?_eq_some_iff.mp at0).1.le
  have region : (Q.drop e).take code.length=code:=by
    apply List.ext_getElem?
    intro i
    by_cases ok : i< code.length
    · rw [List.getElem?_take_of_lt ok,List.getElem?_drop];exact h i ok
    · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
  refine ⟨Q.take e,(Q.drop e).drop code.length,by simp [Nat.min_eq_left inside],?_⟩
  have join : code++(Q.drop e).drop code.length=Q.drop e:=
    (congrArg (·++(Q.drop e).drop code.length) region.symm).trans (List.take_append_drop ..)
  rw [List.append_assoc,join,List.take_append_drop]

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassLoad -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

set_option maxRecDepth 4000

theorem sweep_pass_load {Q : Program} {w c pos base g : ℕ} (ω : ℕ→BitVec w)
    (cfg : Config w) (q : TriggerState c) (r : ℕ)
    (site : ∀ j< sweepLoadCode.length,Q[cfg.pc+j]?=sweepLoadCode[j]?)
    (offset : (cfg.mem 1).toNat=pos) (ww : (cfg.mem 2).toNat=w)
    (heap : (cfg.mem 3).toNat=base) (field : (cfg.mem 4).toNat=g+1)
    (depth : (cfg.mem 24).toNat=g) (safe : 35≤ base) (width : 3*g+1≤ w) (wide : 2≤ w)
    (lengthFit : q.1.val<2^g) (remainFit : r<2^g)
    (ptr : pos+(g+g+1)<2^w) (cap : base+(pos+(g+g+1))/w+1<2^w)
    (image : SweepControlAt cfg.mem base pos g q r) :
    let z:=run Q ω cfg sweepLoadCode.length
    z.pc=cfg.pc+sweepLoadCode.length ∧ z.input=cfg.input ∧ z.output=cfg.output ∧ z.coinPos=cfg.coinPos ∧
    z.mem 0=cfg.mem 29 ∧ z.mem 1=cfg.mem 30 ∧ z.mem 2=cfg.mem 31 ∧ z.mem 3=cfg.mem 32 ∧
    z.mem 4=BitVec.ofNat w q.1.val ∧ z.mem 5=MachineProof.bitWord w q.2 ∧
    z.mem 6=cfg.mem 33 ∧ z.mem 7=cfg.mem 34 ∧ z.mem 8=1 ∧ z.mem 20=BitVec.ofNat w r ∧
    (z.mem 24).toNat=g ∧ (z.mem 25).toNat=w ∧ (z.mem 26).toNat=base ∧ (z.mem 27).toNat=pos ∧
    (∀ j,29≤ j → z.mem j=cfg.mem j) ∧
    ∀ t≤ sweepLoadCode.length,(run Q ω cfg t).written⊆cfg.written∪Finset.range 29 := by
  let P:=sweepLoadCode
  let cp:=2*q.1.val+q.2.toNat
  have addresses : pos+((g+1)+g)=pos+(g+g+1):=by omega
  have dcap : cp<2^(g+1):=by
    dsimp [cp];rw [Nat.pow_succ];have h : q.2.toNat≤1:=by cases q.2 <;> decide
    omega
  have cfgAt (j : ℕ) (hj : j<16) : Q[cfg.pc+j]?=getFieldCode[j]? := by
    rw [site j (by change j<50;omega)]
    simp [sweepLoadCode,List.append_assoc,List.getElem?_append_left (show j< getFieldCode.length from hj)]
  have upper : base+pos/w+1<2^w:= (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.le_add_right _ _)) base) 1).trans_lt cap
  let a:=run Q ω cfg 16
  obtain ⟨pcA,ia,oa,ca,readA,frA,wa⟩:=inline_packed_field_read cfgAt ω cfg rfl (by omega) (by omega : g+1≤ w)
    offset ww heap field (by omega) upper
  have packed : a.mem 7=BitVec.ofNat w cp:=slot_read_exact [] ⟨image.trigger,trivial⟩ dcap _ readA
  have opA (j : ℕ) (hj : j< sweepSecondField.length) :
      Q[a.pc+j]?=sweepSecondField[j]?.map Assignment.instr:=by
    rw [show a.pc=cfg.pc+16 from pcA,Nat.add_assoc,site (16+j) (by change 16+j<50;change j<7 at hj;omega)]
    change j<7 at hj;interval_cases j <;> rfl
  let b:=run Q ω a 7
  obtain ⟨pcB,mb,ib,ob,cb,wb⟩:=reg_circuit Q ω sweepSecondField a opA
  change b.mem=regEval sweepSecondField a.mem at mb
  have old (j : ℕ) (h : j∉getFieldCells) : a.mem j=cfg.mem j:=frA j h
  have atB : b.pc=cfg.pc+23:=pcB.trans (congrArg (·+7) pcA)
  have bitsB (j : ℕ) (hj : 29≤ j) : b.mem j=cfg.mem j:=by
    rw [mb,regEval_preserves,old]
    · exact fun h=>(Finset.mem_range.mp ((by decide : getFieldCells⊆Finset.range 29) h)).not_ge hj
    · exact fun h=>(Finset.mem_range.mp ((by decide : regCells sweepSecondField⊆Finset.range 29) h)).not_ge hj
  have argsB : (b.mem 1).toNat=pos+(g+g+1) ∧ (b.mem 2).toNat=w ∧ (b.mem 3).toNat=base ∧
      (b.mem 4).toNat=g ∧ (b.mem 24).toNat=g ∧ (b.mem 25).toNat=w ∧ (b.mem 26).toNat=base ∧
      (b.mem 27).toNat=pos ∧ b.mem 28=BitVec.ofNat w cp := by
    rw [mb]
    change (a.mem 1+a.mem 4+a.mem 24).toNat=_ ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧
      (a.mem 24 ||| a.mem 24).toNat=g ∧ (a.mem 24).toNat=g ∧ (a.mem 2 ||| a.mem 2).toNat=w ∧
      (a.mem 3 ||| a.mem 3).toNat=base ∧ (a.mem 1 ||| a.mem 1).toNat=pos ∧ a.mem 7 ||| a.mem 7=_
    simp only [BitVec.or_self,packed,old 1 (by decide),old 2 (by decide),old 3 (by decide),old 4 (by decide),
      old 24 (by decide),BitVec.toNat_add,offset,field,ww,heap,depth,Nat.mod_add_mod,
      show pos+(g+1)+g=pos+(g+g+1) by omega,Nat.mod_eq_of_lt ptr,true_and,and_self]
  have code2 (j : ℕ) (hj : j<16) : Q[b.pc+j]?=getFieldCode[j]? := by
    rw [atB,Nat.add_assoc,site (23+j) (by change 23+j<50;omega)]
    interval_cases j <;> rfl
  let e:=run Q ω b 16
  obtain ⟨pcE,ie,oe,ce,readE,frE,we⟩:=inline_packed_field_read code2 ω b rfl (by omega) (by omega : g≤ w)
    argsB.1 argsB.2.1 argsB.2.2.1 argsB.2.2.2.1 (by omega) cap
  have csrc : SlotsAt b.mem base (pos+(g+g+1)) g [r]:=by
    refine ⟨?_,trivial⟩;intro j hj
    rw [readBit,bitsB _ ((by omega : 29≤ base).trans (Nat.le_add_right ..))]
    exact image.remain j hj
  have stored : e.mem 7=BitVec.ofNat w r:=slot_read_exact [] csrc remainFit _ readE
  have locE : e.pc=cfg.pc+39:=pcE.trans (congrArg (·+16) atB)
  have opE (j : ℕ) (hj : j< sweepPrepareTrigger.length) :
      Q[e.pc+j]?=sweepPrepareTrigger[j]?.map Assignment.instr:=by
    rw [locE,Nat.add_assoc,site (39+j) (by change 39+j<50;change j<11 at hj;omega)]
    change j<11 at hj;interval_cases j <;> rfl
  let z:=run Q ω e 11
  obtain ⟨pcZ,mz,iz,oz,cz,wz⟩:=reg_circuit Q ω sweepPrepareTrigger e opE
  change z.mem=regEval sweepPrepareTrigger e.mem at mz
  obtain ⟨_,_,_,_,gB,wB,baseB,posB,ctl⟩:=argsB
  have keepE (j : ℕ) (hj : 11≤ j) : e.mem j=b.mem j:=
    frE j (fun h=>(Finset.mem_range.mp ((by decide : getFieldCells⊆Finset.range 11) h)).not_ge hj)
  have data : e.mem 28=BitVec.ofNat w cp:=(keepE 28 (by decide)).trans ctl
  have small : cp<2^w:=dcap.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have unit : (1:BitVec w).toNat=1:=BitVec.toNat_one (by omega)
  have twoN : (2:ℕ)<2^w:=lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) wide)
  have two : ((1:BitVec w)+1).toNat=2:=by simp only [BitVec.toNat_add,unit,Nat.mod_eq_of_lt twoN]
  have boolBound : q.2.toNat≤1:=by cases q.2 <;> decide
  have half : cp/2=q.1.val:=by dsimp [cp];omega
  have parity : cp%2=q.2.toNat:=by dsimp [cp];omega
  have runLen : e.mem 28 >>> (1:BitVec w).toNat=BitVec.ofNat w q.1.val:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,unit,data,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,
      show 2^1=2 from rfl,half,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [cp] at small;omega)]
  have flag : e.mem 28 % ((1:BitVec w)+1)=MachineProof.bitWord w q.2:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod,two,data,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,parity]
    cases q.2 <;> simp [MachineProof.bitWord,unit,Nat.mod_eq_of_lt (by omega : 1<2^w)]
  have savedHigh (j : ℕ) (hj : 29≤ j) : e.mem j=cfg.mem j:=(keepE j (by omega)).trans (bitsB j hj)
  have final : run Q ω cfg sweepLoadCode.length=z:=by change run Q ω cfg (16+7+16+11)=_;rw [run_add,run_add,run_add]
  dsimp only
  rw [final]
  refine ⟨pcZ.trans (congrArg (·+11) locE),iz.trans (ie.trans (ib.trans ia)),
    oz.trans (oe.trans (ob.trans oa)),cz.trans (ce.trans (cb.trans ca)),?_⟩
  have regs : z.mem 0=cfg.mem 29 ∧ z.mem 1=cfg.mem 30 ∧ z.mem 2=cfg.mem 31 ∧ z.mem 3=cfg.mem 32 ∧
      z.mem 4=BitVec.ofNat w q.1.val ∧ z.mem 5=MachineProof.bitWord w q.2 ∧
      z.mem 6=cfg.mem 33 ∧ z.mem 7=cfg.mem 34 ∧ z.mem 8=1 ∧ z.mem 20=BitVec.ofNat w r := by
    rw [mz]
    change e.mem 29 ||| e.mem 29 = _ ∧ e.mem 30 ||| e.mem 30 = _ ∧ e.mem 31 ||| e.mem 31 = _ ∧
      e.mem 32 ||| e.mem 32 = _ ∧ e.mem 28 >>> (1:BitVec w).toNat=_ ∧
      e.mem 28 % ((1:BitVec w)+1)=_ ∧ e.mem 33 ||| e.mem 33 = _ ∧ e.mem 34 ||| e.mem 34 = _ ∧
      (1:BitVec w)=1 ∧ e.mem 7 ||| e.mem 7=_
    simp only [BitVec.or_self,runLen,flag,savedHigh 29 (by decide),savedHigh 30 (by decide),savedHigh 31 (by decide),
      savedHigh 32 (by decide),savedHigh 33 (by decide),savedHigh 34 (by decide),stored,and_self]
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v20⟩:=regs
  have unchanged (j : ℕ) (hj : 24≤ j) : z.mem j=b.mem j:=by
    rw [mz,regEval_preserves,keepE _ (by omega)]
    exact fun h=>(Finset.mem_range.mp ((by decide : regCells sweepPrepareTrigger⊆Finset.range 24) h)).not_ge hj
  refine ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v20,(congrArg BitVec.toNat (unchanged 24 (by decide))).trans gB,
    (congrArg BitVec.toNat (unchanged 25 (by decide))).trans wB,(congrArg BitVec.toNat (unchanged 26 (by decide))).trans baseB,
    (congrArg BitVec.toNat (unchanged 27 (by decide))).trans posB,fun j h=>(unchanged j (by omega)).trans (bitsB j h),?_⟩
  intro t ht
  apply (run_written_mono Q ω cfg ht).trans
  rw [final,show z.written=e.written∪regCells sweepPrepareTrigger from wz]
  have touched : getFieldCells⊆Finset.range 29:=by decide
  have boundA := (wa 16 le_rfl).trans (Finset.union_subset_union_right touched)
  have boundB : b.written⊆cfg.written∪Finset.range 29:=by
    rw [show b.written=a.written∪regCells sweepSecondField from wb]
    exact Finset.union_subset boundA ((by decide : regCells sweepSecondField⊆Finset.range 29).trans Finset.subset_union_right)
  have boundE:=(we 16 le_rfl).trans (Finset.union_subset boundB (touched.trans Finset.subset_union_right))
  exact Finset.union_subset boundE ((by decide : regCells sweepPrepareTrigger⊆Finset.range 29).trans Finset.subset_union_right)

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassLane -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof SoundProof

theorem sweep_pass_lane_framed {D B : Type} {σ m i c w base pos g : ℕ} (Q : Program)
    (ω : ℕ→BitVec w) (cfg : Config w)
    (site : ∀ j< sweepLaneCode.length,Q[cfg.pc+j]?=sweepLaneCode[j]?)
    (u v a marker : Label) (q : TriggerState c) (r : Fin (c+2))
    (init : D) (step : D→Label→D) (finish : D→B) (d : D)
    (cu : Coded σ m i u) (cv : Coded σ m i v) (ca : Coded σ m i a)
    (labelWidth : levelBits σ m i≤ w) (arity : c+2≤2^g) (room : 3*g+1≤ w)
    (wide : 2≤ w) (safe : 35≤ base) (ptr : pos+(g+g+1)<2^w)
    (cap : base+(pos+(g+g+1))/w+1<2^w)
    (offset : (cfg.mem 1).toNat=pos) (ww : (cfg.mem 2).toNat=w) (area : (cfg.mem 3).toNat=base)
    (field : (cfg.mem 4).toNat=g+1) (depth : (cfg.mem 24).toNat=g)
    (x : cfg.mem 29=packedLabelWord w σ m i a) (left : cfg.mem 30=packedLabelWord w σ m i u)
    (right : cfg.mem 31=packedLabelWord w σ m i v) (count : cfg.mem 32=BitVec.ofNat w c)
    (au : cfg.mem 33=MachineProof.bitWord w (alphaOf u)) (aa : cfg.mem 34=MachineProof.bitWord w (alphaOf a))
    (source : SweepControlAt cfg.mem base pos g q r.val) :
    let hit:=triggerHit u v c q a
    let q':=triggerRead u c q a
    let pkt:=fusedPacket c init step finish marker a hit r.val d
    let z:=run Q ω cfg sweepLaneCode.length
    z.pc=cfg.pc+sweepLaneCode.length ∧ z.input=cfg.input ∧ z.output=cfg.output ∧ z.coinPos=cfg.coinPos ∧
    z.mem 21=BitVec.ofNat w pkt.padding ∧ z.mem 22=MachineProof.bitWord w pkt.complete.isSome ∧
    SweepControlAt z.mem base pos g q' pkt.remaining ∧
    (∀ j< g,readBit z.mem base (pos+(g+1)+j)=false) ∧
    (∀ j,29≤ j → j< base → z.mem j=cfg.mem j) ∧
    (∀ j,j< pos ∨ pos+(3*g+1)≤ j → readBit z.mem base j=readBit cfg.mem base j) ∧
    ∀ t≤ sweepLaneCode.length,(run Q ω cfg t).written⊆cfg.written∪(Finset.range 29∪putFieldCells base pos w) := by
  let e:=run Q ω cfg sweepLoadCode.length
  have first (j : ℕ) (hj : j< sweepLoadCode.length) : Q[cfg.pc+j]?=sweepLoadCode[j]? := by
    rw [site j (by simp only [sweepLaneCode,List.length_append];omega),sweepLaneCode,List.append_assoc,
      List.getElem?_append_left hj]
  obtain ⟨pe,ie,oe,ce,xE,uE,vE,cE,lenE,bdE,auE,aaE,one,rE,gE,wE,baseE,posE,keepE,usedE⟩:=
    sweep_pass_load ω cfg q r.val first offset ww area field depth safe room wide (q.1.isLt.trans_le arity)
      (r.isLt.trans_le arity) ptr cap source
  have middle (j : ℕ) (hj : j< sweepControlOps.length) :
      Q[e.pc+j]?=sweepControlOps[j]?.map Assignment.instr:=by
    rw [show e.pc=cfg.pc+sweepLoadCode.length from pe,Nat.add_assoc,site _ (by
      simp only [sweepLaneCode,List.length_append,List.length_map];omega)]
    rw [sweepLaneCode,List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa only [List.length_map] using hj : j<(sweepControlOps.map Assignment.instr).length),
      List.getElem?_map]
  let b:=run Q ω e sweepControlOps.length
  have countFits : c+1<2^w:=lt_of_lt_of_le (by omega : c+1<2^g) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨pb,ib,ob,cb,ql,qb,_,pad,done,rem,keepB,usedB⟩:=sweep_pass_control Q ω e middle
    u v a marker q r init step finish d cu cv ca labelWidth countFits (xE.trans x) (uE.trans left) (vE.trans right)
    (cE.trans count) lenE bdE (auE.trans au) (aaE.trans aa) one rE
  have body : b.pc=cfg.pc+(sweepLoadCode++sweepControlOps.map Assignment.instr).length:=by
    rw [show b.pc=e.pc+sweepControlOps.length from pb,show e.pc=_ from pe,List.length_append,List.length_map,Nat.add_assoc]
  have last (j : ℕ) (hj : j< sweepStoreCode.length) : Q[b.pc+j]?=sweepStoreCode[j]? := by
    rw [body,Nat.add_assoc,site _ (by simp only [sweepLaneCode,List.length_append];omega),sweepLaneCode,
      List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  let q':=triggerRead u c q a
  let pkt:=fusedPacket c init step finish marker a (triggerHit u v c q a) r.val d
  have address : base+pos/w+1<2^w:=(Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.le_add_right _ _)) base) 1).trans_lt cap
  obtain ⟨pz,iz,oz,cz,padZ,doneZ,keepZ,changeZ,usedZ⟩:=sweep_pass_store ω b q' pkt.remaining last ql qb rem
    ((congrArg BitVec.toNat (keepB 24 (by decide))).trans gE) ((congrArg BitVec.toNat (keepB 25 (by decide))).trans wE)
    ((congrArg BitVec.toNat (keepB 26 (by decide))).trans baseE) ((congrArg BitVec.toNat (keepB 27 (by decide))).trans posE)
    room (by omega) address
  let z:=run Q ω b sweepStoreCode.length
  have all : run Q ω cfg sweepLaneCode.length=z:=by
    change run Q ω cfg ((sweepLoadCode.length+sweepControlOps.length)+sweepStoreCode.length)=_
    rw [run_add,run_add Q ω cfg sweepLoadCode.length]
  have imageZ:=sweep_control_reinstalled q' pkt.remaining room (q'.1.isLt.trans_le arity) changeZ
  have untouched (j : ℕ) : readBit b.mem base j=readBit cfg.mem base j:=by
    have ge : 35≤ base+j/w:=safe.trans (Nat.le_add_right ..)
    unfold readBit;rw [keepB _ (by omega),keepE _ (by omega)]
  dsimp only
  rw [all]
  refine ⟨pz.trans (by rw [body];rfl),iz.trans (ib.trans ie),oz.trans (ob.trans oe),cz.trans (cb.trans ce),
    padZ.trans pad,doneZ.trans done,imageZ,
    sweep_control_middle_zero q' pkt.remaining room (q'.1.isLt.trans_le arity) changeZ,
    fun j lo hi=>(keepZ j (by omega) hi).trans ((keepB j (by omega)).trans (keepE j lo)),?_,?_⟩
  · intro j hj;rw [changeZ,if_neg (by omega),untouched]
  · intro t ht
    apply (run_written_mono Q ω cfg ht).trans
    rw [all]
    have small : Finset.range 24⊆Finset.range 29:=Finset.range_mono (by decide)
    let R:=cfg.written∪(Finset.range 29∪putFieldCells base pos w)
    have lo : Finset.range 29⊆R:=Finset.subset_union_left.trans Finset.subset_union_right
    have eSafe : e.written⊆R:=(usedE _ le_rfl).trans (Finset.union_subset Finset.subset_union_left lo)
    have bSafe : b.written⊆R:=(usedB _ le_rfl).trans (Finset.union_subset eSafe (small.trans lo))
    exact (usedZ _ le_rfl).trans (Finset.union_subset bSafe (Finset.subset_union_right.trans Finset.subset_union_right))

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassChildArgs -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof SoundProof

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
theorem sweep_child_args {w σ m i c base pos g : ℕ} (Q : Program) (ω : ℕ→BitVec w) (z : Config w)
    (site : ∀ j< sweepChildArgs.length,Q[z.pc+j]?=sweepChildArgs[j]?.map Assignment.instr)
    (x u v : Label) (cg : Coded σ m i x) (ug : Coded σ m i u) (vg : Coded σ m i v)
    (wid : levelBits σ m i≤ w) (room : 3*g+1≤ w) (wwide : 2≤ w)
    (xx : z.mem 37=packedLabelWord w σ m i x) (uu : z.mem 44=packedLabelWord w σ m i u)
    (vv : z.mem 45=packedLabelWord w σ m i v) (level : (z.mem 40).toNat=i)
    (alphabet : (z.mem 39).toNat=σ) (bits : (z.mem 46).toNat=levelBits σ m i)
    (word : (z.mem 25).toNat=w) (area : (z.mem 26).toNat=base)
    (bank : (z.mem 30).toNat=pos+(3*g+1)) (depth : (z.mem 31).toNat=g)
    (arity : (z.mem 33).toNat=c+2) :
    let a:=run Q ω z sweepChildArgs.length
    a.pc=z.pc+sweepChildArgs.length ∧ a.input=z.input ∧ a.output=z.output ∧ a.coinPos=z.coinPos ∧
    (a.mem 1).toNat=pos ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=g+1 ∧
    (a.mem 24).toNat=g ∧ a.mem 29=packedLabelWord w σ m i x ∧ a.mem 30=packedLabelWord w σ m i u ∧
    a.mem 31=packedLabelWord w σ m i v ∧ a.mem 32=BitVec.ofNat w c ∧
    a.mem 33=MachineProof.bitWord w (alphaOf u) ∧ a.mem 34=MachineProof.bitWord w (alphaOf x) ∧
    (∀ j,48≤ j → a.mem j=z.mem j) ∧ a.written⊆z.written∪Finset.range 48 := by
  let p:=regEval packedAlphaInputOps z.mem
  let s:=regEval sweepSwitchLabel p
  let e:=regEval packedAlphaInputOps s
  let fin:=regEval sweepChildOperands e
  have small : regCells packedAlphaInputOps⊆Finset.range 11:=by decide
  have pm (j : ℕ) (hj : 11≤ j) : p j=z.mem j:=
    regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (small h)).not_ge hj)
  have sm (j : ℕ) (hj : j∉regCells sweepSwitchLabel) : s j=p j:=regEval_preserves _ _ _ hj
  have em (j : ℕ) (hj : 11≤ j) : e j=s j:=
    regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (small h)).not_ge hj)
  have prior (j : ℕ) (hi : 11≤ j) (away : j∉regCells sweepSwitchLabel) : e j=z.mem j:=
    (em j hi).trans ((sm j away).trans (pm j hi))
  have first:= (prepare_packed_alpha z.mem x u v cg ug vg wid xx uu vv level alphabet bits).1
  have vals : s 37=p 44 ∧ s 29=p 37 ∧ s 34=p 0 := by
    simp [s,sweepSwitchLabel,regEval,Assignment.apply,RegOp.eval]
  have second:= (prepare_packed_alpha s u u v ug ug vg wid (vals.1.trans ((pm 44 (by decide)).trans uu))
    ((sm 44 (by decide)).trans ((pm 44 (by decide)).trans uu)) ((sm 45 (by decide)).trans ((pm 45 (by decide)).trans vv))
    ((congrArg BitVec.toNat ((sm 40 (by decide)).trans (pm 40 (by decide)))).trans level)
    ((congrArg BitVec.toNat ((sm 39 (by decide)).trans (pm 39 (by decide)))).trans alphabet)
    ((congrArg BitVec.toNat ((sm 46 (by decide)).trans (pm 46 (by decide)))).trans bits)).1
  have combined : regEval sweepChildArgs z.mem=fin :=by simp only [sweepChildArgs,regEval,List.foldl_append,p,s,e,fin]
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω sweepChildArgs z site
  have unit : (1:BitVec w).toNat=1:=BitVec.toNat_one (by omega)
  have two : ((1:BitVec w)+1).toNat=2:=by
    have h : 2<2^w:=(by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) wwide)
    simp only [BitVec.toNat_add,unit,Nat.mod_eq_of_lt h]
  have eg : (e 31).toNat=g:=(congrArg BitVec.toNat (prior 31 (by decide) (by decide))).trans depth
  have ba : (e 30).toNat=pos+(3*g+1):=(congrArg BitVec.toNat (prior 30 (by decide) (by decide))).trans bank
  have ar : (e 33).toNat=c+2:=(congrArg BitVec.toNat (prior 33 (by decide) (by decide))).trans arity
  have dg : (e 31+1).toNat=g+1:=by rw [BitVec.toNat_add,eg,unit,Nat.mod_eq_of_lt ((by omega : g+1≤ w).trans_lt Nat.lt_two_pow_self)]
  let ctl:=e 31+e 31+(e 31+1)
  have cw : ctl.toNat=3*g+1:=by
    simp only [ctl,BitVec.toNat_add,eg,unit,Nat.mod_add_mod,Nat.add_mod_mod,
      show g+g+(g+1)=3*g+1 by omega,Nat.mod_eq_of_lt (room.trans_lt Nat.lt_two_pow_self)]
  have ge : ctl≤ e 30:=by rw [BitVec.le_def,cw,ba];omega
  have which : (e 30-ctl).toNat=pos:=by rw [BitVec.toNat_sub_of_le ge,cw,ba];omega
  have cg2 : (1:BitVec w)+1≤ e 33:=by rw [BitVec.le_def,two,ar];omega
  have count : e 33-((1:BitVec w)+1)=BitVec.ofNat w c:=by
    apply BitVec.eq_of_toNat_eq
    have le:= (e 33).isLt
    rw [ar] at le
    rw [BitVec.toNat_sub_of_le cg2,ar,two,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have outs : fin 1=e 30-ctl ∧ fin 2=e 25 ∧ fin 3=e 26 ∧ fin 4=e 31+1 ∧ fin 24=e 31 ∧ fin 29=e 29 ∧
      fin 30=e 44 ∧ fin 31=e 45 ∧ fin 32=e 33-(1+1) ∧ fin 33=e 0 ∧ fin 34=e 34 := by
    simp [fin,sweepChildOperands,regEval,Assignment.apply,RegOp.eval,ctl]
  obtain ⟨op,ow,ob,od,oh,ox,ou,ov,oc,oa,oz⟩:=outs
  dsimp only
  rw [mem,combined]
  refine ⟨pc,inp,out,coin,(congrArg BitVec.toNat op).trans which,
    (congrArg BitVec.toNat (ow.trans (prior 25 (by decide) (by decide)))).trans word,
    (congrArg BitVec.toNat (ob.trans (prior 26 (by decide) (by decide)))).trans area,
    (congrArg BitVec.toNat od).trans dg,(congrArg BitVec.toNat oh).trans eg,
    ox.trans ((em 29 (by decide)).trans (vals.2.1.trans ((pm 37 (by decide)).trans xx))),
    ou.trans ((prior 44 (by decide) (by decide)).trans uu),ov.trans ((prior 45 (by decide) (by decide)).trans vv),
    oc.trans count,oa.trans second,oz.trans ((em 34 (by decide)).trans (vals.2.2.trans first)),?_,?_⟩
  · intro j hj
    rw [←combined];apply regEval_preserves
    exact fun hit=>(Finset.mem_range.mp ((by decide : regCells sweepChildArgs⊆Finset.range 48) hit)).not_ge hj
  · rw [wr];exact Finset.union_subset_union_right (by decide)

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassRecord -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

theorem sweep_pass_record_entry {w c base start h bits : ℕ} (cfg : Config w)
    (seed work : Fin h→Bool) (u v : Fin bits→Bool) (q : TriggerState c)
    (res rem : Fin (c+2)) (tail : List Bool)
    (image : HeaderImage cfg base start (counterRecordPrefix h bits c seed work u v q res rem++tail)) :
    SweepControlAt cfg.mem base (start+2*h+2*bits) (Nat.clog 2 (c+2)) q rem.val := by
  let g:=Nat.clog 2 (c+2)
  let pos:=start+2*h+2*bits
  let pre:=List.ofFn seed++List.ofFn work++List.ofFn u++List.ofFn v
  have sz : pre.length=2*h+2*bits:=by simp [pre];omega
  have double : Nat.clog 2 (2*(c+2))=g+1:=by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(c+2))]
    rw [show (2*(c+2)+2-1)/2=c+2 by omega]
  let low:=counterField (g+1) (2*q.1.val+q.2.toNat)
  let unused:=counterField g res.val
  let high:=counterField g rem.val
  have total : HeaderImage cfg base start (pre++(low++(unused++(high++tail)))):=by
    simpa only [pre,low,unused,high,counterRecordPrefix,double,List.append_assoc,g] using image
  have suffix:=(header_image_append_iff cfg pre _).mp total
  have atCtl : HeaderImage cfg base pos (low++(unused++(high++tail))):=by
    simpa only [sz,Nat.add_assoc,pos] using suffix.2
  obtain ⟨tr,rest⟩:=(header_image_append_iff cfg low _).mp atCtl
  have after:=(header_image_append_iff cfg unused _).mp rest
  have count:=(header_image_append_iff cfg high tail).mp after.2
  have sz0 : low.length=g+1:=by simp [low,counterField]
  have sz1 : unused.length=g:=by simp [unused,counterField]
  have fieldBit (n x j : ℕ) (hj : j< n) : (counterField n x)[j]?.getD false=x.testBit j:=by
    simp only [counterField,List.getElem?_ofFn,dif_pos hj,Option.getD_some]
  constructor
  · intro j hj
    exact (tr j (sz0.symm ▸ hj)).trans (fieldBit _ _ _ hj)
  · intro j hj
    have hj' : j< high.length:=by simpa only [high,counterField,List.length_ofFn] using hj
    have bit:=count.1 j hj'
    rw [sz0,sz1,show pos+(g+1)+g=pos+(g+g+1) by omega] at bit
    simpa [high,counterField,List.getElem?_ofFn,hj,pos,g] using bit

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassAfterChild -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof SoundProof CounterProof

private theorem lemma92SweepPassAfterChild_sweepView {Q : Program} {pc : ℕ} (a b : Program)
    (s : ∀ j<(a++b).length,Q[pc+j]?=(a++b)[j]?) :
    (∀ j< a.length,Q[pc+j]?=a[j]?) ∧ (∀ j< b.length,Q[pc+a.length+j]?=b[j]?) := by
  constructor
  · intro j hj;rw [s _ (by simp;omega),List.getElem?_append_left hj]
  · intro j hj;rw [Nat.add_assoc,s _ (by simp;omega),List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

theorem sweep_pass_after_child_framed {w σ m i c base start : ℕ} (Q : Program) (ω : ℕ→BitVec w) (a : Config w)
    (site : ∀ j< sweepAfterChildCode.length,Q[a.pc+j]?=sweepAfterChildCode[j]?)
    (u v x : Label) (ug : Coded σ m i u) (vg : Coded σ m i v) (cg : Coded σ m i x)
    (q : TriggerState c) (unused r : Fin (c+2)) :
    let h:=countHashBits σ m i c
    let g:=Nat.clog 2 (c+2)
    let b:=levelBits σ m i
    let pos:=start+2*h+2*b
    let bank:=pos+(3*g+1)
    ∀ (seed work : Fin h→Bool) (tail : List Bool),
    let front:=counterRecordPrefix h b c seed work (fun j=>(packedLabelWord w σ m i u).toNat.testBit j.val)
      (fun j=>(packedLabelWord w σ m i v).toNat.testBit j.val) q unused r
    HeaderImage a base start (front++tail) →
    b≤ w → 3*g+1≤ w → 2≤ w → 48≤ base → bank<2^w → base+bank/w+1<2^w →
    a.mem 1=BitVec.ofNat w start → (a.mem 25).toNat=w → (a.mem 26).toNat=base →
    (a.mem 30).toNat=bank → (a.mem 31).toNat=g → (a.mem 33).toNat=c+2 →
    a.mem 34=BitVec.ofNat w (340*hashB σ m) → a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) →
    (a.mem 36).toNat=b → a.mem 37=packedLabelWord w σ m i x →
    (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
    let hit:=triggerHit u v c q x
    let pkt:=fusedPacket c () (fun _ _=>()) id (.marker i) x hit r.val ()
    let z:=run Q ω a sweepAfterChildCode.length
    z.pc=a.pc+sweepAfterChildCode.length ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
    z.mem 21=BitVec.ofNat w pkt.padding ∧ z.mem 22=MachineProof.bitWord w pkt.complete.isSome ∧
    SweepControlAt z.mem base pos g (triggerRead u c q x) pkt.remaining ∧
    (∀ j< g,readBit z.mem base (pos+(g+1)+j)=false) ∧
    (∀ j,48≤ j → j< base → z.mem j=a.mem j) ∧
    (∀ j,j< pos ∨ bank≤ j → readBit z.mem base j=readBit a.mem base j) ∧
    ∀ t≤ sweepAfterChildCode.length,(run Q ω a t).written⊆a.written∪(Finset.range 48∪putFieldCells base pos w) := by
  intro h g b pos bank seed work tail front image fit room wide safe pointer addr startA ww heap atBank depth arity scale root bA xx σA lev hit pkt z
  obtain ⟨firstSite,body⟩:=lemma92SweepPassAfterChild_sweepView _ _ site
  obtain ⟨read,rest⟩:=lemma92SweepPassAfterChild_sweepView _ _ body
  obtain ⟨args,control⟩:=lemma92SweepPassAfterChild_sweepView _ _ rest
  have opLen : (sweepOpenChild.map Assignment.instr).length=3:=rfl
  have readLen : trainedRecordCode.length=42:=rfl
  simp only [opLen,readLen] at read args control
  let d:=run Q ω a 3
  obtain ⟨pcD,md,id',od,cd,wd⟩:=reg_circuit Q ω sweepOpenChild a (by simpa only [List.length_map,List.getElem?_map] using firstSite)
  change d.mem=regEval sweepOpenChild a.mem at md
  have atD : d.pc=a.pc+3:=pcD
  have df (j : ℕ) (away : j∉regCells sweepOpenChild) : d.mem j=a.mem j:=by rw [md];exact regEval_preserves _ _ _ away
  have fd (j : ℕ) : readBit d.mem base j=readBit a.mem base j:=by
    have ge:=safe.trans (Nat.le_add_right base (j/w))
    unfold readBit;rw [df _ (fun m=>(Finset.mem_range.mp ((by decide : regCells sweepOpenChild⊆Finset.range 48) m)).not_ge ge)]
  have op : (d.mem 2).toNat=w ∧ (d.mem 3).toNat=base ∧ d.mem 10=BitVec.ofNat w g:=by
    rw [md];change (a.mem 25 ||| a.mem 25).toNat=w ∧ (a.mem 26 ||| a.mem 26).toNat=base ∧ a.mem 31 ||| a.mem 31=_
    rw [BitVec.or_self,BitVec.or_self,BitVec.or_self,←depth];simp [ww,heap]
  have imageD : HeaderImage d base start (front++tail):=fun j hj=>(fd _).trans (image j hj)
  let e:=run Q ω d 42
  have limit : start+2*h+b≤ bank:=by dsimp only [bank,pos];omega
  have endAddr:= (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) limit) base) 1).trans_lt addr
  obtain ⟨pcE,uE,vE,bE,ie,oe,ce,ef,we⟩:=read_trained_record (count:=c) ω d u v
    (by simpa only [atD] using read) ug vg (by omega) (by omega) seed work q unused r tail imageD fit
    (limit.trans_lt pointer) endAddr ((df 1 (by decide)).trans startA) op.1 op.2.1 op.2.2 ((df 34 (by decide)).trans scale)
    ((df 35 (by decide)).trans root) ((congrArg BitVec.toNat (df 36 (by decide))).trans bA)
  have keep (j : ℕ) (hj : 11≤ j) (hh : j<44 ∨ 46< j) : e.mem j=a.mem j:=by
    apply (ef j _).trans (df j _)
    · simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega
    · exact fun m=>(Finset.mem_range.mp ((by decide : regCells sweepOpenChild⊆Finset.range 11) m)).not_ge hj
  have locE : e.pc=a.pc+3+42:=pcE.trans (congrArg (·+42) atD)
  let f:=run Q ω e sweepChildArgs.length
  obtain ⟨pcF,if',of',cf,ix,wwF,bF,gF,gc,xF,uF,vF,cF,au,ax,fk,wf⟩:=sweep_child_args Q ω e
    (fun j hj=> by simpa only [locE,List.getElem?_map] using args j (by simpa only [List.length_map] using hj))
    x u v cg ug vg fit room wide ((keep 37 (by decide) (by decide)).trans xx) uE vE
    ((congrArg BitVec.toNat (keep 40 (by decide) (by decide))).trans lev)
    ((congrArg BitVec.toNat (keep 39 (by decide) (by decide))).trans σA) bE
    ((congrArg BitVec.toNat (keep 25 (by decide) (by decide))).trans ww)
    ((congrArg BitVec.toNat (keep 26 (by decide) (by decide))).trans heap)
    ((congrArg BitVec.toNat (keep 30 (by decide) (by decide))).trans atBank)
    ((congrArg BitVec.toNat (keep 31 (by decide) (by decide))).trans depth)
    ((congrArg BitVec.toNat (keep 33 (by decide) (by decide))).trans arity)
  have locF : f.pc=a.pc+3+42+sweepChildArgs.length:=pcF.trans (congrArg (·+sweepChildArgs.length) locE)
  have eqF (j : ℕ) (hj : 48≤ j) : f.mem j=a.mem j:=(fk j hj).trans (keep j (by omega) (by omega))
  have before (j : ℕ) : readBit f.mem base j=readBit a.mem base j:=by
    unfold readBit;rw [eqF _ (safe.trans (Nat.le_add_right ..))]
  have imageF : HeaderImage f base start (front++tail):=fun j hj=>(before _).trans (image j hj)
  have source:=sweep_pass_record_entry f seed work _ _ q unused r tail imageF
  have end' : pos+(g+g+1)≤ bank:=by dsimp [bank];omega
  have address:= (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) end') base) 1).trans_lt addr
  obtain ⟨pcZ,iz,oz,cz,pad,done,outCtl,zeros,keepZ,other,usedZ⟩:=sweep_pass_lane_framed Q ω f
    (by simpa only [locF,List.length_map] using control) u v x (.marker i) q r () (fun _ _=>()) id ()
    ug vg cg fit (Nat.le_pow_clog (by decide) _) room wide (by omega) (end'.trans_lt pointer) address
    ix wwF bF gF gc xF uF vF cF au ax source
  have all : z=run Q ω f sweepLaneCode.length:=by
    change run Q ω a (3+(42+(sweepChildArgs.length+sweepLaneCode.length)))=_
    rw [run_add,run_add Q ω d,run_add Q ω e]
  rw [all]
  refine ⟨pcZ.trans (by rw [locF];simp only [sweepAfterChildCode,List.length_append,List.length_map,Nat.add_assoc];rfl),
    iz.trans (if'.trans (ie.trans id')),oz.trans (of'.trans (oe.trans od)),cz.trans (cf.trans (ce.trans cd)),pad,done,outCtl,zeros,
    fun j lo hi=>(keepZ j (by omega) hi).trans (eqF j lo),fun j hj=>(other j hj).trans (before j),?_⟩
  intro t ht
  apply (run_written_mono Q ω a ht).trans
  change z.written⊆_
  rw [all]
  let R:=a.written∪(Finset.range 48∪putFieldCells base pos w)
  have low : Finset.range 48⊆R:=Finset.subset_union_left.trans Finset.subset_union_right
  have aSafe : a.written⊆R:=Finset.subset_union_left
  have dSafe : d.written⊆R:=by
    rw [show d.written=_ from wd]
    exact Finset.union_subset aSafe ((by decide : regCells sweepOpenChild⊆Finset.range 48).trans low)
  have eSafe : e.written⊆R:=(we 42 le_rfl).trans (Finset.union_subset dSafe
    ((by decide : (Finset.range 11∪{44,45,46}:Finset ℕ)⊆Finset.range 48).trans low))
  have fSafe : f.written⊆R:=wf.trans (Finset.union_subset eSafe low)
  exact (usedZ _ le_rfl).trans (Finset.union_subset fSafe (Finset.union_subset
    ((Finset.range_mono (by decide : 29≤48)).trans low) (Finset.subset_union_right.trans Finset.subset_union_right)))

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassRecordUpdate -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

theorem sweep_record_update {w c base start h width : ℕ} (a b : Config w)
    (seed work : Fin h→Bool) (u v : Fin width→Bool)
    (q q' : TriggerState c) (old unused next : Fin (c+2)) (tail : List Bool)
    (oldImage : HeaderImage a base start (counterRecordPrefix h width c seed work u v q unused old++tail)) :
    let g:=Nat.clog 2 (c+2)
    let pos:=start+2*h+2*width
    SweepControlAt b.mem base pos g q' next.val →
    (∀ j< g,readBit b.mem base (pos+(g+1)+j)=false) →
    (∀ j,j< pos ∨ pos+(3*g+1)≤ j → readBit b.mem base j=readBit a.mem base j) →
    HeaderImage b base start (counterRecordPrefix h width c seed work u v q' 0 next++tail) := by
  intro g pos new middle exterior
  let pre:=List.ofFn seed++List.ofFn work++List.ofFn u++List.ofFn v
  have sz : start+pre.length=pos:=by simp only [pre,List.length_append,List.length_ofFn];dsimp [pos];omega
  have dw : Nat.clog 2 (2*(c+2))=g+1:=by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(c+2))]
    rw [show (2*(c+2)+2-1)/2=c+2 by omega]
  let fields := fun (tr : TriggerState c) (p r : Fin (c+2)) =>
    counterField (g+1) (2*tr.1.val+tr.2.toNat)++(counterField g p.val++counterField g r.val)
  have size (tr : TriggerState c) (p r : Fin (c+2)) : (fields tr p r).length=3*g+1:=by
    simp only [fields,counterField,List.length_append,List.length_ofFn];omega
  have shape (tr : TriggerState c) (p r : Fin (c+2)) :
      counterRecordPrefix h width c seed work u v tr p r++tail=pre++(fields tr p r++tail):=by
    simp only [counterRecordPrefix,pre,fields,dw,List.append_assoc,g]
  rw [shape] at oldImage ⊢
  obtain ⟨front,rest⟩:=(header_image_append_iff a pre _).mp oldImage
  rw [sz] at rest
  have last:=((header_image_append_iff a (fields q unused old) tail).mp rest).2
  rw [size] at last
  rw [header_image_append_iff b pre (fields q' 0 next++tail),sz,header_image_append_iff b (fields q' 0 next) tail,size]
  refine ⟨fun j hj=>(exterior _ (Or.inl (by omega))).trans (front j hj),?_,fun j hj=>
    (exterior _ (Or.inr (Nat.le_add_right ..))).trans (last j hj)⟩
  dsimp only [fields]
  rw [header_image_append_iff,header_image_append_iff]
  simp only [counterField,List.length_ofFn]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have ix : j< g+1:=by simpa only [List.length_ofFn] using hj
    simpa only [List.getElem?_ofFn,dif_pos ix,Option.getD_some] using new.trigger j ix
  · intro j hj
    have ix : j< g:=by simpa only [List.length_ofFn] using hj
    simpa only [List.getElem?_ofFn,dif_pos ix,Option.getD_some,Fin.val_zero,Nat.zero_testBit] using middle j ix
  · intro j hj
    have ix : j< g:=by simpa only [List.length_ofFn] using hj
    simpa only [List.getElem?_ofFn,dif_pos ix,Option.getD_some,show pos+(g+1)+g=pos+(g+g+1) by omega]
      using new.remain j ix

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassRoute -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof SoundProof PackedRAM CounterProof

theorem sweep_restore_route {w base : ℕ} (pre post : Program) (ω : ℕ→BitVec w) (a origin : Config w)
    (partialPC closePC paddedPC count : ℕ) (complete : Bool) (pc : a.pc=pre.length) (safe : 456≤ base)
    (saved : ∀ k<48,a.mem (408+k)=origin.mem k) (flag : a.mem 22=MachineProof.bitWord w complete)
    (padding : a.mem 21=BitVec.ofNat w count) (wide : 2≤ w) (fit : 2*count<2^w) :
    let Q:=pre++sweepRouteTail partialPC closePC paddedPC++post
    ∃ ticks,let d:=run Q ω a ticks
      d.pc=sweepRouteTarget partialPC closePC paddedPC count complete ∧
      (∀ k<48,d.mem k=origin.mem k) ∧ d.mem 150=BitVec.ofNat w count ∧ d.mem 152=BitVec.ofNat w count ∧
      (∀ k,readBit d.mem base k=readBit a.mem base k) ∧
      (∀ k,48≤ k → k<150 ∨ 156< k → d.mem k=a.mem k) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      ∀ t≤ ticks,(run Q ω a t).written⊆a.written∪(Finset.range 48∪{150,152,154,155,156}) := by
  intro Q
  let p:=sweepParkResult.map Assignment.instr
  let c:=(copyBank 408 0 48).map Assignment.instr
  let tests : Program:=[.bltz 155 partialPC,.bltz 156 closePC,.jmp paddedPC]
  let pcC:=pre++p
  let pcT:=pcC++c
  have psize : p.length=5:=rfl
  have csize : c.length=48:=by simp [c]
  have cp : pcC.length=pre.length+5:=by rw [show pcC.length=pre.length+p.length from List.length_append,psize]
  have tp : pcT.length=pre.length+53:=by rw [show pcT.length=pcC.length+c.length from List.length_append,cp,csize]
  have parkAt (j : ℕ) (hj : j< sweepParkResult.length) : Q[a.pc+j]?=sweepParkResult[j]?.map Assignment.instr:=by
    have h:=inline_append pre p (c++tests++post) j (by simpa only [p,List.length_map] using hj)
    simpa only [pc,p,c,tests,Q,sweepRouteTail,List.append_assoc,List.getElem?_map] using h
  let b:=run Q ω a 5
  obtain ⟨loc,mb,ib,ob,cb,wb⟩:=reg_circuit Q ω sweepParkResult a parkAt
  change b.mem=regEval sweepParkResult a.mem at mb
  have other (j : ℕ) (hj : j∉({150,152,154,155,156}:Finset ℕ)) : b.mem j=a.mem j:=by
    rw [mb];exact regEval_preserves _ _ _ (fun h=> hj ((by decide : regCells sweepParkResult⊆{150,152,154,155,156}) h))
  have rr : b.mem 150=a.mem 21 ∧ b.mem 152=a.mem 21 ∧ b.mem 155=a.mem 22-1 ∧ b.mem 156=a.mem 21-1:=by
    rw [mb];change (a.mem 21 ||| a.mem 21)=_ ∧ (a.mem 21 ||| a.mem 21)=_ ∧ _ ∧ _
    exact ⟨BitVec.or_self,BitVec.or_self,rfl,rfl⟩
  have sel1 : (b.mem 155).msb=(!complete):=by
    rw [rr.2.2.1,flag]
    cases complete <;> simp [MachineProof.bitWord,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes,show 0< w by omega]
  have sel2 : (b.mem 156).msb=decide (count=0):=by
    rw [rr.2.2.2,padding,header_zero_test (by omega) _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have atB : b.pc=pcC.length:=by rw [cp,←pc];exact loc
  have copyAt (j : ℕ) (hj : j<48) : Q[b.pc+j]?=(copyBank 408 0 48)[j]?.map Assignment.instr:=by
    have h:=inline_append pcC c (tests++post) j (csize ▸ hj)
    simpa only [atB,pcC,p,c,tests,Q,sweepRouteTail,List.append_assoc,List.getElem?_map] using h
  let e:=run Q ω b 48
  obtain ⟨locE,back,kept,ie,oe,ce,we⟩:=copy_register_bank ω b (Or.inr (by decide : 0+48≤408)) copyAt
  have atE : e.pc=pcT.length:=locE.trans (by rw [atB,cp,tp])
  have site (j : ℕ) (hj : j<3) : Q[pcT.length+j]?=tests[j]? :=by
    have h:=inline_append pcT tests post j (show j< tests.length from hj)
    simpa only [pcT,pcC,p,c,Q,tests,sweepRouteTail,List.append_assoc] using h
  have action : ∃ k,run Q ω e k={e with pc:=sweepRouteTarget partialPC closePC paddedPC count complete}:=by
    have s1 : e.mem 155=b.mem 155:= (kept 155 (Or.inr (by decide))).trans (rfl : b.mem 155=b.mem 155)
    have s2 : e.mem 156=b.mem 156:=kept 156 (Or.inr (by decide))
    have i0 : Q[e.pc]?=some (.bltz 155 partialPC):=by
      rw [atE];exact site 0 (by decide)
    have i1 : Q[e.pc+1]?=some (.bltz 156 closePC):=by
      rw [atE];exact site 1 (by decide)
    have i2 : Q[e.pc+2]?=some (.jmp paddedPC):=by
      rw [atE];exact site 2 (by decide)
    cases complete with
    | false =>
      refine ⟨1,?_⟩
      change step Q ω e=_
      rw [step,i0]
      change (if (e.mem 155).msb=true then _ else _)=_
      rw [s1,sel1];rfl
    | true =>
      let f:Config w:={e with pc:=e.pc+1}
      have first : step Q ω e=f:=by
        rw [step,i0];change (if (e.mem 155).msb=true then _ else _)=_;rw [s1,sel1];rfl
      have fi : Q[f.pc]?=some (.bltz 156 closePC):=i1
      by_cases zero : count=0
      · refine ⟨2,?_⟩
        change step Q ω (step Q ω e)=_
        rw [first,step,fi]
        change (if (e.mem 156).msb=true then _ else _)=_
        rw [s2,sel2,zero];rfl
      · let h:Config w:={e with pc:=e.pc+2}
        have second : step Q ω f=h:=by
          rw [step,fi];change (if (e.mem 156).msb=true then _ else _)=_
          rw [s2,sel2,decide_eq_false zero];rfl
        have hi : Q[h.pc]?=some (.jmp paddedPC):=i2
        refine ⟨3,?_⟩
        change step Q ω (step Q ω (step Q ω e))=_
        rw [first,second,step,hi];simp only [sweepRouteTarget,if_true,if_neg zero];rfl
  obtain ⟨k,done⟩:=action
  let cells:=Finset.range 48∪({150,152,154,155,156}:Finset ℕ)
  have low : b.written⊆a.written∪cells:=wb.le.trans (Finset.union_subset_union_right
    ((by decide : regCells sweepParkResult⊆{150,152,154,155,156}).trans Finset.subset_union_right))
  have finish : e.written⊆a.written∪cells:=by
    intro j hj;rcases (we j).mp hj with h|h
    · exact low h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  have sum : run Q ω a (5+(48+k))={e with pc:=sweepRouteTarget partialPC closePC paddedPC count complete}:=by rw [run_add,run_add Q ω b,done]
  refine ⟨5+(48+k),?_⟩
  dsimp only
  rw [sum]
  refine ⟨rfl,?_,(kept 150 (Or.inr (by decide))).trans (rr.1.trans padding),(kept 152 (Or.inr (by decide))).trans (rr.2.1.trans padding),?_,?_,
    ie.trans ib,oe.trans ob,ce.trans cb,?_⟩
  · intro j hj
    have h:=back j hj;rw [Nat.zero_add] at h
    exact h.trans ((other (408+j) (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega)).trans (saved j hj))
  · intro j
    have low:=Nat.le_add_right base (j/w)
    unfold readBit
    rw [kept _ (Or.inr (by omega)),other _ (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
  · intro j lo out
    exact (kept j (Or.inr (by omega))).trans (other j (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega))
  · intro t ht;exact (run_written_mono Q ω a ht).trans (sum ▸ finish)

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassDispatch -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof SoundProof PackedRAM HashProof CounterProof

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem sweep_dispatch_child {w σ m i c base start : ℕ} (pre post : Program) (ω : ℕ→BitVec w) (a : Config w)
    (partialPC closePC paddedPC : ℕ) (pc : a.pc=pre.length)
    (u v x : Label) (ug : Coded σ m i u) (vg : Coded σ m i v) (cg : Coded σ m i x) (q : TriggerState c) (old r : Fin (c+2)) :
    let Q:=pre++sweepDispatchCode partialPC closePC paddedPC++post
    let h:=countHashBits σ m i c
    let g:=Nat.clog 2 (c+2)
    let b:=levelBits σ m i
    let pos:=start+2*h+2*b
    let bank:=pos+(3*g+1)
    let uCode:=fun z : Fin b=>(packedLabelWord w σ m i u).toNat.testBit z.val
    let vCode:=fun z : Fin b=>(packedLabelWord w σ m i v).toNat.testBit z.val
    ∀ (seed work : Fin h→Bool) (tail : List Bool),
    HeaderImage a base start (counterRecordPrefix h b c seed work uCode vCode q old r++tail) →
    b≤ w → 3*g+1≤ w → 2≤ w → 456≤ base → bank<2^w → base+bank/w+1<2^w → 2*(c+2)<2^w →
    a.mem 1=BitVec.ofNat w start → (a.mem 25).toNat=w → (a.mem 26).toNat=base →
    (a.mem 30).toNat=bank → (a.mem 31).toNat=g → (a.mem 33).toNat=c+2 →
    a.mem 34=BitVec.ofNat w (340*hashB σ m) → a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) →
    (a.mem 36).toNat=b → a.mem 37=packedLabelWord w σ m i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
    let hit:=triggerHit u v c q x
    let pkt:=fusedPacket c () (fun _ _=>()) id (.marker i) x hit r.val ()
    let remaining:=(padEmit c (.marker i) x hit r).2
    let next:=counterRecordPrefix h b c seed work uCode vCode (triggerRead u c q x) 0 remaining++tail
    let area:=Finset.Ico 408 456∪((Finset.range 48∪putFieldCells base pos w)∪{150,152,154,155,156})
    ∃ tm,let d:=run Q ω a tm
      d.pc=sweepRouteTarget partialPC closePC paddedPC pkt.padding pkt.complete.isSome ∧
      HeaderImage d base start next ∧ (∀ k<48,d.mem k=a.mem k) ∧
      d.mem 150=BitVec.ofNat w pkt.padding ∧ d.mem 152=BitVec.ofNat w pkt.padding ∧
      (∀ z,z< pos ∨ bank≤ z → readBit d.mem base z=readBit a.mem base z) ∧
      (∀ k,48≤ k → k< base → (k<150 ∨ 156< k) → (k<408 ∨ 456≤ k) → d.mem k=a.mem k) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      ∀ t≤ tm,(run Q ω a t).written⊆a.written∪area := by
  intro Q h g b pos bank uCode vCode seed work tail image fit room wide safe pointer address scaleFit ptr ww heap loc height arity scale root width child alphabet lev hit pkt remaining next area
  let copy:=(copyBank 0 408 48).map Assignment.instr
  let p:=pre++copy
  let e:=p++sweepAfterChildCode
  let finish:=sweepRouteTail partialPC closePC paddedPC
  have copyLen : copy.length=48:=by simp [copy]
  have atP : p.length=pre.length+48:=by simp only [p,List.length_append,copyLen]
  have eqn : Q=e++finish++post:=by simp only [Q,sweepDispatchCode,e,p,copy,finish,List.append_assoc]
  have copyAt (j : ℕ) (hj : j<48) : Q[a.pc+j]?=(copyBank 0 408 48)[j]?.map Assignment.instr:=by
    have z:=inline_append pre copy (sweepAfterChildCode++finish++post) j (copyLen ▸ hj)
    simpa only [pc,Q,copy,sweepDispatchCode,finish,List.append_assoc,List.getElem?_map] using z
  let s:=run Q ω a 48
  obtain ⟨pcS,save,keep,si,so,sc,sw⟩:=copy_register_bank (src:=0) (dst:=408) ω a (Or.inl (by decide)) copyAt
  have low (n : ℕ) (hn : n<48) : s.mem n=a.mem n:=keep n (Or.inl (by omega))
  have lowN (n : ℕ) (hn : n<48):=(congrArg BitVec.toNat (low n hn))
  have bytes (k : ℕ) : readBit s.mem base k=readBit a.mem base k:=by
    unfold readBit;rw [keep _ (Or.inr (safe.trans (Nat.le_add_right ..)))]
  have ready : s.pc=p.length:=pcS.trans (by rw [pc,atP])
  have atControl (j : ℕ) (hj : j< sweepAfterChildCode.length) : Q[s.pc+j]?=sweepAfterChildCode[j]? :=by
    have z:=inline_append p sweepAfterChildCode (finish++post) j hj
    simpa only [ready,eqn,e,List.append_assoc] using z
  let f:=run Q ω s sweepAfterChildCode.length
  have imS : HeaderImage s base start (counterRecordPrefix h b c seed work uCode vCode q old r++tail):=fun z hz=>(bytes _).trans (image z hz)
  obtain ⟨pcF,fi,fo,fc,pad,carry,controls,zeros,fregs,fext,fw⟩:=sweep_pass_after_child_framed Q ω s atControl u v x ug vg cg q old r
    seed work tail imS fit room wide (by omega) pointer address ((low 1 (by decide)).trans ptr)
    ((lowN 25 (by decide)).trans ww) ((lowN 26 (by decide)).trans heap) ((lowN 30 (by decide)).trans loc)
    ((lowN 31 (by decide)).trans height) ((lowN 33 (by decide)).trans arity)
    ((low 34 (by decide)).trans scale) ((low 35 (by decide)).trans root) ((lowN 36 (by decide)).trans width)
    ((low 37 (by decide)).trans child) ((lowN 39 (by decide)).trans alphabet) ((lowN 40 (by decide)).trans lev)
  have rem : pkt.remaining=remaining.val:=fused_countdown c () (fun _ _=>()) id (.marker i) x hit r ()
  have imgF : HeaderImage f base start next:=sweep_record_update s f seed work uCode vCode q (triggerRead u c q x)
    r old remaining tail imS (rem ▸ controls) zeros fext
  have atF : f.pc=e.length:=pcF.trans (by simp only [ready,e,List.length_append])
  have saved (k : ℕ) (hk : k<48) : f.mem (408+k)=a.mem k:=(fregs _ (by omega) (by omega)).trans (by simpa only [Nat.zero_add] using save k hk)
  have sz : pkt.padding< c+2:=by
    dsimp only [pkt,fusedPacket]
    split
    · exact r.isLt
    · cases r.val <;> simp
  have route:=sweep_restore_route e post ω f a partialPC closePC paddedPC pkt.padding pkt.complete.isSome atF safe saved carry pad wide (by omega)
  change ∃ t,let z:=run (e++finish++post) ω f t; _ at route
  rw [←eqn] at route
  obtain ⟨t,whereAt,restore,count1,count2,unchanged,registers,zi,zo,zc,zw⟩:=route
  have saveBound : s.written⊆a.written∪area:=by
    intro k hk
    rcases (sw k).mp hk with old|new
    · exact Finset.mem_union_left _ old
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr new))
  have cf : Finset.range 48∪putFieldCells base pos w⊆area:=Finset.subset_union_left.trans Finset.subset_union_right
  have rf : Finset.range 48∪({150,152,154,155,156}:Finset ℕ)⊆area:= Finset.union_subset
    (Finset.subset_union_left.trans cf) (Finset.subset_union_right.trans Finset.subset_union_right)
  have childBound : f.written⊆a.written∪area:=(fw _ le_rfl).trans (Finset.union_subset saveBound (cf.trans Finset.subset_union_right))
  have resultBound:=(zw t le_rfl).trans (Finset.union_subset childBound (rf.trans Finset.subset_union_right))
  have sum : run Q ω a (48+(sweepAfterChildCode.length+t))=run Q ω f t:=by rw [run_add,run_add Q ω s]
  refine ⟨48+(sweepAfterChildCode.length+t),?_⟩
  dsimp only
  rw [sum]
  exact ⟨whereAt,fun j hj=>(unchanged _).trans (imgF j hj),restore,count1,count2,fun j hj=>(unchanged _).trans ((fext j hj).trans (bytes j)),
    fun k lo hi flags noShadow=>(registers k lo flags).trans ((fregs k lo hi).trans (keep k noShadow)),
    zi.trans (fi.trans si),zo.trans (fo.trans so),zc.trans (fc.trans sc),fun k hk=>(run_written_mono Q ω a hk).trans (sum ▸ resultBound)⟩

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassShortGroup -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

theorem sweep_short_absorb_length (entry : ℕ) : (sweepShortAbsorb entry).length=375 := rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassMarker -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM

theorem sweep_marker_op {Q : Program} {w σ m i n : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (site : ∀ j< sweepMarkerOps.length,Q[a.pc+j]?=sweepMarkerOps[j]?.map Assignment.instr)
    (fit : levelBits σ m i≤ w) (level : (a.mem 40).toNat=i) (size : (a.mem 39).toNat=σ)
    (width : (a.mem 36).toNat=levelBits σ m i) (count : (a.mem 150).toNat=n+1) (small : 2*(n+1)<2^w) :
    let z:=run Q ω a sweepMarkerOps.length
    z.pc=a.pc+sweepMarkerOps.length ∧ z.mem 37=packedLabelWord w σ m i (.marker i) ∧
    (z.mem 150).toNat=n ∧ (z.mem 151).msb=decide (n=0) ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
    (∀ j,j∉({7,8,9,37,150,151}:Finset ℕ) → z.mem j=a.mem j) ∧
    ∀ t≤ sweepMarkerOps.length,(run Q ω a t).written⊆a.written∪{7,8,9,37,150,151} := by
  intro z
  have positive : 0< levelBits σ m i:=by
    cases i with
    | zero => exact Nat.clog_pos (by decide : 1<2) (by omega : 1< σ+2)
    | succ => simp [levelBits]
  have hw:=positive.trans_le fit
  have one : (1:BitVec w).toNat=1:=BitVec.toNat_one hw
  have lev : a.mem 40=0 ↔ i=0:=by rw [←BitVec.toNat_inj,level];rfl
  have sign : eqWord (a.mem 40) 0=MachineProof.bitWord w (decide (i=0)):=by simp only [eqWord_correct,lev]
  have lower : (1:BitVec w)≤ a.mem 36:=by rw [BitVec.le_def,one,width];omega
  have lower2 : (1:BitVec w)≤ a.mem 150:=by rw [BitVec.le_def,one,count];omega
  have shift : (a.mem 36-1).toNat=levelBits σ m i-1:=by rw [BitVec.toNat_sub_of_le lower,one,width]
  have dec : (a.mem 150-1).toNat=n:=by rw [BitVec.toNat_sub_of_le lower2,count,one];omega
  have alpha : a.mem 39+1=BitVec.ofNat w (σ+1):=by rw [←size,BitVec.ofNat_add];simp
  obtain ⟨pc,mem,ic,oc,cc,writes⟩:=reg_circuit Q ω sweepMarkerOps a site
  change z.mem=regEval sweepMarkerOps a.mem at mem
  let pw:=(1:BitVec w) <<< (a.mem 36-1).toNat
  have form : z.mem 37=((a.mem 39+1)-pw)*eqWord (a.mem 40) 0+pw:=by
    rw [mem];simp [sweepMarkerOps,pw,regEval,Assignment.apply,RegOp.eval,eqOps,eqWord]
  have marker : z.mem 37=packedLabelWord w σ m i (.marker i):=by
    rw [form,sign,packed_marker_word w σ m i fit]
    by_cases root : i=0
    · rw [if_pos root]
      have v : MachineProof.bitWord w (decide (i=0))=1:=by simp [root,MachineProof.bitWord]
      rw [v,mul_one,sub_add_cancel,alpha]
    · rw [if_neg root]
      have v : MachineProof.bitWord w (decide (i=0))=0:=by simp [root,MachineProof.bitWord]
      rw [v,mul_zero,zero_add]
      exact congrArg (fun p=>(1:BitVec w) <<< p) shift
  have cnt : (z.mem 150).toNat=n:=by rw [mem];exact dec
  have test : (z.mem 151).msb=decide (n=0):=by
    rw [mem];change ((a.mem 150-1)-1).msb=_
    rw [header_zero_test hw _ (by rw [dec];omega),dec]
  have used : regCells sweepMarkerOps⊆({7,8,9,37,150,151}:Finset ℕ):=by decide
  refine ⟨pc,marker,cnt,test,ic,oc,cc,?_,?_⟩
  · intro j away;rw [mem];exact regEval_preserves _ _ _ (fun h=> away (used h))
  · intro t ht;exact (run_written_mono Q ω a ht).trans (writes.le.trans (Finset.union_subset_union_right used))

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassMarkerRun -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM

theorem MarkerEffect.trans {w base first stop : ℕ} {area : Finset ℕ} {a b c : Config w}
    (h : MarkerEffect base first stop area a b) (f : MarkerEffect base first stop area b c) :
    MarkerEffect base first stop area a c :=
  ⟨fun j hj=>(f.bits j hj).trans (h.bits j hj),fun j lo hi x y outside=>(f.registers j lo hi x y outside).trans (h.registers j lo hi x y outside),
   f.input.trans h.input,f.output.trans h.output,f.coins.trans h.coins,f.writes.trans (Finset.union_subset h.writes Finset.subset_union_right)⟩

theorem MarkerEffect.jump {w base first stop : ℕ} {area : Finset ℕ} (a : Config w) (pc : ℕ) :
    MarkerEffect base first stop area a {a with pc:=pc}:=⟨by intros;rfl,by intros;rfl,rfl,rfl,rfl,Finset.subset_union_left⟩

set_option maxRecDepth 8000
theorem sweep_marker_run {w σ m i base first stop begin last : ℕ}
    (pre absorb post : Program) (ω : ℕ→BitVec w) (area : Finset ℕ) (G : ℕ→(ℕ→BitVec w)→Prop)
    (large : 152≤ base) (charge : sweepMarkerCells⊆area) (fit : levelBits σ m i≤ w)
    (relocate : ∀ r a b,G r a → (∀ j,j∉sweepMarkerCells → b j=a j) → G r b)
    (args : ∀ r mem,G r mem → (mem 40).toNat=i ∧ (mem 39).toNat=σ ∧ (mem 36).toNat=levelBits σ m i) :
    let Q:=pre++sweepMarkerPrefix pre.length absorb++post
    let atBody:=pre.length+14
    let atJump:=atBody+absorb.length
    let atEnd:=pre.length+15+absorb.length
    (∀ p,begin≤ p → p< last → ∀ a : Config w,a.pc=atBody → G p a.mem → a.mem 37=packedLabelWord w σ m i (.marker i) →
       ∃ b,Reach Q ω a b ∧ b.pc=atJump ∧ G (p+1) b.mem ∧ b.mem 150=a.mem 150 ∧ MarkerEffect base first stop area a b) →
    ∀ count p,begin≤ p → p+count=last → ∀ a : Config w,a.pc=pre.length → G p a.mem → (a.mem 150).toNat=count+1 →
      2*(count+1)<2^w →
      ∃ d,Reach Q ω a d ∧ d.pc=atEnd ∧ G last d.mem ∧ d.mem 37=packedLabelWord w σ m i (.marker i) ∧
        (d.mem 150).toNat=0 ∧ MarkerEffect base first stop area a d := by
  intro Q atBody atJump atEnd push
  let mark:=sweepMarkerOps.map Assignment.instr
  let test:Program:=[.bltz 151 atEnd]
  let go:Program:=[.jmp pre.length]
  have lm : mark.length=13:=rfl
  have ltst : test.length=1:=rfl
  have l0 : (pre++mark).length=pre.length+13:=by rw [List.length_append,lm]
  have l1 : (pre++mark++test).length=atBody:=by rw [List.length_append,l0,ltst]
  have l2 : (pre++mark++test++absorb).length=atJump:=by rw [List.length_append,l1]
  have code : Q=pre++mark++test++absorb++go++post:=by simp only [Q,sweepMarkerPrefix,go,test,mark,atEnd,List.append_assoc]
  have ms (j : ℕ) (hj : j< sweepMarkerOps.length) : Q[pre.length+j]?=sweepMarkerOps[j]?.map Assignment.instr:=by
    have h:=inline_append pre mark (test++absorb++go++post) j (by simpa only [mark,List.length_map] using hj)
    simpa only [code,mark,List.getElem?_map,List.append_assoc] using h
  have branch : Q[pre.length+13]?=some (.bltz 151 atEnd):=by
    have h:=inline_append (pre++mark) test (absorb++go++post) 0 (by decide : 0<1)
    simpa only [code,List.append_assoc,l0,Nat.add_zero,List.getElem?_cons_zero,test] using h
  have back : Q[atJump]?=some (.jmp pre.length):=by
    have h:=inline_append (pre++mark++test++absorb) go post 0 (by decide : 0<1)
    simpa only [code,l2,Nat.add_zero,List.getElem?_cons_zero,go] using h
  intro count
  induction count with
  | zero =>
    intro p _ position a pc state number small
    have arg:=args p a.mem state
    let b:=run Q ω a sweepMarkerOps.length
    obtain ⟨loc,digit,numb,sign,ib,ob,cb,keep,used⟩:=sweep_marker_op (n:=0) ω a (pc ▸ ms) fit arg.1 arg.2.1 arg.2.2 number small
    let z:Config w:={b with pc:=atEnd}
    have atB : b.pc=pre.length+13:=by rw [←pc];exact loc
    have next : step Q ω b=z:=by rw [step,atB,branch];change (if (b.mem 151).msb=true then _ else _)=_;rw [sign];rfl
    have region : MarkerEffect base first stop area a b:=by
      refine ⟨?_,?_,ib,ob,cb,(used _ le_rfl).trans (Finset.union_subset_union_right charge)⟩
      · intro j _;unfold readBit;rw [keep _ (by have:=Nat.le_add_right base (j/w);simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
      · intro j lo hi n1 n2 _;apply keep;simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega
    refine ⟨z,(show Reach Q ω a b from ⟨_,rfl⟩).trans (Reach.one next),rfl,?_,digit,numb,region.trans (MarkerEffect.jump b atEnd)⟩
    simpa only [←position,Nat.add_zero] using relocate p _ _ state keep
  | succ n ih =>
    intro p lo eqn a pc state number small
    have arg:=args p a.mem state
    let b:=run Q ω a sweepMarkerOps.length
    obtain ⟨loc,digit,numb,sign,ib,ob,cb,keep,used⟩:=sweep_marker_op (n:=n+1) ω a (pc ▸ ms) fit arg.1 arg.2.1 arg.2.2 number small
    let z:Config w:={b with pc:=atBody}
    have atB : b.pc=pre.length+13:=by rw [←pc];exact loc
    have next : step Q ω b=z:=by rw [step,atB,branch];change (if (b.mem 151).msb=true then _ else _)=_;rw [sign];rfl
    have region : MarkerEffect base first stop area a b:=by
      refine ⟨?_,?_,ib,ob,cb,(used _ le_rfl).trans (Finset.union_subset_union_right charge)⟩
      · intro j _;unfold readBit;rw [keep _ (by have:=Nat.le_add_right base (j/w);simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
      · intro j lo hi n1 n2 _;apply keep;simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega
    have zstate : G p z.mem:=relocate p _ _ state keep
    obtain ⟨f,steps,whereAt,newState,remain,body⟩:=push p lo (by omega) z rfl zstate digit
    let d:Config w:={f with pc:=pre.length}
    have jump : step Q ω f=d:=by rw [step,whereAt,back]
    obtain ⟨e,tail,finish,summary,lastDigit,empty,tailFrame⟩:=ih (p+1) (by omega) (by omega) d rfl newState
      ((congrArg BitVec.toNat remain).trans numb) (by omega)
    exact ⟨e,(show Reach Q ω a b from ⟨_,rfl⟩).trans ((Reach.one next).trans (steps.trans ((Reach.one jump).trans tail))),
      finish,summary,lastDigit,empty,region.trans ((MarkerEffect.jump b atBody).trans (body.trans ((MarkerEffect.jump f pre.length).trans tailFrame)))⟩

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassShortCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof HashProof

set_option maxRecDepth 16000
@[simp] theorem sweep_dispatch_length (p c m : ℕ) : (sweepDispatchCode p c m).length=340:=rfl
@[simp] theorem sweep_short_close_length (entry : ℕ) : (sweepShortCloseCode entry).length=714:=by
  simp only [sweepShortCloseCode,List.length_append,List.length_map,copyBank_length,show readShortBank.length=30 from rfl,
    show ∀ x,(shortRecordCallCode x).length=144 from fun _=> rfl,show ∀ x,(guardedPaddingCode x).length=140 from fun _=> rfl,
    show hashGuardedAlphaCode.length=157 from rfl,show ∀ e r,(trainedGroupReturnCode e r 44).length=90 from fun _ _=> rfl,
    show (sweepRestartCode 408).length=115 from rfl];rfl
@[simp] theorem sweep_marker_prefix_length (entry : ℕ) (body : Program) :
    (sweepMarkerPrefix entry body).length=15+body.length:=by
  simp only [sweepMarkerPrefix,List.length_append,List.length_map,show sweepMarkerOps.length=13 from rfl,List.length_cons,List.length_nil];omega
@[simp] theorem sweep_short_evaluator_length (entry ret : ℕ) : (sweepShortEvaluator entry ret).length=2199:=by
  simp only [sweepShortEvaluator,List.length_append,sweep_dispatch_length,sweep_short_absorb_length,
    sweep_short_close_length,sweep_marker_prefix_length,show ∀ r,(sweepShortPartialReturn r).length=3 from fun _=> rfl,
    show ∀ r,(sweepShortParentReturn r).length=2 from fun _=> rfl]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupTrace -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof GroupReader

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

theorem bank_at (start : ℕ) (work : Fin (countHashBits σ m L.i L.c)→Bool) : start+(g.front work).length=g.bank start:=by
  simp only [front,bank,counter_record_prefix_length]

theorem Ready.args {base start pos : ℕ} {a : Config w} (h : g.Ready base start pos a) (x : Label)
    (label : a.mem 37=packedLabelWord w σ m L.i x) : LongChildArgs a σ m L.i L.c base start x :=
  ⟨h.ptr,h.ww,h.baseReg,h.depth,h.count,h.prime,h.scale,h.root,h.bits,label⟩

theorem Ready.reframe {base start pos next : ℕ} {a b : Config w} (h : g.Ready base start pos a)
    (image : ∃ work,HeaderImage b base start (g.image work next)) (park : ParkedChild b σ m L.i L.c base start g.row (g.children.take next))
    (reg : ∀ l∈rowRegs,b.mem l=a.mem l) : g.Ready base start next b := by
  have nreg (l : ℕ) (hl : l∈rowRegs):=(congrArg BitVec.toNat (reg l hl))
  refine ⟨image,park,?_,(reg 1 (by decide)).trans h.ptr,(nreg 2 (by decide)).trans h.ww,(nreg 3 (by decide)).trans h.baseReg,
    (reg 10 (by decide)).trans h.depth,(reg 12 (by decide)).trans h.count,(nreg 32 (by decide)).trans h.prime,
    (nreg 33 (by decide)).trans h.arity,(reg 34 (by decide)).trans h.scale,(reg 35 (by decide)).trans h.root,
    (nreg 36 (by decide)).trans h.bits,(nreg 38 (by decide)).trans h.exp,(nreg 39 (by decide)).trans h.alphabet,(nreg 40 (by decide)).trans h.level⟩
  constructor <;> rw [reg _ (by decide)] <;>
    first | exact h.stack.start | exact h.stack.height | exact h.stack.radix | exact h.stack.ww |
      exact h.stack.area | exact h.stack.field | exact h.stack.precision

theorem Ready.during {base start pos : ℕ} {a b : Config w} (h : g.Ready base start pos a)
    (heap : ∀ bit,readBit b.mem base bit=readBit a.mem base bit)
    (reg : ∀ l∈rowRegs,b.mem l=a.mem l) : g.Ready base start pos b := by
  obtain ⟨work,image⟩:=h.image
  exact h.reframe g ⟨work,fun j hj=>(heap _).trans (image j hj)⟩ (h.parked.during (fun j _ _=> heap j)) reg

end LongGroupTrace

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupAbsorb -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
attribute [local irreducible] DynBrooks.run

theorem long_group_absorb_length (save entry : ℕ) : (longGroupAbsorb save entry).length=966:=by
  simp only [longGroupAbsorb,LongChildBody,List.length_append,long_child_counter_length,List.length_map,copyBank_length,
    show alphaRecordCallCode.length=162 from rfl]

theorem long_group_absorb {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    LongGroupAbsorbSpec P T seed j pre post ω base start save := by
  unfold LongGroupAbsorbSpec
  intro Q L g nextPC S A side Z idx p valid group ix x div kids vals fits geom cap room a pc ready child
  let body:=pre++LongChildBody save pre.length
  let restore:=(copyBank save 0 41).map Assignment.instr
  have eqQ : pre++LongChildBody save pre.length++(restore++post)=Q:=by simp only [Q,longGroupAbsorb,restore,List.append_assoc]
  have full : Q=body++restore++post:=by simp only [Q,longGroupAbsorb,restore,body,List.append_assoc]
  have lb : body.length=pre.length+925:=by
    simp only [body,LongChildBody,List.length_append,long_child_counter_length,show alphaRecordCallCode.length=162 from rfl]
  let m:=P.length
  let n:=T.length
  let dt:=Nat.clog 2 g
  let width:=slotBits (kCnt σ m) n
  let G:=counterChildLabels L S A (p/g)
  let vs:=payloadCounterInputs σ m L S A (p/g)
  let ds:=fun i=> let s:=(vs.take i).foldl (slotsRead (kCnt σ m) n) (emptySlotStack (kCnt σ m) n dt);s.1++[s.2]
  let pred:=fun i=>(G.take i).foldl (alphaRead L.i L.u L.v) none
  have labels : group.children=G:=by simpa only [G,div] using kids
  have values : group.values=vs:=by simpa only [vs,div] using vals
  have dsEq (i : ℕ) : group.slots i=ds i:=by simp only [LongGroupTrace.slots,values,ds];rfl
  have prEq (i : ℕ) : group.pred i=pred i:=by simp only [LongGroupTrace.pred,labels,pred]
  obtain ⟨work,image⟩:=ready.image
  have imA:=image
  simp only [LongGroupTrace.image,dsEq,prEq] at imA
  have headEq:=group.bank_at start work
  have stA:=ready.parked
  rw [labels] at stA
  have depth : group.row.length=childProjectionDepth σ m L.i L.c:=by simp [LongGroupTrace.row,childProjectionDepth,m]
  have pars : PadParameters w (kCnt σ m) base (start+(group.front work).length) width dt a:=by
    rw [headEq];exact ready.stack
  have footEq : start+(group.front work).length+(dt+1)*width=group.foot start:=by rw [headEq];rfl
  have call:=persistent_long_child P T seed hm hmn short hn alphabet word j live pre (restore++post) ω low safe
    S A side p valid (counterRecordSeed group.seed) work group.trigger group.residue group.countdown group.done group.spare
    group.row depth geom fits a pc (ready.args group _ child) stA pars
    (footEq.symm ▸ cap) (footEq.symm ▸ room) imA ready.exp ready.alphabet ready.level
  change PersistentLongResult (pre++LongChildBody save pre.length++(restore++post)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at call
  rw [eqQ] at call
  obtain ⟨t,work',loc,park,imageB,_,alphaB,_,shadow,high,mask,ib,ob,cb,used⟩:=call
  let b:=run Q ω a t
  have atB : b.pc=body.length:=loc.trans lb.symm
  have site (j : ℕ) (hj : j<41) : Q[b.pc+j]?=(copyBank save 0 41)[j]?.map Assignment.instr:=by
    rw [atB,full];simpa only [restore,List.getElem?_map] using inline_append body restore post j (by simpa [restore] using hj)
  let e:=run Q ω b 41
  obtain ⟨locE,back,frame,ie,oe,ce,wr⟩:=copy_register_bank (src:=save) (dst:=0) ω b (.inr (by omega)) site
  have lowE (l : ℕ) (hl : l<41) : e.mem l=a.mem l:=(by simpa only [Nat.zero_add] using back l hl : e.mem l=b.mem (save+l)).trans (shadow l (by omega))
  have bits (l : ℕ) : readBit e.mem base l=readBit b.mem base l:=by
    unfold readBit;rw [frame _ (.inr (by have:=Nat.le_add_right base (l/w);omega))]
  let pos:=p%g+1
  have imageE : HeaderImage e base start (group.image work' pos):=by
    simp only [LongGroupTrace.image,dsEq,prEq]
    exact fun j hj=>(bits _).trans (imageB j hj)
  have readyE : group.Ready base start pos e:=ready.reframe group ⟨work',imageE⟩
    (by rw [labels];exact park.during (fun j _ _=> bits j))
    (fun l hl=> lowE l (Finset.mem_range.mp ((by decide : LongGroupTrace.rowRegs⊆Finset.range 41) hl)))
  have sum : run Q ω a (t+41)=e:=run_add ..
  refine ⟨t+41,?_,?_⟩
  · rw [sum]
    refine ⟨locE.trans (by rw [atB,lb]),readyE,?_,?_,ie.trans ib,oe.trans ob,ce.trans cb,?_,lowE⟩
    · rw [prEq]
      exact (frame 44 (.inr (by decide))).trans alphaB
    · intro bit out
      exact (bits _).trans (mask bit (by change bit< start ∨ start+(group.front work).length+(dt+1)*width+5≤ bit;rw [headEq];exact out))
    · intro l lo hi hs;exact (frame l (.inr (by omega))).trans (high l lo hi hs)
  · intro u hu;apply (run_written_mono Q ω a hu).trans
    rw [sum]
    have bound:=used t le_rfl
    change b.written⊆a.written∪longChildCells w σ m L.i L.c base start save (start+(group.front work).length)
      (start+(group.front work).length+dt*width) (start+(group.front work).length+(dt+1)*width) at bound
    rw [headEq] at bound
    intro l hl
    rcases (wr l).mp hl with inB|inRegs
    · exact bound inB
    · have small : l∈Finset.range 60:=Finset.mem_range.mpr (by omega)
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ small))))

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildProtectedFinish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem long_hash_finish_length (entry : ℕ) : (longChildHashFinishCode entry).length=807 := by
  have l : (scannedCallbackCode entry).length=66:=rfl
  have m : resumeLabelCode.length=34:=rfl
  have r : (projectionHashReturnCode (entry+100)).length=707:=rfl
  simp only [longChildHashFinishCode,List.length_append,l,m,r]

end ExactPatternStream.HashProof
end

/- Stage.LongGroupClose -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
attribute [local irreducible] DynBrooks.run

theorem long_group_close {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    LongGroupCloseSpec P T seed j pre post ω base start save := by
  unfold LongGroupCloseSpec
  intro L D g labelWidth width Q endPC S A parents side idx emitted group parent kids vals seedAt fits mode geom widths gFits cap room a x pc ready label alpha
  let G:=counterChildLabels L S A idx
  let vs:=payloadCounterInputs σ P.length L S A idx
  let dt:=Nat.clog 2 g
  let state:=vs.foldl (slotsRead (kCnt σ P.length) T.length) (emptySlotStack (kCnt σ P.length) T.length dt)
  let pred:=G.foldl (alphaRead L.i L.u L.v) none
  obtain ⟨size,_,_⟩:=reachable_emitted_counter_domain P T seed hm hmn short j live idx S A parents side emitted
  change vs.length=g at size
  have mapCount : G.map (cntOf σ P.length)=vs:=by simp [G,counterChildLabels,payloadCounterInputs,vs,List.map_map,Function.comp_def]
  have kg : G.length=g:=by simpa only [←mapCount,List.length_map] using size
  have cg : group.children.take g=G:=by rw [kids];exact List.take_of_length_le kg.le
  have sg : group.slots g=state.1++[state.2]:=by
    simp only [LongGroupTrace.slots,vals]
    rw [show (payloadCounterInputs σ P.length L S A idx).take g=vs from List.take_of_length_le size.le]
  have ag : group.pred g=pred:=by simp only [LongGroupTrace.pred,cg,pred]
  have park:=ready.parked
  rw [cg] at park
  simp only [LongGroupTrace.row,seedAt] at park
  obtain ⟨work,img⟩:=ready.image
  simp only [LongGroupTrace.image,sg,ag] at img
  have headEq:=group.bank_at start work
  let bank:=start+(group.front work).length
  let root:=bank+dt*width
  have footEq : root+width=group.foot start:=by
    dsimp only [root,bank];rw [headEq];simp only [LongGroupTrace.foot,Nat.succ_mul,Nat.add_assoc,dt,g,width]
  have rootLe : root≤ group.foot start:=footEq ▸ Nat.le_add_right root width
  have pars : PadParameters w (kCnt σ P.length) base bank width dt a:=by dsimp only [bank];rw [headEq];exact ready.stack
  have alphaA:=alpha
  rw [ag] at alphaA
  have effect:=close_parked_emitted_group P T seed hm hmn short hn alphabet word j live pre post ω low safe S A parents side idx emitted
    (counterRecordSeed group.seed) work group.trigger group.residue group.countdown group.done group.spare a x pc
    (ready.args group x label) fits mode geom park pars ready.arity ready.exp alphaA
    widths gFits (rootLe.trans_lt cap) ((Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right rootLe) base)).trans_lt room) img
  obtain ⟨t,work',loc,parentZ,pad,carry,flag,imgZ,frame,iz,oz,cz,high,shadow,used⟩:=effect
  refine ⟨t,⟨loc,parentZ,pad,carry,flag,⟨work',?_⟩,?_,iz,oz,cz,high,shadow⟩,?_⟩
  · exact imgZ
  · intro l out
    apply frame
    change l< start ∨ root+width+3≤ l
    rwa [footEq]
  · intro u hu
    have h:=used u hu
    change _⊆a.written∪((Finset.Ico save (save+48)∪childProjectionCells w σ P.length L.i L.c base start)∪
      ((stackSpan w base bank root∪{32,34,35})∪(Finset.range 48∪putFieldCells base root w))) at h
    dsimp only [root,bank] at h
    rw [headEq] at h
    exact h

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupRearm -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

theorem rearm_closed_long_group {w σ m n base start save : ℕ} {L : Level} (group : LongGroupTrace w σ m n L)
    (pre post : Program) (ω : ℕ→BitVec w) (low : 60≤ save) (safe : save+48≤ base)
    (a old : Config w) (pc : a.pc=pre.length) (x : Label) (args : LongChildArgs old σ m L.i L.c base start x)
    (shadow : ∀ l<48,a.mem (save+l)=old.mem l) (padding : a.mem 21=old.mem 21)
    (image : ∃ work,HeaderImage a base start (group.image work 0))
    (fits : ChildProjectionFits w σ m L.i L.c base start)
    (geom : childProjectionEnd σ m L.i L.c start≤ start+2*countHashBits σ m L.i L.c)
    (room : base+group.foot start/w+1<2^w) :
    let Q:=pre++longRearmCode save pre.length++post
    let R:=Finset.Ico save (save+48)∪childProjectionCells w σ m L.i L.c base start
    ∃ tm,group.rearmed base start save (pre.length+261) a (run Q ω a tm) ∧
      ∀ u≤ tm,(run Q ω a u).written⊆a.written∪R := by
  intro Q R
  let stash:=(stashLongParent save).map Assignment.instr
  let copy:=(copyBank save 0 41).map Assignment.instr
  let p:=pre++stash
  let ps:=p++copy
  let kernel:=scannedFreshGroupCode (pre.length+43)
  let f:=ps++kernel
  let ret:=(returnLongParent save).map Assignment.instr
  have pLen : p.length=pre.length+2:=by simp only [p,List.length_append,show stash.length=2 from rfl]
  have psLen : ps.length=pre.length+43:=by simp only [ps,List.length_append,pLen,copy,List.length_map,copyBank_length]
  have fLen : f.length=pre.length+257:=by simp only [f,List.length_append,psLen,show kernel.length=214 from rfl]
  have full : Q=f++ret++post:=by simp only [Q,longRearmCode,f,kernel,ps,p,copy,stash,ret,List.append_assoc]
  have qs : ps++scannedFreshGroupCode ps.length++(ret++post)=Q:=by rw [psLen,full];simp only [f,kernel,List.append_assoc]
  let b:=run Q ω a 2
  have s1 (j : ℕ) (hj : j<(stashLongParent save).length) : Q[a.pc+j]?=(stashLongParent save)[j]?.map Assignment.instr:=by
    have hit:=inline_append pre stash (copy++(kernel++(ret++post))) j (by simpa only [stash,List.length_map] using hj)
    simpa only [full,f,ps,p,pc,stash,List.append_assoc,List.getElem?_map] using hit
  obtain ⟨pcB,memB,ib,ob,cb,wb⟩:=reg_circuit Q ω (stashLongParent save) a s1
  have holdB (j : ℕ) (n1 : j≠save+46) (n2 : j≠save+47) : b.mem j=a.mem j:=by
    rw [show b.mem=regEval (stashLongParent save) a.mem from memB]
    exact regEval_preserves _ _ _ (by simp [stashLongParent,regCells,n1,n2])
  have sh1 : b.mem (save+46)=a.mem 37:=by
    rw [show b.mem=regEval (stashLongParent save) a.mem from memB]
    simp [stashLongParent,regEval,Assignment.apply,RegOp.eval,show save+46≠save+47 by omega]
  have sh2 : b.mem (save+47)=a.mem 44:=by
    rw [show b.mem=regEval (stashLongParent save) a.mem from memB]
    simp [stashLongParent,regEval,Assignment.apply,RegOp.eval,show 44≠save+46 by omega]
  have locB : b.pc=p.length:=pcB.trans (by rw [pLen,pc];rfl)
  let c:=run Q ω b 41
  have s2 (j : ℕ) (hj : j<41) : Q[b.pc+j]?=(copyBank save 0 41)[j]?.map Assignment.instr:=by
    have hit:=inline_append p copy (kernel++(ret++post)) j (by simpa [copy] using hj)
    simpa only [full,f,ps,locB,List.append_assoc,copy,List.getElem?_map] using hit
  obtain ⟨pcC,back,stay,ic,oc,cc,wc⟩:=copy_register_bank (src:=save) (dst:=0) ω b (.inr (by omega)) s2
  have before (j : ℕ) (hj : j<41) : c.mem j=old.mem j:=
    (show c.mem j=b.mem (save+j) from by simpa only [Nat.zero_add] using back j hj).trans
      ((holdB _ (by omega) (by omega)).trans (shadow j (by omega)))
  have arg : LongChildArgs c σ m L.i L.c base start x:=by
    constructor <;> rw [before _ (by decide)] <;>
      first | exact args.ptr | exact args.word | exact args.heap | exact args.depth | exact args.count |
      exact args.prime | exact args.scale | exact args.root | exact args.wid | exact args.label
  have outside (j : ℕ) (ge : save+48≤ j) : c.mem j=a.mem j:=
    (stay _ (.inr (by omega))).trans (holdB _ (by omega) (by omega))
  have heapC (j : ℕ) : readBit c.mem base j=readBit a.mem base j:=by
    unfold readBit;rw [outside _ (safe.trans (Nat.le_add_right ..))]
  obtain ⟨oldWork,im⟩:=image
  let h:=countHashBits σ m L.i L.c
  let d:=childProjectionDepth σ m L.i L.c
  let q:=hashQ (hashB σ m)
  have first : HeaderImage c base start (List.ofFn (counterRecordSeed (cap:=h) group.seed)):=by
    have pref:=((header_image_append_iff a _ _).mp im).1
    simp only [LongGroupTrace.front,counterRecordPrefix,List.append_assoc] at pref
    have seedImage:=((header_image_append_iff a _ _).mp pref).1
    exact fun j hj=>(heapC _).trans (seedImage j hj)
  have endA : start+h+h≤ group.bank start:=by
    unfold LongGroupTrace.bank LongGroupTrace.front
    rw [counter_record_prefix_length]
    dsimp only [h];omega
  have endFoot : start+h+h≤ group.foot start:=endA.trans (Nat.le_add_right ..)
  have finalRoom := (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) endFoot) base)).trans_lt room
  have both : d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ h:=by
    change (start+h+(d*(4*q+2)+4*q))+(d+1)*(4*q+2)≤ start+2*h at geom;omega
  have seedFit : q*(2*d)≤ h:=by
    have mono:=Nat.mul_le_mul_left d (show 2*q≤4*q+2 by omega)
    rw [show q*(2*d)=d*(2*q) by ac_rfl];omega
  have locC : c.pc=ps.length:=pcC.trans (by rw [locB,pLen,psLen])
  have restart:=restart_scanned_long_group ps (ret++post) ω c locC (by omega) x arg fits group.seed seedFit both finalRoom first
  change ∃ t,let z:=run (ps++scannedFreshGroupCode ps.length++(ret++post)) ω c t; _ at restart
  rw [qs] at restart
  obtain ⟨t,pcD,park,id,od,cd,mask,high,used⟩:=restart
  let e:=run Q ω c t
  have locD : e.pc=f.length:=pcD.trans (by rw [psLen,fLen])
  let z:=run Q ω e 4
  have s3 (j : ℕ) (hj : j<(returnLongParent save).length) : Q[e.pc+j]?=(returnLongParent save)[j]?.map Assignment.instr:=by
    simpa only [full,locD,ret,List.getElem?_map] using inline_append f ret post j (by simpa only [ret,List.length_map] using hj)
  obtain ⟨pcZ,memZ,iz,oz,cz,wz⟩:=reg_circuit Q ω (returnLongParent save) e s3
  have retZ : z.mem=regEval (returnLongParent save) e.mem:=memZ
  have stable (j : ℕ) (ge : 60≤ j) : z.mem j=e.mem j:=by
    rw [retZ];apply regEval_preserves
    intro present
    simp [returnLongParent,regCells] at present
    rcases present with h|h|h|h <;> omega
  have digit (i : ℕ) (hi : i<48) : e.mem (save+i)=b.mem (save+i):=
    (high _ (by omega) (by omega)).trans (stay _ (.inr (by omega)))
  have ep := (digit 46 (by decide)).trans sh1
  have ea := (digit 47 (by decide)).trans sh2
  have er := (digit 21 (by decide)).trans ((holdB _ (by omega) (by omega)).trans ((shadow 21 (by decide)).trans padding.symm))
  have outputs : z.mem 37=a.mem 37 ∧ z.mem 21=a.mem 21 ∧ z.mem 22=1 ∧ z.mem 44=a.mem 44:=by
    simp only [retZ,returnLongParent,regEval,Assignment.apply,RegOp.eval]
    simp [ep,ea,er,show save+46≠21 by omega,show save+46≠22 by omega,show save+47≠21 by omega,
      show save+47≠22 by omega,show save+47≠37 by omega]
  have heapZ (j : ℕ) : readBit z.mem base j=readBit e.mem base j:=by
    unfold readBit;rw [stable _ (by have:=Nat.le_add_right base (j/w);omega)]
  have frame (j : ℕ) (out : j< childProjectionFrames σ m L.i L.c start ∨ childProjectionEnd σ m L.i L.c start≤ j) :
      readBit z.mem base j=readBit a.mem base j:=(heapZ _).trans ((mask _ out).trans (heapC _))
  let work:=fun l : Fin h=> readBit z.mem base (start+h+l.val)
  let bank:=start+(group.front oldWork).length
  have endBank : childProjectionEnd σ m L.i L.c start≤ bank:=by
    rw [show bank=group.bank start from group.bank_at ..];apply geom.trans;change start+2*h≤ group.bank start;omega
  have atA:=(counter_fields_image a (group.slots 0)).mp (((header_image_append_iff a _ _).mp ((header_image_append_iff a _ _).mp im).2).1)
  have atZ : SlotsAt z.mem base bank (slotBits (kCnt σ m) n) (group.slots 0):=
    slots_same _ atA (fun j hj=> frame j (.inr (endBank.trans hj)))
  have imageZ : HeaderImage z base start (group.image work 0):=
    long_child_record_image a z (counterRecordSeed group.seed) oldWork _ _ group.trigger group.residue group.countdown
      (group.slots 0) (group.slots 0) _ rfl im atZ geom (fun j out _=> frame j out)
  have sum : run Q ω a (2+(41+(t+4)))=z:=by rw [run_add,run_add Q ω b,run_add Q ω c]
  have finalBound : z.written⊆a.written∪R:=by
    have lowRegs : Finset.range 60⊆R:=Finset.subset_union_left.trans Finset.subset_union_right
    have init : b.written⊆a.written∪R:=by
      rw [show b.written=a.written∪regCells (stashLongParent save) from wb]
      apply Finset.union_subset_union_right
      intro l hl;apply Finset.mem_union_left;apply Finset.mem_Ico.mpr
      simp [stashLongParent,regCells] at hl
      rcases hl with h|h <;> omega
    have copyBound : c.written⊆a.written∪R:=by
      intro l hl;rcases (wc l).mp hl with prior|copied
      · exact init prior
      · exact Finset.mem_union_right _ (lowRegs (Finset.mem_range.mpr (by omega)))
    have core : e.written⊆a.written∪R:=(used t le_rfl).trans (Finset.union_subset copyBound
      (Finset.subset_union_right.trans Finset.subset_union_right))
    rw [show z.written=e.written∪regCells (returnLongParent save) from wz]
    apply Finset.union_subset core
    exact (show regCells (returnLongParent save)⊆Finset.range 60 from by
      intro l hl;simp [returnLongParent,regCells] at hl;rcases hl with h|h|h|h <;> simp [h]).trans (lowRegs.trans Finset.subset_union_right)
  refine ⟨2+(41+(t+4)),?_,?_⟩
  · rw [sum]
    exact ⟨pcZ.trans (by change e.pc+4=pre.length+261;rw [locD,fLen]),⟨work,imageZ⟩,
      park.during (fun j _ _=> heapZ j),outputs.1,outputs.2.1,outputs.2.2.1,outputs.2.2.2,frame,
      iz.trans (id.trans (ic.trans ib)),oz.trans (od.trans (oc.trans ob)),cz.trans (cd.trans (cc.trans cb)),
      fun l lo hi out=>(stable _ lo).trans ((high _ lo hi).trans ((stay _ (.inr (by omega))).trans (holdB _ (by omega) (by omega))))⟩
  · intro u hu;exact (run_written_mono Q ω a hu).trans (sum.symm ▸ finalBound)

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
attribute [local irreducible] DynBrooks.run

theorem long_group_return {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    LongReturnSpec P T seed j pre post ω base start save := by
  unfold LongReturnSpec
  intro L D g labelWidth width Q endPC S A parents side Z idx p emitted valid group parent ix x div full kids vals seedAt fit mode geom widths gFits cap room a pc ready label
  let absorb:=longGroupAbsorb save pre.length
  let close:=longCloseCode save (pre.length+966)
  let rearm:=longRearmCode save (pre.length+2059)
  let ps:=pre++absorb
  let pf:=ps++close
  have psLen : ps.length=pre.length+966:=by simp only [ps,absorb,List.length_append,long_group_absorb_length]
  have closeLen : close.length=1093:=by
    have l : (longDigestCall save (pre.length+966)).length=896:=by
      simp only [longDigestCall,List.length_append,long_hash_finish_length,List.length_map,copyBank_length,childBankCopy]
    simp only [close,longCloseCode,List.length_append,List.length_singleton,l,show (longPublishCode (pre.length+966+896) save).length=196 from rfl]
  have pfLen : pf.length=pre.length+2059:=by simp only [pf,List.length_append,psLen,closeLen]
  have first : pre++longGroupAbsorb save pre.length++(close++(rearm++post))=Q:=by simp only [Q,longGroupReturn,close,rearm,List.append_assoc]
  have second : ps++longCloseCode save ps.length++(rearm++post)=Q:=by rw [psLen];simp only [Q,longGroupReturn,ps,absorb,rearm,List.append_assoc]
  have last : pf++longRearmCode save pf.length++post=Q:=by rw [pfLen];simp only [Q,longGroupReturn,pf,ps,absorb,close,List.append_assoc]
  have src:=side.imp (fun s=> And.intro s.1 s.2.1) (fun s=> And.intro s.1 s.2.1)
  have firstRun:=long_group_absorb P T seed hm hmn short hn alphabet word j live pre (close++(rearm++post)) ω low safe
    S A src idx p valid group div kids vals fit geom cap room a pc ready label
  change group.finishes (pre++longGroupAbsorb save pre.length++(close++(rearm++post))) _ _ _ _ _ _ _ at firstRun
  rw [first] at firstRun
  obtain ⟨t,⟨locB,readyB,alphaB,maskB,ib,ob,cb,highB,lowB⟩,usedB⟩:=firstRun
  let b:=run Q ω a t
  have locB' : b.pc=ps.length:=locB.trans psLen.symm
  change group.Ready base start (ix+1) b at readyB
  change b.mem 44=MachineProof.bitWord w (counterAlphaFlags (group.pred (ix+1)) group.done group.spare 2) at alphaB
  rw [full] at readyB alphaB
  have labelB : b.mem 37=packedLabelWord w σ P.length L.i x:=(lowB _ (by decide)).trans label
  have middle:=long_group_close P T seed hm hmn short hn alphabet word j live ps (rearm++post) ω low safe S A parents side idx emitted group
    kids vals seedAt fit mode geom widths gFits cap room b x locB' readyB labelB alphaB
  change group.closes (ps++longCloseCode save ps.length++(rearm++post)) _ _ _ _ _ _ _ at middle
  rw [second] at middle
  obtain ⟨s,⟨locC,parentC,padC,carryC,alphaC,imageC,maskC,ic,oc,cc,highC,shadow⟩,usedC⟩:=middle
  let c:=run Q ω b s
  have locC' : c.pc=pf.length:=locC.trans (by rw [psLen,pfLen])
  have finalRun:=rearm_closed_long_group group pf post ω low safe c b locC' x (readyB.args group x labelB) shadow padC imageC fit geom room
  change ∃ u,group.rearmed base start save (pf.length+261) c (run (pf++longRearmCode save pf.length++post) ω c u) ∧ _ at finalRun
  rw [last] at finalRun
  obtain ⟨r,⟨locZ,imageZ,park,parentZ,padZ,carryZ,alphaZ,maskZ,iz,oz,cz,highZ⟩,usedZ⟩:=finalRun
  let z:=run Q ω c r
  have sum : run Q ω a (t+(s+r))=z:=by rw [run_add,run_add Q ω b]
  have endFoot : childProjectionEnd σ P.length L.i L.c start≤ group.foot start:=by
    apply geom.trans
    apply Nat.le_trans _ (Nat.le_add_right (group.bank start) _)
    unfold LongGroupTrace.bank LongGroupTrace.front;rw [counter_record_prefix_length];omega
  refine ⟨t+(s+r),?_,?_⟩
  · rw [sum]
    refine ⟨locZ.trans (by rw [pfLen]),parentZ.trans parentC,padZ.trans (padC.trans (lowB 21 (by decide))),
      carryZ,alphaZ.trans alphaC,imageZ,park,?_,iz.trans (ic.trans ib),oz.trans (oc.trans ob),cz.trans (cc.trans cb),
      fun l lo hi out=>(highZ l lo hi out).trans ((highC l lo hi out).trans (highB l lo hi out))⟩
    intro l out
    have below : start≤ childProjectionFrames σ P.length L.i L.c start:=Nat.le_add_right ..
    exact (maskZ l (by omega)).trans ((maskC l (by omega)).trans (maskB l out))
  · intro u hu;apply (run_written_mono Q ω a hu).trans;rw [sum]
    have wb : b.written⊆a.written∪group.returnCells base start save:=(usedB t le_rfl).trans
      (Finset.union_subset_union_right Finset.subset_union_left)
    have wc : c.written⊆a.written∪group.returnCells base start save:=(usedC s le_rfl).trans
      (Finset.union_subset wb (Finset.subset_union_right.trans Finset.subset_union_right))
    exact (usedZ r le_rfl).trans (Finset.union_subset wc
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupMarkers -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

theorem sweep_long_marker_prefix {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length) (hn : 3≤ T.length)
    (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (tape : ℕ→BitVec w)
    (base start : ℕ) (safe : 456≤ base) (L : Level) (atLevel : L=lvl (seededBuild P T seed) j)
    (S : List ParseTree) (A : List Bool) (side : (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT))
    (idx raw begin last : ℕ) (actual : raw< S.length) (distinct : L.u≠L.v)
    (group : LongGroupTrace w σ P.length T.length L)
    (children : group.children=counterChildLabels L S A idx) (values : group.values=payloadCounterInputs σ P.length L S A idx)
    (projection : ChildProjectionFits w σ P.length L.i L.c base start)
    (geometry : childProjectionEnd σ P.length L.i L.c start≤ start+2*countHashBits σ P.length L.i L.c)
    (cursor : group.foot start<2^w) (cap : base+group.foot start/w+1<2^w)
    (within : idx*(L.c+2)≤ begin) (finalSlot : last+1=(idx+1)*(L.c+2))
    (afterReal : padRho (labels S) A L.u L.c L.v raw< begin)
    (beforeNext : last< padRho (labels S) A L.u L.c L.v (raw+1)) (order : begin≤ last)
    (a : Config w) (pc : a.pc=pre.length) (ready : group.Ready base start (begin%(L.c+2)) a)
    (number : (a.mem 150).toNat=last-begin+1) (small : 2*(last-begin+1)<2^w) :
    let absorb:=longGroupAbsorb 408 (pre.length+14)
    let Q:=pre++sweepMarkerPrefix pre.length absorb++post
    ∃ d,Reach Q tape a d ∧ d.pc=pre.length+981 ∧ group.Ready base start (L.c+1) d ∧
      d.mem 37=packedLabelWord w σ P.length L.i (.marker L.i) ∧ (d.mem 150).toNat=0 ∧
      MarkerEffect base start (group.foot start+5) (longMarkerArena group base start) a d := by
  intro absorb Q
  let ar:=L.c+2
  let ρ:=padRho (labels S) A L.u L.c L.v
  let Z:=payload S A L.i L.w L.u L.c L.v
  let G:=longMarkerMemory group base start
  let area:=longMarkerArena group base start
  have gp : 0< ar:=by dsimp [ar];omega
  have interval (p : ℕ) (lo : begin≤ p) (hi : p≤ last) : p/ar=idx:=by
    apply Nat.le_antisymm
    · have v : p/ar < idx+1:=(Nat.div_lt_iff_lt_mul gp).mpr (by change p<(idx+1)*(L.c+2);omega)
      omega
    · apply (Nat.le_div_iff_mul_le gp).mpr
      exact within.trans lo
  have modAt (p : ℕ) (lo : begin≤ p) (hi : p≤ last) : p%ar=p-idx*ar:=by
    rw [Nat.mod_eq_sub_div_mul,interval p lo hi]
  have source (p : ℕ) (lo : begin≤ p) (hi : p≤ last) :
      ∃ v : p< Z.length,streamChildLabel Z p v=.marker L.i := by
    let offset:=p-ρ raw
    have off : ρ raw+offset=p:=by dsimp only [offset];change ρ raw< begin at afterReal;omega
    have offPos : offset≠0:=by dsimp only [offset];change ρ raw< begin at afterReal;omega
    have inside : offset< ρ (raw+1)-ρ raw:=by dsimp only [offset];change last< ρ (raw+1) at beforeNext;omega
    obtain ⟨v,e⟩:=expanded_arrival_child S A L.i L.w L.u L.c L.v distinct raw actual offset inside
    change ρ raw+offset< Z.length at v
    have atP : p< Z.length:=off ▸ v
    refine ⟨atP,?_⟩
    change (Z[ρ raw+offset]'v).2=if offset=0 then S[raw] else .padding L.i L.w at e
    rw [if_neg offPos] at e
    have r:=congrArg ParseTree.label e
    simpa only [streamChildLabel,off,ParseTree.label] using r
  have heapFrame {u v : ℕ→BitVec w} (away : ∀ z,z∉sweepMarkerCells → v z=u z) :
      ∀ l,readBit v base l=readBit u base l:=by
    intro l;unfold readBit;rw [away _ (by have:=Nat.le_add_right base (l/w);simp only [sweepMarkerCells,Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
  have relocate (r : ℕ) (u v : ℕ→BitVec w) (mem : G r u) (away : ∀ j,j∉sweepMarkerCells → v j=u j) : G r v:=by
    apply LongGroupTrace.Ready.during group mem (heapFrame away)
    intro j hj
    apply away
    exact Finset.disjoint_left.mp (by decide : Disjoint LongGroupTrace.rowRegs sweepMarkerCells) hj
  let mark:=sweepMarkerOps.map Assignment.instr
  let test:Program:=[.bltz 151 (pre.length+15+absorb.length)]
  let ps:=pre++mark++test
  let after:Program:=(.jmp pre.length)::post
  have psLen : ps.length=pre.length+14:=by simp only [ps,mark,test,List.length_append,List.length_map,show sweepMarkerOps.length=13 from rfl];rfl
  have align : Q=ps++longGroupAbsorb 408 ps.length++after:=by rw [psLen];simp only [Q,ps,mark,test,absorb,sweepMarkerPrefix,after,List.singleton_append,List.append_assoc]
  have staticFits : levelBits σ P.length L.i≤ w:=by
    rw [atLevel];exact (emitted_child_word_bounds P T seed hm hmn short hn alphabet word j live).1
  have runIt:=sweep_marker_run (base:=base) (first:=start) (stop:=group.foot start+5) (begin:=begin) (last:=last) pre absorb post tape area G (by omega) Finset.subset_union_left staticFits
    relocate (fun r mem ready=>⟨ready.level,ready.alphabet,ready.bits⟩)
  have push (p : ℕ) (ge : begin≤ p) (hi : p< last) (conf : Config w) (cp : conf.pc=pre.length+14)
      (gate : G p conf.mem) (marker : conf.mem 37=packedLabelWord w σ P.length L.i (.marker L.i)) :
      ∃ b,Reach Q tape conf b ∧ b.pc=(pre.length+14)+absorb.length ∧ G (p+1) b.mem ∧ b.mem 150=conf.mem 150 ∧
        MarkerEffect base start (group.foot start+5) area conf b:=by
    obtain ⟨inside,markerVal⟩:=source p ge hi.le
    have proper : group.Ready base start (p%ar) conf:=LongGroupTrace.Ready.during group gate (by intros;rfl) (by intros;rfl)
    subst L
    let L:=lvl (seededBuild P T seed) j
    have result:=long_group_absorb P T seed hm hmn short hn alphabet word j live ps after tape (by decide : 60≤408) safe
      S A side idx p inside group (interval p ge hi.le) children values projection geometry cursor cap conf (cp.trans psLen.symm) proper
      (marker.trans (congrArg (packedLabelWord w σ P.length L.i) markerVal.symm))
    change LongGroupTrace.finishes group (ps++longGroupAbsorb 408 ps.length++after) _ _ _ _ _ _ _ at result
    rw [←align] at result
    obtain ⟨s,⟨loc,im,_,frame,ib,ob,cb,reg,_⟩,used⟩:=result
    let b:=run Q tape conf s
    have pos : (p+1)%ar=p%ar+1:=by
      rw [modAt p ge hi.le,modAt (p+1) (by omega) hi]
      change idx*ar≤ begin at within;omega
    have new : group.Ready base start ((p+1)%ar) b:=pos.symm ▸ im
    have bound := (used s le_rfl).trans (Finset.union_subset_union_right (Finset.subset_union_right (s₁:=sweepMarkerCells)))
    exact ⟨b,⟨s,rfl⟩,loc.trans (by rw [psLen];rw [show absorb.length=966 from long_group_absorb_length ..]),LongGroupTrace.Ready.during group new (by intros;rfl) (by intros;rfl),reg 150 (by decide) (by omega) (.inl (by decide)),
      ⟨frame,fun j lo high _ _ hs=> reg j lo high hs,ib,ob,cb,bound⟩⟩
  obtain ⟨d,reach,loc,im,digit,zero,eff⟩:=runIt push (last-begin) begin le_rfl (by omega) a pc (LongGroupTrace.Ready.during group ready (by intros;rfl) (by intros;rfl)) number small
  have lastIx : last%ar=L.c+1:=by
    rw [modAt last order le_rfl]
    change last+1=(idx+1)*ar at finalSlot
    rw [Nat.succ_mul] at finalSlot
    dsimp only [ar] at finalSlot ⊢;omega
  have copy : group.Ready base start (last%ar) d:=LongGroupTrace.Ready.during group im (by intros;rfl) (by intros;rfl)
  exact ⟨d,reach,loc.trans (by rw [show absorb.length=966 from long_group_absorb_length ..]),lastIx ▸ copy,digit,zero,eff⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

set_option maxRecDepth 20000
theorem long_group_return_length (save entry : ℕ) : (longGroupReturn save entry).length=2320:=by
  have d : (HashProof.longDigestCall save (entry+966)).length=896:=by
    simp only [HashProof.longDigestCall,List.length_append,HashProof.long_hash_finish_length,List.length_map,copyBank_length,HashProof.childBankCopy]
  simp only [longGroupReturn,longCloseCode,longRearmCode,List.length_append,long_group_absorb_length,
    d,show (longPublishCode (entry+966+896) save).length=196 from rfl,List.length_singleton,
    show ((stashLongParent save).map Assignment.instr).length=2 from rfl,List.length_map,copyBank_length,
    show (HashProof.scannedFreshGroupCode (entry+2059+43)).length=214 from rfl,show (returnLongParent save).length=4 from rfl]

theorem sweep_long_evaluator_length (entry ret : ℕ) : (sweepLongEvaluator entry ret).length=5578:=by
  simp only [sweepLongEvaluator,List.length_append,long_group_absorb_length,long_group_return_length,
    show (sweepDispatchCode (entry+340) (entry+3256) (entry+1309)).length=340 from rfl,
    show (sweepShortPartialReturn ret).length=3 from rfl,show (sweepShortParentReturn ret).length=2 from rfl,
    sweepMarkerPrefix,List.length_map,show sweepMarkerOps.length=13 from rfl,List.length_singleton]
end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupSpan -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TextPassGroupSpan_append_slice_group {α : Type} (g : ℕ) (hg : 0< g) (seen add tail : List α)
    (fits : seen.length%g+add.length≤ g) :
    let q:=seen.length/g
    let G:=slice (seen++add++tail) (q*g) ((q+1)*g)
    G.take (seen.length%g+add.length)=G.take (seen.length%g)++add := by
  intro q G
  let partialGroup:=seen.drop (q*g)
  have size : partialGroup.length=seen.length%g:=by
    rw [Nat.mod_eq_sub_div_mul]
    exact List.length_drop
  have ge : q*g≤ seen.length:=Nat.div_mul_le_self _ _
  have eqG : G=(partialGroup++add++tail).take g:=by
    dsimp only [G,slice,partialGroup]
    rw [Nat.succ_mul,Nat.add_sub_cancel_left,List.drop_append_of_le_length
      (show q*g≤(seen++add).length by simp;omega),List.drop_append_of_le_length ge]
  rw [eqG,List.take_take,List.take_take,Nat.min_eq_left fits,Nat.min_eq_left (Nat.mod_lt _ hg).le,←size]
  rw [←List.length_append,List.take_left,List.append_assoc,List.take_left]

theorem canonical_child_span (L : Level) (S : List ParseTree) (A : List Bool) (ne : L.u≠L.v)
    (fresh : Label.marker L.i∉labels S)
    (follows : ∀ j,1≤ j → j≤(labels S).length → A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (k : ℕ) (hk : k< S.length) :
    let U:=labels S
    let α:=U[k]'(by simpa [U,labels] using hk)
    let g:=L.c+2
    let ρ:=padRho U A L.u L.c L.v
    let q:=(U.take k).foldl (padNext L.u L.v L.c) (triggerStart L.c (A.getD 0 false),padResidue L.c (-1))
    let hit:=triggerHit L.u L.v L.c q.1 α
    let r:=ρ k%g
    let count:=if hit then q.2.val else 0
    let packet:=α::List.replicate count (.marker L.i)
    let G:=counterChildLabels L S A (ρ k/g)
    let Z:=payload S A L.i L.w L.u L.c L.v
    ρ (k+1)=ρ k+packet.length ∧ r+packet.length≤ g ∧
    ((hit || decide (q.2.val=0))=true ↔ r+packet.length=g) ∧
    G.take (r+packet.length)=G.take r++packet ∧
    (∀ d, (hd : d< packet.length) → ∃ valid:ρ k+d< Z.length,streamChildLabel Z (ρ k+d) valid=packet[d]) := by
  intro U α g ρ q hit r count pack G Z
  let init:=triggerStart L.c (A.getD 0 false)
  let rem:=padResidue L.c (-1)
  let marker:=Label.marker L.i
  let seen:=(readPadded L.u L.v marker L.c init rem (U.take k)).1
  have hi : k< U.length := by simpa [U,labels] using hk
  have len : seen.length=ρ k := reader_arrival_position U A L.u L.v marker L.c ne fresh follows k hi.le
  have cursor := (reader_canonical_group_cursor U A L.u L.v marker L.c ne fresh follows k hi.le).1
  change r+q.2.val=L.c+1 at cursor
  have span := reader_arrival_span U A L.u L.v marker L.c ne fresh follows k hi
  change ρ (k+1)=ρ k+1+count at span
  have size : pack.length=count+1 := by simp [pack]
  have cap : r+pack.length≤ g := by dsimp only [g];rw [size];dsimp only [count];split <;> omega
  have closed : (hit || decide (q.2.val=0))=true ↔ r+pack.length=g := by
    dsimp only [g]
    rw [size]
    cases h:hit <;> simp only [h,count,Bool.false_eq_true,if_false,Bool.false_or,decide_eq_true_eq,Bool.true_or,if_true,true_iff] <;> omega
  let whole:=Z.map (fun a=> a.2.label)
  have complete : (readPadded L.u L.v marker L.c init rem U).1=whole :=
    (congrArg Prod.fst (readPadded_of_following U A L.u L.v marker L.c ne follows)).trans
      (payload_label_list L S A ne fresh).symm
  have split := congrArg Prod.fst (readPadded_append L.u L.v marker L.c (U.take k) (U.drop k) init rem)
  rw [List.take_append_drop,complete,List.drop_eq_getElem_cons hi] at split
  have cover : ∃ tail,whole=seen++pack++tail := by
    change whole=seen++(readPadded L.u L.v marker L.c q.1 q.2 (α::U.drop (k+1))).1 at split
    refine ⟨(readPadded L.u L.v marker L.c (triggerRead L.u L.c q.1 α)
      (padEmit L.c marker α hit q.2).2 (U.drop (k+1))).1,?_⟩
    cases hh:hit <;> simp only [readPadded,show triggerHit L.u L.v L.c q.1 α=hit from rfl,hh,padEmit,if_true,
      Bool.false_eq_true,if_false] at split <;>
      simpa only [pack,count,hh,padEmit,if_true,Bool.false_eq_true,if_false,List.replicate_zero,List.append_assoc] using split
  obtain ⟨tail,decomp⟩:=cover
  have idx : slice whole (ρ k/g*g) ((ρ k/g+1)*g)=G:=by simp [G,whole,Z,g,slice,counterChildLabels]
  have oldR : seen.length%g=r:=congrArg (·%g) len
  have localCut:=lemma92TextPassGroupSpan_append_slice_group g (by dsimp [g];omega) seen pack tail (oldR ▸ cap)
  dsimp only at localCut
  rw [←decomp,len,idx] at localCut
  refine ⟨by omega,cap,closed,localCut,?_⟩
  intro d hd
  have inZ : ρ k+d< Z.length:=by
    have lenZ := congrArg List.length decomp
    simp only [whole,List.length_map,List.length_append,len] at lenZ;omega
  refine ⟨inZ,?_⟩
  have selected:=congrArg (fun zs : List Label=> zs[ρ k+d]?) decomp
  have v : ρ k+d<(seen++pack).length:=by rw [List.length_append,len];omega
  have lo : seen.length≤ ρ k+d:=by omega
  simpa only [streamChildLabel,whole,List.getElem?_map,List.getElem?_eq_getElem inZ,Option.map_some,List.getElem?_append_left v,
    List.getElem?_append_right lo,len,Nat.add_sub_cancel_left,List.getElem?_eq_getElem hd,Option.some.injEq] using selected

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassChildOutcome -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem trained_child_outcome {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (live : i< topIndex (seededBuild P T s)) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let D:=lvl B (i+1)
    let g:=L.c+2
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ k,(hk : k< S.length) →
    let U:=labels S
    let x:=S[k].label
    let pos:=padRho U A L.u L.c L.v k
    let next:=padRho U A L.u L.c L.v (k+1)
    let hist:=U.take k
    let init:=(triggerStart L.c (A.getD 0 false),padResidue L.c (-1))
    let cur:=hist.foldl (padNext L.u L.v L.c) init
    let ready:=(U.take (k+1)).foldl (padNext L.u L.v L.c) init
    let G:=counterChildLabels L S A (pos/g)
    let seen:=G.take (pos%g)
    let nextSeen:=(counterChildLabels L S A (next/g)).take (next%g)
    let f:=unfinishedLane s T.length L cur.1 cur.2 seen
    let out:=f.update f.state x
    let padding:=if triggerHit L.u L.v L.c cur.1 x then cur.2.val else 0
    let groupEnds:=(pos%g+1+padding=g)
    let Z:=payload S A L.i L.w L.u L.c L.v
    out.2.1=padding ∧ out.2.2=(if groupEnds then parents[pos/g]?.map ParseTree.label else none) ∧
      (groupEnds → pos/g< parents.length) ∧
      {f with state:=out.1}=unfinishedLane s T.length L ready.1 ready.2 nextSeen ∧
      next=pos+1+padding ∧ pos%g+1+padding≤ g ∧
      (∀ d, d≤ padding → ∃ good:pos+d< Z.length, streamChildLabel Z (pos+d) good=if d=0 then x else .marker L.i) := by
  intro B L D g S A parents side k hk U x pos nt hist init cur ready G seen nextSeen f out padding endGroup Z
  have adj : Adjacent (seededF s) L D:=adjacent (seededF s) (rawStr P) (rawStr T) i live
  have fresh : Label.marker L.i∉labels S := by
    have both:=reachable_shape (seededF s) (rawStr P) (rawStr T) i live.le
    rcases side with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact both.1.noMarkers _
    · exact both.2.noMarkers _
  have follows : ∀ j,1≤ j → j≤ U.length → A.getD j false=alphaOf (U.getD (j-1) default) := by
    obtain ⟨pat,txt⟩:=AnnotationProof.level_follows P T s i live.le
    rcases side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact pat
    · exact txt
  have ui : k< U.length:=by simpa [U,labels] using hk
  have ux : U[k]=x:=by simp only [U,labels,List.getElem_map,x]
  let trig:=triggerHit L.u L.v L.c cur.1 x
  let finished:=trig || decide (cur.2.val=0)
  let pack:=x::List.replicate padding (.marker L.i)
  have result:=canonical_child_span L S A adj.distinct fresh follows k hk
  dsimp only at result
  change _root_.Eq _ _ ∧ _ at result
  rw [show (labels S)[k]'(by simpa [labels] using hk)=x from ux] at result
  change nt=pos+pack.length ∧ pos%g+pack.length≤ g ∧ (finished=true ↔ pos%g+pack.length=g) ∧
    G.take (pos%g+pack.length)=seen++pack ∧ ∀ d,(hd:d< pack.length) → ∃ good:pos+d< Z.length,streamChildLabel Z (pos+d) good=pack[d] at result
  obtain ⟨span,cap,cl,batch,words⟩:=result
  have number : pack.length=padding+1 := by simp [pack]
  have gp : 0< g:=by dsimp [g];omega
  let ix:=pos%g
  have head : 0< pack.length:=by omega
  obtain ⟨first,_⟩:=words 0 head
  rw [Nat.add_zero] at first
  obtain ⟨present,gl,_,_⟩:=aligned_child_cut (fun z : Bool×ParseTree=> z.2.label) Z g pos gp first
  change ix< G.length at present
  change G.length≤ g at gl
  have cnt:=unfinished_lane_update s T.length L cur.1 cur.2 seen x
  dsimp only at cnt
  let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
  let start:=ev.init (levelSeed s L.i (g*levelBits σ P.length L.i))
  let digest:=ev.out ((seen++pack).foldl ev.step start)
  let label:=Label.node digest.1 digest.2.1 digest.2.2
  have now : ready=padNext L.u L.v L.c cur x:=by
    dsimp only [ready]
    rw [List.take_succ_eq_append_getElem ui,List.foldl_append,ux]
    rfl
  change out.2.1=padding ∧ out.2.2=(if finished then some label else none) ∧
    {f with state:=out.1}=unfinishedLane s T.length L (padNext L.u L.v L.c cur x).1
       (padNext L.u L.v L.c cur x).2 (if finished then [] else seen++[x]) at cnt
  have finishedEq : finished=true ↔ endGroup:=by
    change finished=true ↔ pos%g+1+padding=g
    rw [cl,number]
    omega
  have cut (yes : endGroup) : pos%g+pack.length=g := cl.mp (finishedEq.mpr yes)
  have glen (yes : endGroup) : G.length=g := by
    have b:=congrArg List.length batch
    rw [cut yes] at b
    have seenLen : seen.length=ix := List.length_take_of_le present.le
    simp only [List.length_take,List.length_append,Nat.min_eq_right gl] at b
    rw [seenLen] at b
    exact b.trans (cut yes)
  have emitted (yes : endGroup) : pos/g< parents.length:=by
    apply (emitted_counter_group_length adj σ P.length (pos/g) S A parents side).2.mp
    simpa only [G,counterChildLabels,payloadCounterInputs,List.length_map] using glen yes
  have nextEq : nt=pos+1+padding:=by omega
  have within : pos%g+1+padding≤ g:=by omega
  have orig : g*(pos/g)+ix=pos := Nat.div_add_mod .. 
  have after : nt=g*(pos/g)+(ix+pack.length):=by omega
  refine ⟨cnt.1,?_,emitted,?_,nextEq,within,?_⟩
  · rw [cnt.2.1]
    by_cases yes:endGroup
    · rw [if_pos yes,if_pos (finishedEq.mpr yes),List.getElem?_eq_getElem (emitted yes),Option.map_some]
      have allG : seen++pack=G := by rw [←batch,cut yes,List.take_of_length_le gl]
      dsimp only [label,digest]
      rw [allG]
      exact congrArg some (packet_group_parent P T s hm mn twice i live S A parents side (pos/g) (emitted yes))
    · rw [if_neg yes,if_neg (fun v=> yes (finishedEq.mp v))]
  · rw [cnt.2.2,←now]
    by_cases yes:endGroup
    · have full : ix+pack.length=g:=cut yes
      have modZero : nt%g=0:=by rw [after,full,Nat.mul_add_mod_self_left,Nat.mod_self]
      simp [finishedEq.mpr yes,nextSeen,modZero]
    · have notTrig : trig=false:=by
        cases ht:trig with
        | true => exact False.elim (yes (finishedEq.mp (by simp [finished,ht])))
        | false => rfl
      have noPad : padding=0:=by change (if trig then _ else _)=_;rw [notTrig];rfl
      have short : ix+pack.length< g:=lt_of_le_of_ne cap (fun h=> yes (finishedEq.mp (cl.mpr h)))
      have divSame : nt/g=pos/g:=by rw [after,Nat.mul_add_div gp,Nat.div_eq_of_lt short,Nat.add_zero]
      have modSame : nt%g=ix+pack.length:=by rw [after,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt short]
      have nextList : nextSeen=seen++[x]:=by
        change (counterChildLabels L S A (nt/g)).take (nt%g)=_
        rw [divSame,modSame,batch]
        simp [pack,noPad]
      rw [if_neg (fun v=> yes (finishedEq.mp v)),nextList]
  · intro d hd
    obtain ⟨good,val⟩:=words d (by omega)
    refine ⟨good,val.trans ?_⟩
    cases d with
    | zero => rfl
    | succ l => simp [pack,List.getElem_replicate]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupDispatch -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof SoundProof PackedRAM
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

theorem bank_eq (start : ℕ) : g.bank start=control (σ:=σ) (m:=m) (L:=L) start+(3*Nat.clog 2 (L.c+2)+1):=by
  unfold bank front control;rw [counter_record_prefix_length]
  have db : Nat.clog 2 (2*(L.c+2))=Nat.clog 2 (L.c+2)+1:=by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(L.c+2)),show (2*(L.c+2)+2-1)/2=L.c+2 by omega]
  rw [db];omega

theorem advance_bank (start : ℕ) (x : Label) : (g.advance x).bank start=g.bank start:=by rw [bank_eq,bank_eq]
theorem advance_foot (start : ℕ) (x : Label) : (g.advance x).foot start=g.foot start:=by simp only [foot,g.advance_bank]
end LongGroupTrace

theorem long_group_dispatch {w σ m n base start : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)
    (pre post : Program) (ω : ℕ→BitVec w) (partialPC closePC paddedPC : ℕ) (safe : 456≤ base)
    (x : Label) (ug : Coded σ m L.i L.u) (vg : Coded σ m L.i L.v) (cg : Coded σ m L.i x)
    (fit : ChildProjectionFits w σ m L.i L.c base start)
    (geom : childProjectionEnd σ m L.i L.c start≤ start+2*countHashBits σ m L.i L.c)
    (controlWidth : 3*Nat.clog 2 (L.c+2)+1≤ w) (wide : 2≤ w) (scaleFit : 2*(L.c+2)<2^w)
    (footFit : g.foot start<2^w) (heapFit : base+g.foot start/w+1<2^w)
    (ix : ℕ) (a : Config w) (pc : a.pc=pre.length) (ready : g.Ready base start ix a) (label : a.mem 37=packedLabelWord w σ m L.i x) :
    let Q:=pre++sweepDispatchCode partialPC closePC paddedPC++post
    let pos:=LongGroupTrace.control (σ:=σ) (m:=m) (L:=L) start
    let pkt:=g.packet x
    let area:=Finset.Ico 408 456∪((Finset.range 48∪putFieldCells base pos w)∪{150,152,154,155,156})
    ∃ tm,let z:=run Q ω a tm
      z.pc=sweepRouteTarget partialPC closePC paddedPC pkt.padding pkt.complete.isSome ∧
      (g.advance x).Ready base start ix z ∧ z.mem 37=a.mem 37 ∧
      z.mem 150=BitVec.ofNat w pkt.padding ∧ z.mem 152=BitVec.ofNat w pkt.padding ∧
      (∀ j,j< start ∨ g.foot start+5≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ k,48≤ k → k< base → (k<150 ∨ 156< k) → (k<408 ∨ 456≤ k) → z.mem k=a.mem k) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧ ∀ u≤ tm,(run Q ω a u).written⊆a.written∪area := by
  intro Q pos pkt area
  obtain ⟨work,img⟩:=ready.image
  have bank:=g.bank_eq start
  have under : g.bank start≤ g.foot start:=Nat.le_add_right ..
  have bfit:=under.trans_lt footFit
  have bcap:=(Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) under) base)).trans_lt heapFit
  rw [bank] at bfit bcap
  have call:=sweep_dispatch_child pre post ω a partialPC closePC paddedPC pc L.u L.v x ug vg cg g.trigger g.residue g.countdown
    (counterRecordSeed g.seed) work _ img fit.fit controlWidth wide safe bfit bcap scaleFit ready.ptr ready.stack.ww ready.stack.area
    (ready.stack.start.trans bank) ready.stack.height ready.arity ready.scale ready.root ready.bits label ready.alphabet ready.level
  obtain ⟨t,loc,next,regs,count,orig,frame,high,ii,oo,cc,used⟩:=call
  let z:=run Q ω a t
  have mask (j : ℕ) (out : j< pos ∨ g.bank start≤ j) : readBit z.mem base j=readBit a.mem base j:=by
    apply frame;rw [bank] at out;exact out
  have keep (j : ℕ) (h : j∈LongGroupTrace.rowRegs) : z.mem j=a.mem j:=regs j (Finset.mem_range.mp ((by decide : LongGroupTrace.rowRegs⊆Finset.range 48) h))
  let g':=g.advance x
  have bank' : g'.bank start=g.bank start:=g.advance_bank start x
  have params : PadParameters w (kCnt σ m) base (g'.bank start) (slotBits (kCnt σ m) n) (Nat.clog 2 (L.c+2)) z:=by
    rw [bank'];constructor <;> rw [keep _ (by decide)] <;>
      first | exact ready.stack.start | exact ready.stack.height | exact ready.stack.ww | exact ready.stack.area |
      exact ready.stack.field | exact ready.stack.radix | exact ready.stack.precision
  have keepN (j : ℕ) (h : j∈LongGroupTrace.rowRegs):=congrArg BitVec.toNat (keep j h)
  have park : ParkedChild z σ m L.i L.c base start g'.row (g'.children.take ix):=ready.parked.during (fun j _ hi=>
    mask j (.inl (by change j< childProjectionEnd σ m L.i L.c start at hi;change j< start+2*countHashBits σ m L.i L.c+2*levelBits σ m L.i;omega)))
  have readyZ : g'.Ready base start ix z:=⟨⟨work,next⟩,park,params,(keep 1 (by decide)).trans ready.ptr,
    (keepN 2 (by decide)).trans ready.ww,(keepN 3 (by decide)).trans ready.baseReg,(keep 10 (by decide)).trans ready.depth,
    (keep 12 (by decide)).trans ready.count,(keepN 32 (by decide)).trans ready.prime,(keepN 33 (by decide)).trans ready.arity,
    (keep 34 (by decide)).trans ready.scale,(keep 35 (by decide)).trans ready.root,(keepN 36 (by decide)).trans ready.bits,
    (keepN 38 (by decide)).trans ready.exp,(keepN 39 (by decide)).trans ready.alphabet,(keepN 40 (by decide)).trans ready.level⟩
  refine ⟨t,loc,readyZ,regs _ (by decide),count,orig,?_,high,ii,oo,cc,used⟩
  intro j out;apply mask
  have below : start≤ pos:=by dsimp only [pos,LongGroupTrace.control];omega
  omega
end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassDelivery -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof HashProof PackedRAM

theorem sweep_parent_delivery {w : ℕ} (pre post : Program) (ret : ℕ) (ω : ℕ→BitVec w) (a : Config w)
    (pc : a.pc=pre.length) :
    let Q:=pre++sweepShortParentReturn ret++post
    let d:=run Q ω a 2
    d.pc=ret ∧ d.mem 21=a.mem 152 ∧ (∀ k,k≠21 → d.mem k=a.mem k) ∧
    d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ d.written=insert 21 a.written := by
  intro Q d
  have i0 : Q[a.pc]?=some (.bor 21 152 152):=by rw [pc];exact inline_append pre (sweepShortParentReturn ret) post 0 (by decide : 0<2)
  have i1 : Q[a.pc+1]?=some (.jmp ret):=by rw [pc];exact inline_append pre (sweepShortParentReturn ret) post 1 (by decide : 1<2)
  have first : step Q ω a=a.assign 21 (a.mem 152):=by simp only [step,i0,BitVec.or_self]
  have full : d={a.assign 21 (a.mem 152) with pc:=ret}:=by
    have hit : Q[(a.assign 21 (a.mem 152)).pc]?=some (.jmp ret):=i1
    change step Q ω (step Q ω a)=_;rw [first,step,hit]
  rw [full]
  exact ⟨rfl,by simp [Config.assign],fun k ne=> by simp [Config.assign,ne],rfl,rfl,rfl,rfl⟩

theorem sweep_partial_delivery {w : ℕ} (pre post : Program) (ret : ℕ) (ω : ℕ→BitVec w) (a : Config w)
    (pc : a.pc=pre.length) :
    let Q:=pre++sweepShortPartialReturn ret++post
    let d:=run Q ω a 3
    d.pc=ret ∧ d.mem 21=a.mem 152 ∧ d.mem 22=0 ∧ (∀ k,k≠21 → k≠22 → d.mem k=a.mem k) ∧
    d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ d.written=insert 22 (insert 21 a.written) := by
  intro Q d
  have i0 : Q[a.pc]?=some (.bor 21 152 152):=by rw [pc];exact inline_append pre (sweepShortPartialReturn ret) post 0 (by decide : 0<3)
  have i1 : Q[a.pc+1]?=some (.sub 22 22 22):=by rw [pc];exact inline_append pre (sweepShortPartialReturn ret) post 1 (by decide : 1<3)
  have i2 : Q[a.pc+2]?=some (.jmp ret):=by rw [pc];exact inline_append pre (sweepShortPartialReturn ret) post 2 (by decide : 2<3)
  let b:=a.assign 21 (a.mem 152)
  let e:=b.assign 22 0
  have first : step Q ω a=b:=by simp only [step,i0,BitVec.or_self,b]
  have atB : Q[b.pc]?=some (.sub 22 22 22):=i1
  have second : step Q ω b=e:=by simp [step,atB,e]
  have atE : Q[e.pc]?=some (.jmp ret):=i2
  have full : d={e with pc:=ret}:=by change step Q ω (step Q ω (step Q ω a))=_;rw [first,second,step,atE]
  rw [full]
  refine ⟨rfl,?_,by simp [e,Config.assign],?_,rfl,rfl,rfl,rfl⟩
  · change Function.update b.mem 22 (0:BitVec w) 21=_
    rw [Function.update_of_ne (by decide : (21:ℕ)≠22)];simp [b,Config.assign]
  · intro k h1 h2
    change Function.update b.mem 22 (0:BitVec w) k=_
    rw [Function.update_of_ne h2];simp [b,Config.assign,h1]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof
set_option maxRecDepth 18000

theorem long_evaluator_sites (pre post : Program) (ret : ℕ) :
    LongEvaluatorSites (pre++sweepLongEvaluator pre.length ret++post) pre.length ret:=by
  let e:=pre.length
  let dsp:=sweepDispatchCode (e+340) (e+3256) (e+1309)
  let abs1:=longGroupAbsorb 408 (e+340)
  let del1:=sweepShortPartialReturn ret
  let abs2:=longGroupAbsorb 408 (e+1309)
  let marker:=sweepMarkerPrefix (e+2275) (longGroupAbsorb 408 (e+2289))
  let last:=longGroupReturn 408 (e+3256)
  let del2:=sweepShortParentReturn ret
  let p:=pre++dsp
  let q:=p++abs1
  let r:=q++del1
  let s:=r++abs2
  let t:=s++marker
  let f:=t++last
  have pe : p.length=e+340:=by rw [show p.length=e+dsp.length from List.length_append,show dsp.length=340 from rfl]
  have qe : q.length=e+1306:=by simp only [q,abs1,List.length_append,pe,long_group_absorb_length]
  have re : r.length=e+1309:=by simp only [r,List.length_append,qe,show del1.length=3 from rfl]
  have se : s.length=e+2275:=by simp only [s,abs2,List.length_append,re,long_group_absorb_length]
  have te : t.length=e+3256:=by
    simp only [t,marker,sweepMarkerPrefix,List.length_append,se,List.length_map,show sweepMarkerOps.length=13 from rfl,
      List.length_singleton,long_group_absorb_length]
  have fe : f.length=e+5576:=by simp only [f,last,List.length_append,te,long_group_return_length]
  have flatten : pre++sweepLongEvaluator pre.length ret++post=f++del2++post:=by
    simp only [f,t,s,r,q,p,dsp,abs1,del1,abs2,marker,last,del2,e,sweepLongEvaluator,List.append_assoc]
  rw [flatten]
  refine ⟨⟨pre,abs1++del1++abs2++marker++last++del2++post,rfl,?_⟩,
    ⟨p,del1++abs2++marker++last++del2++post,pe,?_⟩,⟨q,abs2++marker++last++del2++post,qe,?_⟩,
    ⟨r,marker++last++del2++post,re,?_⟩,⟨s,last++del2++post,se,?_⟩,⟨t,del2++post,te,?_⟩,⟨f,post,fe,rfl⟩⟩
  · simp only [f,t,s,r,q,p,dsp,e,List.append_assoc]
  · rw [pe];simp only [f,t,s,r,q,abs1,List.append_assoc]
  · simp only [f,t,s,r,del1,List.append_assoc]
  · rw [re];simp only [f,t,s,abs2,List.append_assoc]
  · rw [se];simp only [f,t,marker,List.append_assoc]
  · rw [te];simp only [f,last,List.append_assoc]
end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

theorem Frame.trans {base start : ℕ} {a b c : Config w} (h : g.Frame base start a b) (j : g.Frame base start b c) :
    g.Frame base start a c:=
  ⟨fun z o=>(j.bits z o).trans (h.bits z o),fun z l u o=>(j.high z l u o).trans (h.high z l u o),
   j.input.trans h.input,j.output.trans h.output,j.coins.trans h.coins,
   j.writes.trans (Finset.union_subset h.writes Finset.subset_union_right)⟩

theorem Frame.absorb {base start ix pc : ℕ} {a b : Config w} (x : g.exit base start 408 ix pc a b)
    (bound : b.written⊆a.written∪g.cells base start 408) : g.Frame base start a b:=
  ⟨x.2.2.2.1,fun z l u o=> x.2.2.2.2.2.2.2.1 z (by omega) u o,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,
   bound.trans (Finset.union_subset_union_right (Finset.subset_union_left.trans Finset.subset_union_left))⟩

theorem Frame.markers {base start : ℕ} {a b : Config w} (x : MarkerEffect base start (g.foot start+5) (longMarkerArena g base start) a b) :
    g.Frame base start a b:=
  ⟨x.bits,fun z l u o=> x.registers z (by omega) u (by omega) (by omega) o,x.input,x.output,x.coins,
   x.writes.trans (Finset.union_subset_union_right (Finset.union_subset
     (Finset.subset_union_left.trans Finset.subset_union_right) (Finset.subset_union_left.trans Finset.subset_union_left)))⟩

theorem Frame.terminal {base start pc : ℕ} {parent : Label} {a b : Config w} (x : g.returned base start 408 pc parent a b)
    (bound : b.written⊆a.written∪g.returnCells base start 408) : g.Frame base start a b:=by
  obtain ⟨_,_,_,_,_,_,_,frame,ii,oo,cc,regs⟩:=x
  exact ⟨frame,fun z l u o=> regs z (by omega) u o,ii,oo,cc,bound.trans (Finset.union_subset_union_right Finset.subset_union_left)⟩

theorem Frame.delivery {base start : ℕ} (safe : 456≤ base) {a b : Config w}
    (regs : ∀ z,z≠21 → z≠22 → b.mem z=a.mem z) (ii : b.input=a.input) (oo : b.output=a.output) (cc : b.coinPos=a.coinPos)
    (foot : b.written⊆a.written∪Finset.range 48) : g.Frame base start a b:=by
  refine ⟨?_,fun j lo _ _=> regs j (by omega) (by omega),ii,oo,cc,?_⟩
  · intro j _;unfold readBit;rw [regs _ (by have:=Nat.le_add_right base (j/w);omega) (by have:=Nat.le_add_right base (j/w);omega)]
  · apply foot.trans;apply Finset.union_subset_union_right
    exact Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right)))

end LongGroupTrace
end ExactPatternStream.ImplementationProof
end

/- Stage.CountedChildArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem trained_payload_end (σ m n : ℕ) (B : List Level) (i h : ℕ) (inside : i< h) :
    trainedPayloadStart σ m n B i+countPayloadBits σ m n i (lvl B i).c≤ trainedHeapBits σ m n B h := by
  change _≤ startBit _ h
  apply le_trans _ (startBit_mono (countRecordBits σ m n (trainedCounts B)) inside)
  simp only [trainedPayloadStart,startBit_succ,countRecordBits,trainedCounts,Nat.add_assoc]
  rfl

theorem trained_row_area (w σ m n : ℕ) (B : List Level) (h : ℕ) (pos : 0< w) :
    TrainedRowArea w (promotionHeapBase w σ m) (trainedHeapBits σ m n B h) (trainedParentArena w σ m n B h) := by
  let base:=promotionHeapBase w σ m
  let used:=trainedHeapBits σ m n B h
  let A:=trainedParentArena w σ m n B h
  have low : Finset.range 512⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have region : guardedRecordArea base used w⊆A:=Finset.subset_union_right
  refine ⟨low,?_,?_,?_⟩
  · intro off inrange
    obtain ⟨a,b⟩:=record_guard_write (base:=base) pos inrange
    apply Finset.union_subset ((Finset.range_mono (by decide)).trans low)
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro (region a) (region b)
  · intro first last fitting
    apply Finset.union_subset ((Finset.range_mono (by decide)).trans low)
    intro addr valid
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp valid
    apply region
    have hi':= (packed_area_interval.mp (record_guard_write (base:=base) pos fitting).2).2
    exact packed_area_interval.mpr ⟨(Nat.le_add_right ..).trans lo,hi.trans_lt hi'⟩
  · intro lo hi upper addr inside
    exact low (Finset.mem_range.mpr ((Finset.mem_Ico.mp inside).2.trans_le upper))

theorem long_footer_size {σ m n w : ℕ} {L : Level} (group : LongGroupTrace w σ m n L) (start : ℕ) :
    group.foot start+5=start+countPayloadBits σ m n L.i L.c := by
  simp only [LongGroupTrace.foot,LongGroupTrace.bank,LongGroupTrace.front,counter_record_prefix_length,countPayloadBits]
  omega

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader

theorem group_record_work_image {w base start h width c : ℕ} {a : Config w}
    {seed work : Fin h→Bool} {u v : Fin width→Bool} {q : TriggerState c}
    {r t : Fin (c+2)} {rest : List Bool}
    (record : HeaderImage a base start (counterRecordPrefix h width c seed work u v q r t++rest)) :
    HeaderImage a base (start+h) (List.ofFn work) := by
  simp only [counterRecordPrefix,List.append_assoc] at record
  have tail:=(header_image_append_iff _ _ _).mp record |>.2
  simpa only [List.length_ofFn] using (header_image_append_iff _ _ _).mp tail |>.1

theorem packed_long_stored_meaning {σ m w n : ℕ} (seed : Seeds σ m) (base start : ℕ) (L : Level)
    (xs : List Label) (q : TriggerState L.c) (r : Fin (L.c+2)) (done spare : Bool) (pos : ℕ)
    (long : hashB σ m<(L.c+2)*levelBits σ m L.i) :
    let g : LongGroupTrace w σ m n L:=packedLongTrace seed L xs q r done spare
    ∀ (a : Config w),(∃ work,HeaderImage a base start (g.image work pos)) →
    ParkedChild a σ m L.i L.c base start g.row (g.children.take pos) →
    ∃ bits, GroupPayloadMeaning seed w n base start L q r (xs.take pos) bits ∧ HeaderImage a base start bits := by
  intro g a image parked
  obtain ⟨work,stored⟩:=image
  have workImage:=group_record_work_image (show HeaderImage a base start
      (g.front work++(counterFields (slotBits (kCnt σ m) n) (g.slots pos)++
        List.ofFn (counterAlphaFlags (g.pred pos) g.done g.spare))) from stored)
  refine ⟨g.image work pos,?_,stored⟩
  refine ⟨work,(groupCounterState σ m n L.c (xs.take pos)).2,done,spare,
    fun z=> False.elim (Nat.not_le_of_gt long z),fun _ _=>⟨a,parked,workImage⟩,Or.inl rfl,?_⟩
  simp only [g,packedLongTrace,LongGroupTrace.image,LongGroupTrace.front,LongGroupTrace.slots,
    LongGroupTrace.pred,groupCounterState,List.map_take]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupDecode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

theorem group_counter_layout (σ m n c : ℕ) (xs : List Label) :
    let state:=groupCounterState σ m n c xs
    state.1.length=Nat.clog 2 (c+2) ∧ state.2<2^slotBits (kCnt σ m) n := by
  simp only [groupCounterState,emptySlotStack]
  rw [←slots_init,slots_fold]
  exact ⟨(slots_layout _ _).1,(slots_layout _ _).2.2⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorBlocks -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
attribute [local irreducible] DynBrooks.run

namespace LongExecution
variable {σ w level base start idx : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {L : Level}
  {S : List ParseTree} {A : List Bool} {parents : List ParseTree} {g : LongGroupTrace w σ P.length T.length L}
  (env : LongExecution P T seed level base start L S A parents idx g)
include env

theorem advance (x : Label) : LongExecution P T seed level base start L S A parents idx (g.advance x):=by
  refine ⟨env.lengths,env.word,env.live,env.levelAt,env.side,env.children,env.values,env.seedAt,env.safe,env.fit,env.mode,
    env.geometry,env.width,env.arity,?_,?_⟩ <;> rw [g.advance_foot] <;> first | exact env.cursor | exact env.space

theorem absorb {Q : Program} {pc : ℕ} (site : LongSite Q pc (longGroupAbsorb 408)) (ω : ℕ→BitVec w)
    (p : ℕ) (valid : p<(payload S A L.i L.w L.u L.c L.v).length) (div : p/(L.c+2)=idx)
    (a : Config w) (loc : a.pc=pc) (state : g.Ready base start (p%(L.c+2)) a)
    (label : a.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid)) :
    ∃ b,Reach Q ω a b ∧ b.pc=pc+966 ∧ g.Ready base start (p%(L.c+2)+1) b ∧
      b.mem 150=a.mem 150 ∧ b.mem 152=a.mem 152 ∧ g.Frame base start a b:=by
  obtain ⟨pre,post,atPC,rfl⟩:=site
  obtain ⟨ex,alphabet,word⟩:=env.word
  obtain ⟨hm,hmn,short,hn⟩:=env.lengths
  have h:=env.levelAt;subst L
  have runIt:=long_group_absorb P T seed hm hmn short hn alphabet word level env.live pre post ω (by decide : 60≤408) env.safe
    S A (env.side.imp (fun y=>⟨y.1,y.2.1⟩) (fun y=>⟨y.1,y.2.1⟩)) idx p valid g div env.children env.values
    env.fit env.geometry env.cursor env.space a (loc.trans atPC.symm) state label
  obtain ⟨tm,h,used⟩:=runIt
  have high:=h.2.2.2.2.2.2.2.1
  exact ⟨_,⟨tm,rfl⟩,h.1.trans (by rw [atPC]),h.2.1,high _ (by decide) (by have:=env.safe;omega) (.inl (by decide)),
    high _ (by decide) (by have:=env.safe;omega) (.inl (by decide)),LongGroupTrace.Frame.absorb g h (used tm le_rfl)⟩

theorem lastChild {Q : Program} {pc : ℕ} (site : LongSite Q pc (longGroupReturn 408)) (ω : ℕ→BitVec w)
    (p : ℕ) (emitted : idx< parents.length) (valid : p<(payload S A L.i L.w L.u L.c L.v).length) (div : p/(L.c+2)=idx)
    (full : p%(L.c+2)+1=L.c+2) (a : Config w) (loc : a.pc=pc) (state : g.Ready base start (p%(L.c+2)) a)
    (label : a.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid)) :
    let parent:=(parents[idx]'emitted).label
    ∃ b,Reach Q ω a b ∧ b.pc=pc+2320 ∧ b.mem 37=packedLabelWord w σ P.length (L.i+1) parent ∧
      b.mem 22=1 ∧ b.mem 44=MachineProof.bitWord w (alphaOf parent) ∧
      (∃ work,HeaderImage b base start (g.image work 0)) ∧ ParkedChild b σ P.length L.i L.c base start g.row [] ∧
      b.mem 152=a.mem 152 ∧ g.Frame base start a b:=by
  intro parent
  obtain ⟨pre,post,atPC,rfl⟩:=site
  obtain ⟨ex,alphabet,word⟩:=env.word
  obtain ⟨hm,hmn,short,hn⟩:=env.lengths
  have h:=env.levelAt;subst L
  have runIt:=long_group_return P T seed hm hmn short hn alphabet word level env.live pre post ω (by decide : 60≤408) env.safe
    S A parents env.side idx p emitted valid g div full env.children env.values env.seedAt env.fit env.mode env.geometry
    env.width env.arity env.cursor env.space a (loc.trans atPC.symm) state label
  obtain ⟨tm,h,used⟩:=runIt
  have frame:=LongGroupTrace.Frame.terminal g h (used tm le_rfl)
  obtain ⟨pcB,parentB,_,carry,alpha,img,park,_,_,_,_,high⟩:=h
  exact ⟨_,⟨tm,rfl⟩,pcB.trans (by rw [atPC]),parentB,carry,alpha,img,park,
    high _ (by decide) (by have:=env.safe;omega) (.inl (by decide)),frame⟩

theorem markers {Q : Program} {pc : ℕ} (site : LongSite Q pc (fun e=> sweepMarkerPrefix e (longGroupAbsorb 408 (e+14))))
    (ω : ℕ→BitVec w) (raw begin last : ℕ) (actual : raw< S.length) (distinct : L.u≠L.v)
    (within : idx*(L.c+2)≤ begin) (finalSlot : last+1=(idx+1)*(L.c+2))
    (afterReal : padRho (labels S) A L.u L.c L.v raw< begin)
    (beforeNext : last< padRho (labels S) A L.u L.c L.v (raw+1)) (order : begin≤ last)
    (a : Config w) (loc : a.pc=pc) (state : g.Ready base start (begin%(L.c+2)) a)
    (number : (a.mem 150).toNat=last-begin+1) (small : 2*(last-begin+1)<2^w) :
    ∃ b,Reach Q ω a b ∧ b.pc=pc+981 ∧ g.Ready base start (L.c+1) b ∧
      b.mem 37=packedLabelWord w σ P.length L.i (.marker L.i) ∧ b.mem 152=a.mem 152 ∧ g.Frame base start a b:=by
  obtain ⟨pre,post,atPC,rfl⟩:=site
  obtain ⟨ex,alphabet,word⟩:=env.word
  obtain ⟨hm,hmn,short,hn⟩:=env.lengths
  obtain ⟨b,path,atB,ready,label,_,eff⟩:=sweep_long_marker_prefix P T seed hm hmn short hn alphabet word level env.live
    pre post ω base start env.safe L env.levelAt S A (env.side.imp (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩))
    idx raw begin last actual distinct g env.children env.values env.fit env.geometry env.cursor env.space within finalSlot afterReal beforeNext
    order a (loc.trans atPC.symm) state number small
  exact ⟨b,path,atB.trans (by rw [atPC]),ready,label,eff.registers _ (by decide) (by have:=env.safe;omega)
    (by decide) (by decide) (.inl (by decide)),LongGroupTrace.Frame.markers g eff⟩
end LongExecution
end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorDelivery -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)

theorem deliver_partial {Q : Program} {pc ret base start pos : ℕ} (site : LongSite Q pc (fun _=> sweepShortPartialReturn ret))
    (ω : ℕ→BitVec w) (safe : 456≤ base) (a : Config w) (whereAt : a.pc=pc) (ready : g.Ready base start pos a) :
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ z.mem 21=a.mem 152 ∧ g.posted base start pos none z ∧ g.Frame base start a z:=by
  obtain ⟨pre,post,loc,rfl⟩:=site
  obtain ⟨stop,pad,nocarry,keep,ii,oo,cc,writes⟩:=sweep_partial_delivery pre post ret ω a (whereAt.trans loc.symm)
  let z:=run (pre++sweepShortPartialReturn ret++post) ω a 3
  have frame : g.Frame base start a z:=LongGroupTrace.Frame.delivery g safe keep ii oo cc (by
    rw [writes];intro j hj;simp only [Finset.mem_insert] at hj
    rcases hj with h|h|h
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_left _ h)
  have heap (j : ℕ) : readBit z.mem base j=readBit a.mem base j:=by
    unfold readBit;rw [keep _ (by have:=Nat.le_add_right base (j/w);omega) (by have:=Nat.le_add_right base (j/w);omega)]
  obtain ⟨work,img⟩:=ready.image
  exact ⟨z,⟨3,rfl⟩,stop,pad,⟨⟨work,fun j hj=>(heap _).trans (img _ hj)⟩,ready.parked.during (fun j _ _=> heap j),nocarry,by simp⟩,frame⟩

theorem deliver_parent {Q : Program} {pc ret base start : ℕ} (site : LongSite Q pc (fun _=> sweepShortParentReturn ret))
    (ω : ℕ→BitVec w) (safe : 456≤ base) (a : Config w) (whereAt : a.pc=pc) (parent : Label)
    (img : ∃ work,HeaderImage a base start (g.image work 0)) (park : ParkedChild a σ m L.i L.c base start g.row [])
    (digit : a.mem 37=packedLabelWord w σ m (L.i+1) parent) (one : a.mem 22=1) (alpha : a.mem 44=MachineProof.bitWord w (alphaOf parent)) :
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ z.mem 21=a.mem 152 ∧ g.posted base start 0 (some parent) z ∧ g.Frame base start a z:=by
  obtain ⟨pre,post,loc,rfl⟩:=site
  obtain ⟨stop,pad,keep,ii,oo,cc,writes⟩:=sweep_parent_delivery pre post ret ω a (whereAt.trans loc.symm)
  let z:=run (pre++sweepShortParentReturn ret++post) ω a 2
  have frame : g.Frame base start a z:=LongGroupTrace.Frame.delivery g safe (fun j no _=> keep j no) ii oo cc (by
    rw [writes];intro j hj;rcases Finset.mem_insert.mp hj with h|h
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_left _ h)
  have heap (j : ℕ) : readBit z.mem base j=readBit a.mem base j:=by
    unfold readBit;rw [keep _ (by have:=Nat.le_add_right base (j/w);omega)]
  obtain ⟨work,imgA⟩:=img
  refine ⟨z,⟨2,rfl⟩,stop,pad,⟨⟨work,fun j hj=>(heap _).trans (imgA _ hj)⟩,park.during (fun j _ _=> heap j),
    (keep _ (by decide)).trans one,?_⟩,frame⟩
  intro y hp;cases hp
  exact ⟨(keep _ (by decide)).trans digit,(keep _ (by decide)).trans alpha⟩

end LongGroupTrace
end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorBranches -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

namespace LongExecution
variable {σ w level base start idx : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {L : Level}
  {S : List ParseTree} {A : List Bool} {parents : List ParseTree} {g : LongGroupTrace w σ P.length T.length L}
  (env : LongExecution P T seed level base start L S A parents idx g)
include env

theorem partialBranch {Q : Program} {e ret : ℕ} (sites : LongEvaluatorSites Q e ret) (ω : ℕ→BitVec w)
    (p : ℕ) (valid : p<(payload S A L.i L.w L.u L.c L.v).length) (div : p/(L.c+2)=idx)
    (a : Config w) (atEntry : a.pc=e+340) (state : g.Ready base start (p%(L.c+2)) a)
    (label : a.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid)) :
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ z.mem 21=a.mem 152 ∧ g.posted base start (p%(L.c+2)+1) none z ∧ g.Frame base start a z:=by
  obtain ⟨b,step,loc,ready,_,padding,frame⟩:=env.absorb sites.partialChild ω p valid div a atEntry state label
  obtain ⟨c,done,stop,count,out,final⟩:=g.deliver_partial sites.partialReturn ω env.safe b loc ready
  exact ⟨c,step.trans done,stop,count.trans padding,out,frame.trans g final⟩

theorem lastBranch {Q : Program} {e ret : ℕ} (sites : LongEvaluatorSites Q e ret) (ω : ℕ→BitVec w)
    (p : ℕ) (hit : idx< parents.length) (valid : p<(payload S A L.i L.w L.u L.c L.v).length)
    (div : p/(L.c+2)=idx) (last : p%(L.c+2)+1=L.c+2)
    (a : Config w) (atEntry : a.pc=e+3256) (state : g.Ready base start (p%(L.c+2)) a)
    (label : a.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid)) :
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ z.mem 21=a.mem 152 ∧ g.posted base start 0 (some (parents[idx]'hit).label) z ∧ g.Frame base start a z:=by
  obtain ⟨b,step,loc,digit,one,alpha,img,park,pad,frame⟩:=env.lastChild sites.lastChild ω p hit valid div last a atEntry state label
  obtain ⟨c,done,stop,count,out,final⟩:=g.deliver_parent sites.parentReturn ω env.safe b loc _ img park digit one alpha
  exact ⟨c,step.trans done,stop,count.trans pad,out,frame.trans g final⟩

theorem paddedBranch {Q : Program} {e ret : ℕ} (sites : LongEvaluatorSites Q e ret) (ω : ℕ→BitVec w)
    (raw p pad : ℕ) (actual : raw< S.length) (distinct : L.u≠L.v) (hit : idx< parents.length)
    (real : p=padRho (labels S) A L.u L.c L.v raw) (span : p+1+pad=padRho (labels S) A L.u L.c L.v (raw+1))
    (pos : 0< pad) (full : p%(L.c+2)+1+pad=L.c+2) (small : 2*pad<2^w) (div : p/(L.c+2)=idx)
    (valid : p<(payload S A L.i L.w L.u L.c L.v).length) (a : Config w) (loc : a.pc=e+1309)
    (state : g.Ready base start (p%(L.c+2)) a) (amount : (a.mem 150).toNat=pad)
    (label : a.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid)) :
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ z.mem 21=a.mem 152 ∧ g.posted base start 0 (some (parents[idx]'hit).label) z ∧ g.Frame base start a z:=by
  let ar:=L.c+2
  let last:=p+pad
  have gp : 0< ar:=by dsimp [ar];omega
  change p/ar=idx at div
  change p%ar+1+pad=ar at full
  have hd:=Nat.div_add_mod p ar
  have decomp : idx*ar+p%ar=p:=by rw [Nat.mul_comm,←div];exact hd
  have lastEq : last+1=(idx+1)*ar:=by rw [Nat.succ_mul];dsimp only [last];omega
  have fr (j : ℕ) (lb : p≤ j) (ub : j≤ last) : j/ar=idx:=by
    apply Nat.le_antisymm
    · have upper : j/ar < idx+1:=(Nat.div_lt_iff_lt_mul gp).mpr (by omega);omega
    · apply (Nat.le_div_iff_mul_le gp).mpr;omega
  have md (j : ℕ) (lb : p≤ j) (ub : j≤ last) : j%ar=j-idx*ar:=by rw [Nat.mod_eq_sub_div_mul,fr j lb ub]
  have plus : (p+1)%ar=p%ar+1:=by rw [md (p+1) (by omega) (by dsimp [last];omega),md p le_rfl (by dsimp [last];omega)];omega
  obtain ⟨b,realRun,atB,readyB,numB,origB,frameB⟩:=env.absorb sites.paddedChild ω p valid div a loc state label
  have atNext : p< last:=by dsimp [last];omega
  have countEq : last-(p+1)+1=pad:=by dsimp [last];omega
  obtain ⟨c,markerRun,atC,readyC,tag,origC,frameC⟩:=env.markers sites.markers ω raw (p+1) last actual distinct
    (by change idx*ar≤ p+1;omega) lastEq (by rw [←real];omega) (by change last< _;rw [←span];dsimp only [last];omega)
    atNext b atB (plus.symm ▸ readyB) ((congrArg BitVec.toNat numB).trans (amount.trans countEq.symm)) (countEq.symm ▸ small)
  have atLast : last%ar=L.c+1:=by rw [md last atNext.le le_rfl];change p%(L.c+2)+1+pad=L.c+2 at full;dsimp only [last,ar] at decomp ⊢;omega
  obtain ⟨hv,isMarker⟩:=expanded_arrival_child S A L.i L.w L.u L.c L.v distinct raw actual pad
    (by change pad< padRho (labels S) A L.u L.c L.v (raw+1)-padRho (labels S) A L.u L.c L.v raw;rw [←span,←real];omega)
  rw [if_neg (by omega : pad≠0)] at isMarker
  have validLast : last<(payload S A L.i L.w L.u L.c L.v).length:=by simpa only [last,real] using hv
  have markVal : streamChildLabel (payload S A L.i L.w L.u L.c L.v) last validLast=.marker L.i:=by
    subst p
    exact congrArg ParseTree.label isMarker
  obtain ⟨z,lastRun,stop,out,result,frameZ⟩:=env.lastBranch sites ω last hit validLast (fr last atNext.le le_rfl)
    (by change last%ar+1=L.c+2;rw [atLast]) c atC (atLast.symm ▸ readyC) (tag.trans (congrArg _ markVal.symm))
  exact ⟨z,realRun.trans (markerRun.trans lastRun),stop,out.trans (origC.trans origB),result,frameB.trans g (frameC.trans g frameZ)⟩
end LongExecution
end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorRun -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

namespace LongGroupTrace
variable {w σ m n : ℕ} {L : Level} (g : LongGroupTrace w σ m n L)
theorem packet_position (x : Label) (ix : ℕ) (left : ix+g.countdown.val=L.c+1) :
    let pkt:=g.packet x
    let ar:=L.c+2
    (pkt.complete.isSome=true ↔ ix+1+pkt.padding=ar) ∧
      (pkt.complete.isSome=false → pkt.padding=0) ∧ pkt.padding≤ g.countdown.val ∧ ix+1+pkt.padding≤ ar := by
  intro pkt ar
  cases hit : triggerHit L.u L.v L.c g.trigger x with
  | true => simp [pkt,packet,fusedPacket,hit,ar];omega
  | false =>
    cases ht : g.countdown.val <;> simp [pkt,packet,fusedPacket,hit,ht,ar] <;> omega
end LongGroupTrace

namespace LongExecution
variable {σ w level base start idx : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {L : Level}
  {S : List ParseTree} {A : List Bool} {parents : List ParseTree} {g : LongGroupTrace w σ P.length T.length L}
  (env : LongExecution P T seed level base start L S A parents idx g)
include env

theorem run {Q : Program} {e ret : ℕ} (sites : LongEvaluatorSites Q e ret) (ω : ℕ→BitVec w)
    (raw : ℕ) (actual : raw< S.length) (a : Config w) (loc : a.pc=e) :
    let ρ:=padRho (labels S) A L.u L.c L.v
    let p:=ρ raw
    let ar:=L.c+2
    let x:=S[raw].label
    let pkt:=g.packet x
    let parent:=if pkt.complete.isSome then parents[idx]?.map ParseTree.label else none
    let next:=ρ (raw+1)
    p/ar=idx → p%ar+g.countdown.val=L.c+1 → next=p+1+pkt.padding →
    (p%ar+1+pkt.padding=ar → idx< parents.length) →
    g.Ready base start (p%ar) a → a.mem 37=packedLabelWord w σ P.length L.i x →
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ z.mem 21=BitVec.ofNat w pkt.padding ∧
      (g.advance x).posted base start (next%ar) parent z ∧ (g.advance x).Frame base start a z:=by
  intro ρ p ar x pkt parent next div left span emits ready label
  let g':=g.advance x
  have env':=env.advance x
  have h:=env.levelAt
  have distinct : L.u≠L.v:=by rw [h];exact (adjacent (seededF seed) (rawStr P) (rawStr T) level env.live).distinct
  have gt : 0< ar:=by dsimp [ar];omega
  have result:=g.packet_position x (p%ar) left
  obtain ⟨endEq,empty,padLe,cap⟩:=result
  change pkt.complete.isSome=true ↔ p%ar+1+pkt.padding=ar at endEq
  change pkt.complete.isSome=false → pkt.padding=0 at empty
  change p%ar+1+pkt.padding≤ ar at cap
  change pkt.padding≤ g.countdown.val at padLe
  have small : 2*pkt.padding<2^w:=by have:=env.arity;have:=g.countdown.isLt;omega
  have arityLim : 2*(L.c+2)<2^w:=by have:=env.arity;omega
  have safe:=env.safe
  have word:=env.width
  have wide : 2≤ w:=by omega
  obtain ⟨ex,alphabet,cpu⟩:=env.word
  obtain ⟨hm,mn,twice,hn⟩:=env.lengths
  have depthWidth : 3*Nat.clog 2 (L.c+2)+1≤ w:=by
    have lp : L.P.length≤ P.length+1:=by rw [h];simpa only [seededBuild,rawStr,List.length_map] using
      (dimensions (seededF seed) (rawStr P) (rawStr T) level env.live.le).2.2
    have bound : L.c+2≤ T.length+1:=by
      have hi : L.c+2≤ L.P.length:=by rw [h];exact (adjacent (seededF seed) (rawStr P) (rawStr T) level env.live).span
      exact hi.trans (lp.trans (Nat.succ_le_succ mn))
    have dt:Nat.clog 2 (L.c+2)≤ ell T.length:=(Nat.clog_mono_right 2 bound).trans (le_max_right _ _)
    have lo : 4*ell T.length≤ w:=(Nat.mul_le_mul_right (ell T.length) (by omega : 4≤2*(64*(ex+1)+33))).trans cpu
    have:=MainProof.ell_pos T.length;omega
  have good : Coded σ P.length L.i L.u ∧ Coded σ P.length L.i L.v:=by rw [h];exact trained_labels_coded P T seed hm level env.live
  have inc : 0< ρ (raw+1)-ρ raw:=by change 0< next-p;omega
  obtain ⟨valid,first⟩:=expanded_arrival_child S A L.i L.w L.u L.c L.v distinct raw actual 0 inc
  simp only [Nat.add_zero,if_true] at valid first
  change p<(payload S A L.i L.w L.u L.c L.v).length at valid
  have value : streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid=x:=congrArg ParseTree.label first
  have coded : Coded σ P.length L.i x:=by
    rw [←value]
    subst L
    exact arriving_label_coded P T seed hm level env.live S A (env.side.imp (fun y=>⟨y.1,y.2.1⟩) (fun y=>⟨y.1,y.2.1⟩)) p valid
  obtain ⟨pre,post,atPoint,assembled⟩:=sites.dispatch
  have call:=long_group_dispatch g pre post ω (pre.length+340) (pre.length+3256) (pre.length+1309) safe x good.1 good.2 coded
    env.fit env.geometry depthWidth wide arityLim env.cursor env.space _ a (loc.trans atPoint.symm) ready label
  change ∃ tm,let z:=DynBrooks.run (pre++sweepDispatchCode (pre.length+340) (pre.length+3256) (pre.length+1309)++post) ω a tm; _ at call
  rw [←assembled] at call
  obtain ⟨tm,whereAt,nextState,child,count,initial,ext,keep,ii,oo,cc,charge⟩:=call
  let b:=DynBrooks.run Q ω a tm
  have visit : Reach Q ω a b:=⟨tm,rfl⟩
  change b.pc=sweepRouteTarget (pre.length+340) (pre.length+3256) (pre.length+1309) pkt.padding pkt.complete.isSome at whereAt
  rw [atPoint] at whereAt
  have bLabel : b.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid):=
    child.trans (label.trans (congrArg _ value.symm))
  have frame : g'.Frame base start a b:=by
    refine ⟨?_,fun j low high no=> keep j (by omega) high (.inr (by omega)) no,ii,oo,cc,?_⟩
    · rw [show g'.foot start=g.foot start from g.advance_foot ..];exact ext
    · apply (charge tm le_rfl).trans;apply Finset.union_subset_union_right
      exact Finset.subset_union_right.trans Finset.subset_union_right
  have dp:=Nat.div_add_mod p ar
  have decomp : ar*idx+p%ar=p:=by rw [←div];exact dp
  cases yes : pkt.complete.isSome with
  | false =>
    have noPad:=empty yes
    have rem : p%ar+1< ar:=by have ne : ¬ p%ar+1+pkt.padding=ar:=fun h=> Bool.noConfusion (yes.symm.trans (endEq.mpr h));rw [noPad] at ne cap;omega
    have follow : next%ar=p%ar+1:=by
      have place : next=ar*idx+(p%ar+1):=by omega
      rw [place,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt rem]
    have enter : b.pc=e+340:=by simpa only [sweepRouteTarget,yes,Bool.false_eq_true,if_false] using whereAt
    obtain ⟨z,jump,stop,pad,im,fr⟩:=env'.partialBranch sites ω p valid div b enter nextState bLabel
    refine ⟨z,visit.trans jump,stop,pad.trans initial,?_,frame.trans g' fr⟩
    simpa only [follow,parent,yes,Bool.false_eq_true,if_false] using im
  | true =>
    have endGroup:=endEq.mp yes
    have emitted:=emits endGroup
    have nextMod : next%ar=0:=by
      have align : next=ar*idx+ar:=by omega
      rw [align,Nat.mul_add_mod_self_left,Nat.mod_self]
    have parEq : parent=some (parents[idx]'emitted).label:=by simp only [parent,yes,if_true,List.getElem?_eq_getElem emitted,Option.map_some]
    have finish : ∃ z,Reach Q ω b z ∧ z.pc=ret ∧ z.mem 21=b.mem 152 ∧ g'.posted base start 0 (some (parents[idx]'emitted).label) z ∧ g'.Frame base start b z:=by
      by_cases none : pkt.padding=0
      · have last : p%ar+1=ar:=by omega
        have entry : b.pc=e+3256:=by simpa only [sweepRouteTarget,yes,none,if_true] using whereAt
        exact env'.lastBranch sites ω p emitted valid div last b entry nextState bLabel
      · have entry : b.pc=e+1309:=by simpa only [sweepRouteTarget,yes,none,if_true,if_false] using whereAt
        have actualPad : (b.mem 150).toNat=pkt.padding:=by
          change b.mem 150=BitVec.ofNat w pkt.padding at count
          rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        exact env'.paddedBranch sites ω raw p pkt.padding actual distinct emitted rfl span.symm (by omega) endGroup small div valid b entry
          nextState actualPad bLabel
    obtain ⟨z,jump,stop,pad,im,fr⟩:=finish
    exact ⟨z,visit.trans jump,stop,pad.trans initial,(by rw [nextMod,parEq];exact im),frame.trans g' fr⟩
end LongExecution
end ExactPatternStream.ImplementationProof
end

/- Stage.LongEvaluatorCanonical -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader OnlineReport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem LongExecution.run_canonical {σ w level base start idx : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {L : Level}
    {S : List ParseTree} {A : List Bool} {parents : List ParseTree} {g : LongGroupTrace w σ P.length T.length L}
    (env : LongExecution P T seed level base start L S A parents idx g) {Q : Program} {e ret : ℕ}
    (sites : LongEvaluatorSites Q e ret) (ω : ℕ→BitVec w) (raw : ℕ) (actual : raw< S.length) (a : Config w) (atStart : a.pc=e) :
    let U:=labels S
    let cur:=(U.take raw).foldl (padNext L.u L.v L.c) (triggerStart L.c (A.getD 0 false),padResidue L.c (-1))
    let ρ:=padRho U A L.u L.c L.v
    let ar:=L.c+2
    let pos:=ρ raw
    let next:=ρ (raw+1)
    let x:=S[raw].label
    let f:=unfinishedLane seed T.length L cur.1 cur.2 (g.children.take (pos%ar))
    let out:=f.update f.state x
    pos/ar=idx → g.trigger=cur.1 → g.countdown=cur.2 →
    g.Ready base start (pos%ar) a → a.mem 37=packedLabelWord w σ P.length L.i x →
    ∃ z,Reach Q ω a z ∧ z.pc=ret ∧ (z.mem 21).toNat=out.2.1 ∧
      (g.advance x).posted base start (next%ar) out.2.2 z ∧ (g.advance x).Frame base start a z:=by
  intro U cur ρ ar pos next x f out div trig timer ready child
  let pkt:=g.packet x
  let pad:=if triggerHit L.u L.v L.c cur.1 x then cur.2.val else 0
  have howMany : pkt.padding=pad:=by
    dsimp only [pkt,LongGroupTrace.packet,pad]
    rw [trig,timer]
    cases h:triggerHit L.u L.v L.c cur.1 x <;> cases hcur:cur.2.val <;> simp [fusedPacket,h,hcur]
  have actualLevel:=env.levelAt
  subst L
  let L:=lvl (seededBuild P T seed) level
  have adj:=adjacent (seededF seed) (rawStr P) (rawStr T) level env.live
  have fresh : Label.marker L.i∉U:=by
    have both:=reachable_shape (seededF seed) (rawStr P) (rawStr T) level env.live.le
    change Label.marker L.i∉labels S
    rcases env.side with h|h
    · rw [h.1];exact both.1.noMarkers _
    · rw [h.1];exact both.2.noMarkers _
  have follows : ∀ j,1≤ j → j≤ U.length → A.getD j false=alphaOf (U.getD (j-1) default):=by
    obtain ⟨pat,txt⟩:=AnnotationProof.level_follows P T seed level env.live.le
    rcases env.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact pat
    · exact txt
  have cursor0:=(reader_canonical_group_cursor U A L.u L.v (.marker L.i) L.c adj.distinct fresh follows raw
    (by simpa only [U,labels,List.length_map] using actual.le)).1
  change pos%ar+cur.2.val=L.c+1 at cursor0
  have cursor : pos%ar+g.countdown.val=L.c+1:=by rw [timer];exact cursor0
  have ord:=trained_child_outcome P T seed env.lengths.1 env.lengths.2.1 env.lengths.2.2.1 level env.live S A parents env.side raw actual
  let seen:=(counterChildLabels L S A (pos/ar)).take (pos%ar)
  let lane:=unfinishedLane seed T.length L cur.1 cur.2 seen
  let result:=lane.update lane.state x
  change result.2.1=pad ∧ result.2.2=(if pos%ar+1+pad=ar then parents[pos/ar]?.map ParseTree.label else none) ∧
    (pos%ar+1+pad=ar → pos/ar< parents.length) ∧ _ ∧ next=pos+1+pad ∧ _ at ord
  have eqSeen : g.children.take (pos%ar)=seen:=by dsimp only [seen];rw [div,env.children]
  have eqOut : out=result:=by dsimp only [out,result,f,lane];rw [eqSeen]
  have padding : out.2.1=pkt.padding:=eqOut ▸ ord.1.trans howMany.symm
  have sent : out.2.2=(if pkt.complete.isSome then parents[idx]?.map ParseTree.label else none):=by
    rw [eqOut,ord.2.1,←howMany,div]
    have edge:=(g.packet_position x (pos%ar) cursor).1
    change pkt.complete.isSome=true ↔ pos%ar+1+pkt.padding=ar at edge
    by_cases endGroup : pos%ar+1+pkt.padding=ar
    · rw [if_pos endGroup,if_pos (edge.mpr endGroup)]
    · rw [if_neg endGroup,if_neg (fun sent=> endGroup (edge.mp sent))]
  have span : next=pos+1+pkt.padding:=ord.2.2.2.2.1.trans (by rw [howMany])
  have emits : pos%ar+1+pkt.padding=ar → idx< parents.length:=by
    intro endGroup
    rw [howMany] at endGroup
    exact div ▸ ord.2.2.1 endGroup
  obtain ⟨z,hz,loc,count,post,eff⟩:=env.run sites ω raw actual a atStart div cursor span emits ready child
  have small : pkt.padding<2^w:=by
    have lim:=env.arity
    have bound:=(g.packet_position x (pos%ar) cursor).2.2.1
    change pkt.padding≤ g.countdown.val at bound
    have:=g.countdown.isLt;omega
  refine ⟨z,hz,loc,?_,?_,eff⟩
  · change z.mem 21=BitVec.ofNat w pkt.padding at count
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,padding]
  · rw [sent];exact post
end ExactPatternStream.ImplementationProof
end

/- Stage.PhysicalGroupFrames -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport MeasureTheory MainProof
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem physical_group_frame {w base start size : ℕ} {arena : Finset ℕ} {a b : Config w}
    (safe : 512≤ base)
    (outside : ∀ v,v< start ∨ start+size≤ v → readBit b.mem base v=readBit a.mem base v)
    (regs : ∀ r,160≤ r → r< base → r≠233 → r≠234 → (r<408 ∨ 456≤ r) → b.mem r=a.mem r)
    (ins : b.input=a.input) (out : b.output=a.output) (coins : b.coinPos=a.coinPos)
    (written : b.written⊆a.written∪arena) : PhysicalGroupFrame base start size arena a b := by
  refine ⟨outside,fun r lo x y hi=> regs r (by omega) (by omega) x y (by omega),⟨ins,out,coins,written,?_⟩⟩
  intro r hr
  unfold textProtected at hr
  exact regs r (by omega) (by omega) (by omega) (by omega) (by omega)

theorem physical_group_long_frame {w σ m n base start : ℕ} {arena : Finset ℕ} {a b : Config w}
    {L : Level} (group : LongGroupTrace w σ m n L) (safe : 512≤ base) (sub : group.evaluatorCells base start⊆arena)
    (effect : group.Frame base start a b) :
    PhysicalGroupFrame base start (countPayloadBits σ m n L.i L.c) arena a b := by
  have sz:=long_footer_size group start
  apply physical_group_frame safe (fun j hj=> effect.bits j (by omega))
    (fun r lo hi _ _ separate=> effect.high r lo hi separate)
    effect.input effect.output effect.coins
  exact effect.writes.trans (Finset.union_subset_union_right sub)

theorem packed_long_environment {σ w k i h raw : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k)
    (wide : 2*(64*(k+1)+33)*ell T.length≤ w) (hi : i< h) (live : h≤ topIndex (seededBuild P T s)) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let base:=promotionHeapBase w σ P.length
    let start:=trainedPayloadStart σ P.length T.length B i
    let A:=trainedParentArena w σ P.length T.length B h
    CountedChildBounds w σ P.length T.length i base start L A →
    ∀ (S : List ParseTree) (ann : List Bool) (parents : List ParseTree),
    ((S=L.P ∧ ann=L.AP ∧ parents=(lvl B (i+1)).P) ∨ (S=L.T ∧ ann=L.AT ∧ parents=(lvl B (i+1)).T)) →
    let cur:=countedCursor L S ann raw
    let idx:=countedOrdinal L S ann raw/L.g
    let xs:=counterChildLabels L S ann idx
    ∀ (done spare : Bool),hashB σ P.length<(L.c+2)*levelBits σ P.length L.i →
      LongExecution P T s i base start L S ann parents idx (packedLongTrace (w:=w) (n:=T.length) s L xs cur.1 cur.2 done spare) := by
  intro B L base start A bound S ann parents side cur idx xs done spare mode
  have dim : L.i=i:=(dimensions (seededF s) (rawStr P) (rawStr T) i (hi.trans_le live).le).1
  have long:=bound.long (by simpa only [dim] using mode)
  let g : LongGroupTrace w σ P.length T.length L:=packedLongTrace s L xs cur.1 cur.2 done spare
  have finish:=long_footer_size g start
  change g.foot start+5=start+countPayloadBits σ P.length T.length L.i L.c at finish
  rw [dim] at finish
  have bit:=bound.endBit
  have endAt:=bound.endAddr
  have foot : g.foot start≤ start+countPayloadBits σ P.length T.length i L.c:=by omega
  refine ⟨⟨hm,mn,twice,hn⟩,⟨k,alpha,wide⟩,hi.trans_le live,rfl,side,rfl,counter_child_inputs_map ..,rfl,
    (by decide : 456≤512).trans bound.safe,?_,mode,?_,bound.slot,?_,foot.trans_lt bit,?_⟩
  · simpa only [dim] using long.1
  · simpa only [dim] using long.2.1
  · simpa only [Nat.max_eq_right (by omega : 1≤ L.c+2)] using bound.arity
  · exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) foot) base) 1).trans_lt endAt

end ExactPatternStream.ImplementationProof
end

/- Stage.GroupOrdinalReturn -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

set_option maxRecDepth 7000
set_option maxHeartbeats 1300000

theorem ordinal_payload_size {σ m w n base start : ℕ} (s : Seeds σ m) (L : Level)
    (S : List ParseTree) (A : List Bool) (k : ℕ) (bits : List Bool)
    (row : ordinalPayload s w n base start L S A k bits) :
    bits.length=countPayloadBits σ m n L.i L.c := by
  let xs:=countedPending L S A k
  let stack:=groupCounterState σ m n L.c xs
  obtain ⟨work,root,done,spare,_,_,_,image⟩:=row
  have len : stack.1.length=Nat.clog 2 (L.c+2):=(group_counter_layout σ m n L.c xs).1
  rw [image,List.length_append,counter_record_prefix_length,List.length_append,counter_fields_length,List.length_append]
  change _+((stack.1.length+1)*slotBits (kCnt σ m) n+5)=_
  rw [len]
  simp only [countPayloadBits]
  omega

theorem ordinal_return_position {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (i : ℕ)
    (live : i< topIndex (seededBuild P T s)) :
    let L:=lvl (seededBuild P T s) i
    let D:=lvl (seededBuild P T s) (i+1)
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ k,(hk : k< S.length) →
      let x:=S[k].label
      let old:=countedOrdinal L S A k
      let next:=countedOrdinal L S A (k+1)
      let cur:=countedCursor L S A k
      let padding:=ordinalPadding L S A k x
      let closes:=old%L.g+1+padding=L.g
      let out:=if closes then 0 else old%L.g+1
      let G:=counterChildLabels L S A (old/L.g)
      countedCursor L S A (k+1)=padNext L.u L.v L.c cur x ∧
        next%L.g=out ∧ countedPending L S A (k+1)=G.take out ∧
        (closes ↔ (triggerHit L.u L.v L.c cur.1 x || decide (cur.2.val=0))=true) := by
  intro L D S A parents side k hk x old next cur padding closes out G
  let U:=labels S
  have ux : k< U.length:=by simpa only [U,labels,List.length_map] using hk
  have symbol : U[k]'ux=x:=by simp only [U,labels,List.getElem_map,x]
  have qnext : countedCursor L S A (k+1)=padNext L.u L.v L.c cur x:=by
    unfold countedCursor
    rw [List.take_succ_eq_append_getElem ux,List.foldl_append,symbol];rfl
  have adj : Adjacent (seededF s) L D:=adjacent (seededF s) (rawStr P) (rawStr T) i live
  have noMarker : .marker L.i∉U:=by
    have clean:=reachable_shape (seededF s) (rawStr P) (rawStr T) i live.le
    rcases side with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact clean.1.noMarkers _
    · exact clean.2.noMarkers _
  have follows : ∀ j,1≤ j → j≤ U.length → A.getD j false=alphaOf (U.getD (j-1) default):=by
    have ann:=AnnotationProof.level_follows P T s i live.le
    rcases side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact ann.1
    · exact ann.2
  have span:=canonical_child_span L S A adj.distinct noMarker follows k hk
  dsimp only at span
  rw [show (labels S)[k]'(by simpa [labels] using hk)=x from symbol] at span
  let hit:=triggerHit L.u L.v L.c cur.1 x
  let finished:=hit || decide (cur.2.val=0)
  let packet:=x::List.replicate padding (.marker L.i)
  change next=old+packet.length ∧ old%L.g+packet.length≤ L.g ∧ (finished=true ↔ old%L.g+packet.length=L.g) ∧ _ at span
  obtain ⟨nextEq,bound,ended,_⟩:=span
  have len : packet.length=padding+1:=by simp [packet]
  have yes : closes ↔ finished=true:=by rw [ended,len];dsimp only [closes];omega
  have modBase:=Nat.div_add_mod old L.g
  have atNext : next=L.g*(old/L.g)+(old%L.g+packet.length):=by omega
  have gp : 0< L.g:=by dsimp [Level.g];omega
  refine ⟨qnext,?_,?_,yes⟩
  · by_cases close : closes
    · rw [atNext,(ended.mp (yes.mp close)),Nat.mul_add_mod_self_left,Nat.mod_self,show out=0 from if_pos close]
    · have noHit : hit=false:=by
        cases h:hit with
        | false => rfl
        | true => exact False.elim (close (yes.mpr (by simp [finished,h])))
      have zero : padding=0:=by change (if hit then _ else _)=_;rw [noHit];rfl
      have strictBound : old%L.g+packet.length< L.g:=lt_of_le_of_ne bound (fun z=> close (yes.mpr (ended.mpr z)))
      rw [atNext,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt strictBound,show out=old%L.g+1 from if_neg close,len,zero]
  · change (counterChildLabels L S A (next/L.g)).take (next%L.g)=_
    by_cases close : closes
    · rw [atNext,(ended.mp (yes.mp close)),Nat.mul_add_mod_self_left,Nat.mod_self,show out=0 from if_pos close]
      rfl
    · have noHit : hit=false:=by
        cases h:hit with
        | false => rfl
        | true => exact False.elim (close (yes.mpr (by simp [finished,h])))
      have zero : padding=0:=by change (if hit then _ else _)=_;rw [noHit];rfl
      have strictBound : old%L.g+packet.length< L.g:=lt_of_le_of_ne bound (fun z=> close (yes.mpr (ended.mpr z)))
      rw [atNext,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt strictBound,Nat.mul_add_div gp,Nat.div_eq_of_lt strictBound,
        Nat.add_zero,show out=old%L.g+1 from if_neg close,len,zero]

private theorem lemma92GroupOrdinalReturn_advance_long_packed {σ m n w : ℕ} (s : Seeds σ m) (L : Level) (xs : List Label)
    (q : TriggerState L.c×Fin (L.c+2)) (done spare : Bool) (x : Label) :
    let g : LongGroupTrace w σ m n L:=packedLongTrace s L xs q.1 q.2 done spare
    let nQ:=padNext L.u L.v L.c q x
    g.advance x=packedLongTrace s L xs nQ.1 nQ.2 done spare := by
  intro g nQ
  simp only [g,nQ,packedLongTrace,LongGroupTrace.advance,padNext,padEmit]
  split <;> rfl

theorem ordinal_long_return {σ w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (i base start : ℕ)
    (live : i< topIndex (seededBuild P T s)) :
    let L:=lvl (seededBuild P T s) i
    let D:=lvl (seededBuild P T s) (i+1)
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ k,(hk : k< S.length) →
      let x:=S[k].label
      let pos:=countedOrdinal L S A k
      let cur:=countedCursor L S A k
      let G:=counterChildLabels L S A (pos/L.g)
      let nxt:=countedOrdinal L S A (k+1)%L.g
      ∀ done spare,let g : LongGroupTrace w σ P.length T.length L:=packedLongTrace s L G cur.1 cur.2 done spare
        hashB σ P.length<(L.c+2)*levelBits σ P.length L.i → ∀ d : Config w,
        (∃ work,HeaderImage d base start ((g.advance x).image work nxt)) →
        ParkedChild d σ P.length L.i L.c base start (g.advance x).row ((g.advance x).children.take nxt) →
        ∃ bits,ordinalPayload s w T.length base start L S A (k+1) bits ∧ HeaderImage d base start bits := by
  intro L D S A parents side k hk x pos cur G nxt done spare g long d img parked
  obtain ⟨next,slot,pending,_⟩:=ordinal_return_position P T s hm mn twice i live S A parents side k hk
  change countedCursor L S A (k+1)=padNext L.u L.v L.c cur x at next
  change countedPending L S A (k+1)=G.take _ at pending
  have nextList : countedPending L S A (k+1)=G.take nxt:=pending.trans (congrArg G.take slot.symm)
  rw [show g.advance x=_ from lemma92GroupOrdinalReturn_advance_long_packed s L G cur done spare x] at img parked
  obtain ⟨bits,ready,image⟩:=packed_long_stored_meaning s base start L G _ _ done spare nxt long d img parked
  exact ⟨bits,by dsimp only [ordinalPayload];rw [next,nextList];exact ready,image⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedLongArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem long_group_cells_in_arena {σ m n w i h : ℕ} (B : List Level) (inside : i< h)
    (dim : (lvl B i).i=i) (pos : 0< w) (g : LongGroupTrace w σ m n (lvl B i)) :
    let L:=lvl B i
    let base:=promotionHeapBase w σ m
    let start:=trainedPayloadStart σ m n B i
    let A:=trainedParentArena w σ m n B h
    childProjectionCells w σ m L.i L.c base start⊆A → g.evaluatorCells base start⊆A := by
  intro L base start A proj
  let endBit:=trainedHeapBits σ m n B h
  have area:=trained_row_area w σ m n B h pos
  have foot:=long_footer_size g start
  have total:=trained_payload_end σ m n B i h inside
  change g.foot start+5=start+countPayloadBits σ m n L.i L.c at foot
  rw [show L.i=i from dim] at foot
  change start+countPayloadBits σ m n i L.c≤ endBit at total
  have hf : g.foot start≤ endBit:=by omega
  let root:=g.bank start+Nat.clog 2 (L.c+2)*slotBits (kCnt σ m) n
  have hroot : root≤ endBit:=by
    change g.bank start+(Nat.clog 2 (L.c+2)+1)*slotBits (kCnt σ m) n≤ endBit at hf
    dsimp [root];rw [Nat.add_mul,one_mul] at hf;omega
  have pair : LongGroupTrace.control (σ:=σ) (m:=m) (L:=L) start≤ endBit:=by
    unfold LongGroupTrace.control; rw [show L.i=i from dim];simp only [countPayloadBits] at total;omega
  have reg : Finset.range 48⊆A:=(Finset.range_mono (by decide)).trans area.low
  have reg160 : Finset.range 160⊆A:=(Finset.range_mono (by decide)).trans area.low
  have marks : sweepMarkerCells⊆A:=(show sweepMarkerCells⊆Finset.range 160 by decide).trans reg160
  have temp:=area.interval 408 456 (by decide)
  have stk:=area.stack (g.bank start) root hroot
  have ff:=area.word _ hf
  have rr:=area.word _ hroot
  have bank:=Finset.union_subset temp proj
  have single : 32∈A:=reg (by decide)
  have small : ({17,18,43,44,45,46,47}:Finset ℕ)⊆A:=(show _⊆Finset.range 48 by decide).trans reg
  have pop : ({32,34,35}:Finset ℕ)⊆A:=(show _⊆Finset.range 48 by decide).trans reg
  have regs : ({150,152,154,155,156}:Finset ℕ)⊆A:=(show _⊆Finset.range 160 by decide).trans reg160
  have cells : g.cells base start 408⊆A:=Finset.union_subset
    (Finset.union_subset bank (Finset.insert_subset_iff.mpr ⟨single,stk⟩)) (Finset.union_subset ff small)
  have closed : g.closeCells base start 408⊆A:=Finset.union_subset bank
    (Finset.union_subset (Finset.union_subset stk pop) (Finset.union_subset reg rr))
  exact Finset.union_subset (Finset.union_subset cells closed) (Finset.union_subset marks
    (Finset.union_subset temp (Finset.union_subset (Finset.union_subset reg (area.word _ pair)) regs)))

end ExactPatternStream.ImplementationProof
end

/- Stage.LongPhysicalKernel -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader OnlineReport
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem placed_long_group_child {σ w exponent i h entry : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (alpha : σ≤ T.length^exponent) (wide : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (hi : i< h) (live : h≤ topIndex (seededBuild P T seed)) (Q : Program) (ω : Tape w)
    (sites : PatternNormalizedAt Q entry physicalShortRow physicalLongRow) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let D:=lvl B (i+1)
    let base:=promotionHeapBase w σ P.length
    let start:=trainedPayloadStart σ P.length T.length B i
    let arena:=trainedParentArena w σ P.length T.length B h
    CountedChildBounds w σ P.length T.length i base start L arena →
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    ((S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) →
    ∀ (k : ℕ) (valid : k< S.length) (done spare : Bool),
    let x:=S[k].label
    let pos:=countedOrdinal L S A k
    let cur:=countedCursor L S A k
    let xs:=counterChildLabels L S A (pos/L.g)
    let group : LongGroupTrace w σ P.length T.length L:=packedLongTrace seed L xs cur.1 cur.2 done spare
    hashB σ P.length<(L.c+2)*levelBits σ P.length L.i →
    ∀ a : Config w,a.pc=normalizedLongEntry entry physicalShortRow → group.Ready base start (pos%L.g) a →
      a.mem 37=packedLabelWord w σ P.length L.i x →
      PlacedGroupReturn seed Q ω T.length base i start (entry+8490) L S A parents k valid arena a:=by
  intro B L D base start arena bound S A parents side k valid done spare x pos cur xs group long a pc ready label
  let lc:=normalizedLongEntry entry physicalShortRow
  let stop:=lc+5578
  have offset : stop=entry+8490:=by
    simp only [stop,lc,normalizedLongEntry,normalizedLongGate,normalizedShortEntry,physicalShortRow,sweep_short_evaluator_length]
  have place:=sites.longCall
  change NormalizedCodeAt Q lc (sweepLongEvaluator lc stop) at place
  obtain ⟨pre,post,atPC,layout⟩:=place.split (by rw [sweep_long_evaluator_length];decide)
  have localSites : LongEvaluatorSites Q lc stop:=by
    rw [layout,←atPC];exact long_evaluator_sites pre post stop
  have dim : L.i=i:=(dimensions (seededF seed) (rawStr P) (rawStr T) i (hi.trans_le live).le).1
  have env:=packed_long_environment (i:=i) (h:=h) (raw:=k) P T seed hm mn twice hn alpha wide hi live bound S A parents side done spare long
  obtain ⟨d,path,loc,pad,shown,fr⟩:=env.run_canonical localSites ω k valid a pc rfl rfl rfl ready label
  let z:=ordinalLane seed T.length L S A k
  let out:=z.update z.state x
  change (d.mem 21).toNat=out.2.1 at pad
  let next:=countedOrdinal L S A (k+1)%L.g
  change (group.advance x).posted base start next out.2.2 d at shown
  obtain ⟨img,park,carry,packed⟩:=shown
  obtain ⟨data,good,now⟩:=ordinal_long_return P T seed hm mn twice i base start (hi.trans_le live) S A parents side k valid
    done spare long d img park
  have size:=ordinal_payload_size seed L S A (k+1) data good
  have semantic:=trained_child_outcome P T seed hm mn twice i (hi.trans_le live) S A parents side k valid
  have amount : out.2.1=ordinalPadding L S A k x:=semantic.1
  have answer : out.2.2=keptParent L S A parents k x:=semantic.2.1
  have longAt : hashB σ P.length<(L.c+2)*levelBits σ P.length i:=
    Eq.mp (congrArg (fun j=> hashB σ P.length<(L.c+2)*levelBits σ P.length j) dim) long
  have proj : childProjectionCells w σ P.length L.i L.c base start⊆arena:=
    Eq.mpr (congrArg (fun j=> childProjectionCells w σ P.length j L.c base start⊆arena) dim) (bound.long longAt).2.2
  have range : (group.advance x).evaluatorCells base start⊆arena:=
    long_group_cells_in_arena (σ:=σ) (m:=P.length) (n:=T.length) (w:=w) B hi dim bound.wordPos (group.advance x) proj
  have frame:=physical_group_long_frame (group.advance x) bound.safe range fr
  have sz := size.trans (congrArg (fun j=> countPayloadBits σ P.length T.length j L.c) dim)
  have inArena:=Eq.mp (congrArg (fun j=> PhysicalGroupFrame base start (countPayloadBits σ P.length T.length j L.c) arena a d) dim) frame
  refine ⟨d,path,loc.trans offset,⟨data,sz,good,now⟩,pad.trans amount,carry.trans (congrArg (fun y=> MachineProof.bitWord w (Option.isSome y)) answer),?_,inArena⟩
  intro y sent
  have h:=packed y (answer.trans sent)
  simpa only [dim] using h
end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader OnlineReport

theorem solution {σ w exponent i h entry : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (alpha : σ≤ T.length^exponent) (wide : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (hi : i< h) (live : h≤ topIndex (seededBuild P T seed)) (Q : Program) (ω : Tape w)
    (sites : PatternNormalizedAt Q entry physicalShortRow physicalLongRow) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let D:=lvl B (i+1)
    let base:=promotionHeapBase w σ P.length
    let start:=trainedPayloadStart σ P.length T.length B i
    let arena:=trainedParentArena w σ P.length T.length B h
    CountedChildBounds w σ P.length T.length i base start L arena →
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    ((S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) →
    ∀ (k : ℕ) (valid : k< S.length) (done spare : Bool),
    let x:=S[k].label
    let pos:=countedOrdinal L S A k
    let cur:=countedCursor L S A k
    let xs:=counterChildLabels L S A (pos/L.g)
    let group : LongGroupTrace w σ P.length T.length L:=packedLongTrace seed L xs cur.1 cur.2 done spare
    hashB σ P.length<(L.c+2)*levelBits σ P.length L.i →
    ∀ a : Config w,a.pc=normalizedLongEntry entry physicalShortRow → group.Ready base start (pos%L.g) a →
      a.mem 37=packedLabelWord w σ P.length L.i x →
      PlacedGroupReturn seed Q ω T.length base i start (entry+8490) L S A parents k valid arena a :=
  @ExactPatternStream.ImplementationProof.placed_long_group_child σ w exponent i h entry P T seed hm mn twice hn alpha wide hi live Q ω sites
