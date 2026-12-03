-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.persistent_short_close
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:35:59.859512+00:00
-- url     : https://prove2.me/submissions/886faafd-3d1e-4e84-8ed1-c7ea30f68295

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

theorem slots_head_write {w : ℕ} {a b : ℕ→BitVec w} {base off width old new : ℕ}
    (xs : List ℕ) (image : SlotsAt a base off width (old::xs))
    (bits : ∀ j,readBit b base j =
      if off ≤ j ∧ j < (off+width) then new.testBit (j-off) else readBit a base j) :
    SlotsAt b base off width (new::xs) := by
  refine ⟨?_,slots_same xs image.2 ?_⟩
  · intro j hj
    rw [bits,if_pos (by omega),Nat.add_sub_cancel_left]
  · intro j hj
    rw [bits,if_neg (by omega)]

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

theorem slot_signed_bound {w width digit : ℕ} (fit : digit < 2^width) (widthFit : width+1 ≤ w) :
    2*digit < 2^w := by
  have rise := Nat.mul_lt_mul_of_pos_left fit (by decide : 0 < 2)
  have times : 2*2^width=2^(width+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [times] at rise
  exact Nat.lt_of_lt_of_le rise (Nat.pow_le_pow_right (by decide) widthFit)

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

theorem counter_record_slot_patch {w base pos width : ℕ} (c d : Config w)
    (pre flags : List Bool) (xs ys : List ℕ) (size : ys.length = xs.length)
    (old : HeaderImage c base pos (pre ++ (counterFields width xs ++ flags)))
    (next : SlotsAt d.mem base (pos+pre.length) width ys)
    (outside : ∀ j, j< pos+pre.length ∨ pos+pre.length+xs.length*width≤ j →
      readBit d.mem base j=readBit c.mem base j) :
    HeaderImage d base pos (pre ++ (counterFields width ys ++ flags)) := by
  obtain ⟨head,body⟩ := (header_image_append_iff c pre _).mp old
  obtain ⟨_,tail⟩ := (header_image_append_iff c _ flags).mp body
  apply (header_image_append_iff d pre _).mpr
  refine ⟨fun j hj => (outside _ (.inl (by omega))).trans (head j hj),?_⟩
  apply (header_image_append_iff d _ flags).mpr
  refine ⟨(counter_fields_image d ys).mpr next,?_⟩
  rw [counter_fields_length,size]
  rw [counter_fields_length] at tail
  exact fun j hj => (outside _ (.inr (Nat.le_add_right _ _))).trans (tail j hj)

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

theorem packed_raw_label (w σ m a : ℕ) (ha : a < σ) :
    packedLabelWord w σ m 0 (.raw a) = BitVec.ofNat w a := by
  have fit : a < 2^levelBits σ m 0 :=
    ha.trans_le ((Nat.le_add_right σ 2).trans (Nat.le_pow_clog (by decide) (σ+2)))
  apply BitVec.eq_of_toNat_eq
  rw [packedLabelWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (BitVec.ofBoolListBE ((List.range (levelBits σ m 0)).reverse.map fun j => a.testBit j)).toNat % 2^w = a % 2^w
  rw [PackedRAM.decode_reversed_test_bits fit]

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

/- Stage.ProjectionJobBank -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobBank_find_job_depth (counts : Nat → Nat) (d i : Nat) (inside : i ≤ d)
    (hit : counts i ≠ 0) (absent : ∀ j, i < j → counts j=0) :
    findJobDepth counts d=some i := by
  induction d with
  | zero =>
      have h : i=0 := by omega
      subst i
      simp [findJobDepth,hit]
  | succ d ih =>
      by_cases top : i=d+1
      · subst i
        simp [findJobDepth,hit]
      · have higher : i< d+1 := by omega
        rw [findJobDepth,if_pos (absent (d+1) higher)]
        exact ih (by omega)

private theorem lemma92ProjectionJobBank_jobs_above {d j : Nat} {xs : List (Nat × Nat)}
    (h : orderedJobs d xs) (above : d < j) : jobsAt j xs=[] := by
  induction xs generalizing d with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨i,x⟩:=t
      obtain ⟨hi,tail⟩:=h
      have hji : j ≠ i := by omega
      simp [jobsAt,hji,ih tail (Nat.lt_of_le_of_lt hi above)]

theorem job_bank_top (i x : Nat) (rest : List (Nat × Nat)) (tail : orderedJobs i rest) :
    (jobsAt i ((i,x)::rest)).head?=some x ∧
      ∀ j, i < j → jobsAt j ((i,x)::rest)=[] := by
  refine ⟨by simp [jobsAt],?_⟩
  intro j hi
  exact lemma92ProjectionJobBank_jobs_above (show orderedJobs i ((i,x)::rest) from ⟨Nat.le_refl _,tail⟩) hi

theorem job_bank_scan (d i x : Nat) (rest : List (Nat × Nat)) (ord : orderedJobs d ((i,x)::rest)) :
    let counts := fun j=> (jobsAt j ((i,x)::rest)).length
    findJobDepth counts d=some i := by
  have absent:= (job_bank_top i x rest ord.2).2
  apply lemma92ProjectionJobBank_find_job_depth _ d i ord.1
  · simp [jobsAt]
  · intro j hi
    rw [absent j hi]
    rfl

theorem job_bank_children (i a b j : Nat) (rest : List (Nat × Nat)) (tail : orderedJobs i rest) :
    jobsAt j ((i+1,a)::(i+1,b)::rest)=
      if j=i+1 then [a,b] else jobsAt j rest := by
  by_cases same : j=i+1
  · subst j
    simp [jobsAt,lemma92ProjectionJobBank_jobs_above tail (Nat.lt_succ_self i)]
  · simp [jobsAt,same]

theorem job_bank_dispatch (d i x a b : Nat) (rest : List (Nat × Nat))
    (source : orderedJobs d ((i,x)::rest)) (bounded : boundedJobs ((i,x)::rest)) :
    orderedJobs d rest ∧ boundedJobs rest ∧
      orderedJobs (max d (i+1)) ((i+1,a)::(i+1,b)::rest) ∧ boundedJobs ((i+1,a)::(i+1,b)::rest) := by
  have weaken {r s : Nat} {xs : List (Nat × Nat)} (ord : orderedJobs r xs) (h : r ≤ s) :
      orderedJobs s xs := by
    rcases xs with _|⟨⟨j,y⟩,ys⟩
    · exact True.intro
    · exact ⟨Nat.le_trans ord.1 h,ord.2⟩
  obtain ⟨hi,tail⟩:=source
  have restBound : boundedJobs rest := by
    intro j
    have v:=bounded j
    by_cases same : j=i
    · simp only [jobsAt,if_pos same,List.length_cons] at v
      omega
    · simpa only [jobsAt,if_neg same] using v
  refine ⟨weaken tail hi,restBound,⟨Nat.le_max_right _ _,Nat.le_refl _,weaken tail (Nat.le_succ i)⟩,?_⟩
  intro j
  rw [job_bank_children i a b j rest tail]
  split
  · exact Nat.le_refl 2
  · exact restBound j

theorem job_bank_dispatch_below {d i x a b : Nat} (rest : List (Nat × Nat))
    (internal : i< d) (source : orderedJobs d ((i,x)::rest)) (bounded : boundedJobs ((i,x)::rest)) :
    orderedJobs d ((i+1,a)::(i+1,b)::rest) ∧ boundedJobs ((i+1,a)::(i+1,b)::rest) := by
  obtain ⟨_,_,ordered,cap⟩:=job_bank_dispatch d i x a b rest source bounded
  rw [Nat.max_eq_left internal] at ordered
  exact ⟨ordered,cap⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDriver -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionJobDriver_scan_empty (d : Nat) : findJobDepth (fun _=>0) d=none := by
  induction d with
  | zero => rfl
  | succ d ih => simp [findJobDepth,ih]

private theorem lemma92ProjectionJobDriver_setSlots_pop (i x : Nat) (more : List (Nat × Nat)) :
    lemma92ProjectionJobDriver_setSlots (fun j=> jobsAt j ((i,x)::more)) i (jobsAt i more)=fun j=> jobsAt j more := by
  funext j
  by_cases same : j=i
  · subst j
    simp [lemma92ProjectionJobDriver_setSlots]
  · simp [lemma92ProjectionJobDriver_setSlots,jobsAt,same]

private theorem lemma92ProjectionJobDriver_setSlots_children (i y z : Nat) (more : List (Nat × Nat))
    (ord : orderedJobs i more) :
    lemma92ProjectionJobDriver_setSlots (fun j=> jobsAt j more) (i+1) [y,z]=fun j=> jobsAt j ((i+1,y)::(i+1,z)::more) := by
  funext j
  exact (job_bank_children i y z j more ord).symm

theorem projection_slot_step_exact {S : Type} (d : Nat) (lane : ProjectionLane S)
    (s : ProjectionJobs S) (order : orderedJobs d s.pending) :
    projectionSlotStep d lane (jobSlotsOf s)=jobSlotsOf (projectionJobStep d lane s) := by
  cases s with
  | mk state pending =>
    cases pending with
    | nil =>
      have absent : findJobDepth (fun j=>(jobsAt j []).length) d=none := lemma92ProjectionJobDriver_scan_empty d
      simp [projectionSlotStep,jobSlotsOf,projectionJobStep,absent]
    | cons job more =>
      obtain ⟨i,x⟩:=job
      have ord : orderedJobs d ((i,x)::more) := order
      have top := job_bank_scan d i x more ord
      have current : jobsAt i ((i,x)::more)=x::jobsAt i more := by simp [jobsAt]
      simp only [projectionSlotStep,jobSlotsOf,projectionJobStep,top,current,lemma92ProjectionJobDriver_setSlots_pop]
      rcases act : lane state i x with ⟨next,emit⟩
      cases emit with
      | none => simp [act]
      | some pair =>
        obtain ⟨y,z⟩:=pair
        by_cases inner : i< d
        · simp [act,if_pos inner,lemma92ProjectionJobDriver_setSlots_children i y z more ord.2]
        · simp [act,if_neg inner]

theorem projection_job_step_invariant {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (s : ProjectionJobs S) (inv : JobInvariant d p s) :
    JobInvariant d p (projectionJobStep d lane s) := by
  cases s with
  | mk state pending =>
    cases pending with
    | nil => exact inv
    | cons job more =>
      obtain ⟨i,x⟩:=job
      obtain ⟨order,bound,value⟩:=inv
      change orderedJobs d ((i,x)::more) at order
      change boundedJobs ((i,x)::more) at bound
      change ∀ z∈((i,x)::more),z.2< p at value
      have restValid (u : Nat × Nat) (hu : u∈more) : u.2< p :=
        value u (List.mem_cons_of_mem _ hu)
      obtain ⟨restOrder,restBound,_,_⟩:=job_bank_dispatch d i x 0 0 more order bound
      have old : JobInvariant d p ⟨state,more⟩ := ⟨restOrder,restBound,restValid⟩
      have input : x< p := value _ List.mem_cons_self
      rcases h : lane state i x with ⟨state',emit⟩
      cases emit with
      | none => simpa [projectionJobStep,h,JobInvariant] using old
      | some pair =>
        obtain ⟨y,z⟩:=pair
        by_cases inner : i< d
        · simp only [projectionJobStep,h,if_pos inner]
          obtain ⟨order',bound'⟩:=job_bank_dispatch_below (a:=y) (b:=z) more inner order bound
          obtain ⟨hy,hz⟩:=safe state i x y z input (by rw [h])
          refine ⟨order',bound',?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact hy
          · rcases List.mem_cons.mp hv with rfl|hv
            · exact hz
            · exact restValid v hv
        · simpa [projectionJobStep,h,if_neg inner,JobInvariant] using old

private theorem lemma92ProjectionJobDriver_ticket_positive {d i : Nat} (inRange : i≤ d) : 0< jobTicket d i := by
  have h : 2^0<2^(d+1-i) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold jobTicket
  omega

private theorem lemma92ProjectionJobDriver_ticket_children {d i : Nat} (internal : i< d) :
    2*jobTicket d (i+1)+1=jobTicket d i := by
  let e:=d+1-(i+1)
  have step : d+1-i=e+1 := by
    dsimp [e]
    omega
  have positive : 0<2^e := Nat.pow_pos (by decide)
  unfold jobTicket
  change 2*(2^e-1)+1=2^(d+1-i)-1
  rw [step,Nat.pow_succ]
  omega

theorem projection_job_rank_decreases {S : Type} (d : Nat) (lane : ProjectionLane S)
    (s : ProjectionJobs S) (ordered : orderedJobs d s.pending) (live : s.pending≠[]) :
    projectionJobRank d (projectionJobStep d lane s).pending < projectionJobRank d s.pending := by
  rcases s with ⟨state,_|⟨⟨i,x⟩,more⟩⟩
  · exact False.elim (live rfl)
  have inRange : i≤ d := ordered.1
  have positive := lemma92ProjectionJobDriver_ticket_positive inRange
  rcases act : lane state i x with ⟨next,_|⟨y,z⟩⟩
  · simp only [projectionJobStep,act,projectionJobRank]
    omega
  · by_cases internal : i< d
    · have h := lemma92ProjectionJobDriver_ticket_children internal
      simp only [projectionJobStep,act,if_pos internal,projectionJobRank]
      omega
    · simp only [projectionJobStep,act,if_neg internal,projectionJobRank]
      omega

theorem projection_driver_invariant {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (t : Nat) (s : ProjectionJobs S) (inv : JobInvariant d p s) :
    JobInvariant d p (projectionJobRun d lane t s) ∧
      projectionSlotRun d lane t (jobSlotsOf s)=jobSlotsOf (projectionJobRun d lane t s) := by
  induction t generalizing s with
  | zero => exact ⟨inv,rfl⟩
  | succ t ih =>
    rw [projectionJobRun,projectionSlotRun,projection_slot_step_exact d lane s inv.1]
    exact ih (projectionJobStep d lane s) (projection_job_step_invariant d p lane safe s inv)

theorem projection_driver_terminates {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (t : Nat) (s : ProjectionJobs S) (inv : JobInvariant d p s)
    (fuel : projectionJobRank d s.pending≤ t) :
    (projectionJobRun d lane t s).pending=[] := by
  induction t generalizing s with
  | zero =>
    rcases s with ⟨state,_|⟨⟨i,x⟩,more⟩⟩
    · rfl
    · have ord : orderedJobs d ((i,x)::more) := inv.1
      have positive := lemma92ProjectionJobDriver_ticket_positive ord.1
      change jobTicket d i+projectionJobRank d more≤0 at fuel
      omega
  | succ t ih =>
    by_cases live : s.pending=[]
    · have same : projectionJobStep d lane s=s := by
        unfold projectionJobStep
        rw [live]
      rw [projectionJobRun,same]
      apply ih s inv
      rw [live]
      exact Nat.zero_le _
    · have rank := projection_job_rank_decreases d lane s inv.1 live
      rw [projectionJobRun]
      exact ih _ (projection_job_step_invariant d p lane safe s inv) (by omega)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDriverWorkspace -/
section
namespace ExactPatternStream.HashProof

theorem projection_driver_single_ready {S : Type} (d p : Nat) (lane : ProjectionLane S)
    (safe : LaneValues p lane) (state : S) (x : Nat) (fit : x< p) :
    let initial : ProjectionJobs S:=⟨state,[(0,x)]⟩
    let final:=projectionSlotRun d lane (jobTicket d 0) (jobSlotsOf initial)
    ∀ i, final.slots i=[] := by
  let initial : ProjectionJobs S:=⟨state,[(0,x)]⟩
  have inv : JobInvariant d p initial := by
    refine ⟨⟨Nat.zero_le _,True.intro⟩,?_,?_⟩
    · intro i
      by_cases here : i=0 <;> simp [initial,jobsAt,here]
    · intro z hz
      have eq : z=(0,x) := List.mem_singleton.mp hz
      simpa only [eq] using fit
  have limit : projectionJobRank d initial.pending≤ jobTicket d 0 := Nat.le_refl _
  have done:=projection_driver_terminates d p lane safe (jobTicket d 0) initial inv limit
  have exactRun:=(projection_driver_invariant d p lane safe (jobTicket d 0) initial inv).2
  change ∀ i : Nat, (projectionSlotRun d lane (jobTicket d 0) (jobSlotsOf initial)).slots i=[]
  intro i
  rw [exactRun]
  change jobsAt i (projectionJobRun d lane (jobTicket d 0) initial).pending=[]
  rw [done]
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

/- Stage.CounterSlotDispatchRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_dispatch {Q : Program} {entry vacant w : ℕ}
    (code : ∀ j < 5,Q[entry+j]?=(slotDispatchCode vacant)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry) (hw : 0 < w)
    (bound : 2*(c.mem 7).toNat < 2^w) :
    let d := run Q ω c 5
    d.pc=(if c.mem 7=0 then vacant else entry+5) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 20=c.mem 7 ∧ d.mem 5=c.mem 28 ∧ d.mem 8=1 ∧
    (∀ i∉regCells slotDispatchOps,d.mem i=c.mem i) ∧
    ∀ s ≤ 5,(run Q ω c s).written⊆c.written∪regCells slotDispatchOps := by
  let a := run Q ω c 4
  have setup : ∀ j < slotDispatchOps.length,Q[c.pc+j]? = slotDispatchOps[j]?.map Assignment.instr := by
    intro j hj
    rw [loc,code j (by change j < 4 at hj; omega),slotDispatchCode,
      List.getElem?_append_left (by simpa using hj),List.getElem?_map]
  obtain ⟨aLoc,aMem,inp,out,cur,writes⟩ := reg_circuit Q ω slotDispatchOps c setup
  have address : a.pc=entry+4 := aLoc.trans (congrArg (·+4) loc)
  change a.mem=regEval slotDispatchOps c.mem at aMem
  have branch : Q[a.pc]?=some (.bltz 14 vacant) := by
    rw [address,code 4 (by decide)]
    rfl
  have test : (a.mem 14).msb=decide (c.mem 7=0) := by
    rw [aMem]
    have h := header_zero_test hw (c.mem 7) bound
    have zero : (c.mem 7).toNat=0 ↔ c.mem 7=(0 : BitVec w) := by
      exact (BitVec.toNat_eq (x:=c.mem 7) (y:=0)).symm
    simp only [zero] at h
    simpa [slotDispatchOps,regEval,Assignment.apply,RegOp.eval] using h
  let d : Config w := {a with pc:=if c.mem 7=0 then vacant else entry+5}
  have final : step Q ω a=d := by
    rw [step,branch]
    change (if (a.mem 14).msb then {a with pc:=vacant} else {a with pc:=a.pc+1})=d
    rw [test,address]
    by_cases hz : c.mem 7=(0 : BitVec w)
    · rw [decide_eq_true hz]; simp only [d,if_pos hz]; rfl
    · rw [decide_eq_false hz]; simp only [d,if_neg hz]; rfl
  have runEq : run Q ω c 5=d := by
    change run Q ω c (4+1)=d
    rw [run_succ]
    exact final
  have keep (i : ℕ) (outside : i∉regCells slotDispatchOps) : a.mem i=c.mem i := by
    have apart : i≠8 ∧ i≠20 ∧ i≠5 ∧ i≠14 := by
      simpa [regCells,slotDispatchOps,and_assoc] using outside
    obtain ⟨h8,h20,h5,h14⟩ := apart
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,Function.update_of_ne,h8,h20,h5,h14]
  dsimp only
  rw [runEq]
  refine ⟨rfl,inp,out,cur,?_,?_,?_,keep,?_⟩
  · change a.mem 20=c.mem 7
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 5=c.mem 28
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 8=1
    rw [aMem]
    rfl
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [runEq]
    exact writes.le

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotRootRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_root {Q : Program} {w entry root remain : ℕ}
    (code : ∀ j < 3,Q[entry+j]?=(rootSlotCode root)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry) (hw : 0 < w)
    (left : (c.mem 29).toNat=remain) (bound : 2*remain < 2^w) :
    let d := run Q ω c 3
    d.pc=(if remain=0 then root else entry+3) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i ∉ ({8,14} : Finset ℕ),d.mem i=c.mem i) ∧
    ∀ s ≤ 3,(run Q ω c s).written⊆c.written∪{8,14} := by
  let a := c.assign 8 1
  let b := a.assign 14 (c.mem 29-1)
  have aLoc : a.pc=entry+1 := by simp [a,Config.assign,loc]
  have bLoc : b.pc=entry+2 := by simp [b,Config.assign,aLoc]
  have first : step Q ω c=a := by
    have i0 : Q[entry]?=some (.one 8) := code 0 (by decide)
    rw [step,loc,i0]
  have second : step Q ω a=b := by
    have i1 : Q[entry+1]?=some (.sub 14 29 8) := code 1 (by decide)
    rw [step,aLoc,i1]
    rfl
  have test : (b.mem 14).msb=decide (remain=0) := by
    have h := header_zero_test hw (c.mem 29) (by rwa [left])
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

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotAdvanceRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_advance {Q : Program} {w entry next off width remain : ℕ}
    (code : ∀ j < 8,Q[entry+j]?=(slotAdvanceCode next)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (hw : 0 < w) (cursor : (c.mem 24).toNat=off) (stepSize : (c.mem 27).toNat=width)
    (counter : (c.mem 29).toNat=remain+1) (fit : off+width < 2^w) :
    let d := run Q ω c 8
    d.pc=next ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 24).toNat=off+width ∧ (d.mem 29).toNat=remain ∧
    d.mem 1=d.mem 24 ∧ d.mem 2=c.mem 25 ∧ d.mem 3=c.mem 26 ∧ d.mem 4=c.mem 27 ∧
    (∀ i∉regCells slotAdvanceOps,d.mem i=c.mem i) ∧
    ∀ s ≤ 8,(run Q ω c s).written⊆c.written∪regCells slotAdvanceOps := by
  let a := run Q ω c 7
  have setup : ∀ j < slotAdvanceOps.length,Q[c.pc+j]?=slotAdvanceOps[j]?.map Assignment.instr := by
    intro j hj
    rw [loc,code j (by change j < 7 at hj; omega),slotAdvanceCode,
      List.getElem?_append_left (by simpa using hj),List.getElem?_map]
  obtain ⟨aLoc,aMem,inp,out,cur,writes⟩:=reg_circuit Q ω slotAdvanceOps c setup
  have address : a.pc=entry+7 := aLoc.trans (congrArg (·+7) loc)
  change a.mem=regEval slotAdvanceOps c.mem at aMem
  have jump : Q[a.pc]?=some (.jmp next) := by rw [address,code 7 (by decide)]; rfl
  have final : run Q ω c 8={a with pc:=next} := by
    change run Q ω c (7+1)=_
    rw [run_succ,step,jump]
  have advance : (c.mem 24+c.mem 27).toNat=off+width := by
    rw [BitVec.toNat_add,cursor,stepSize,Nat.mod_eq_of_lt fit]
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
  have sub : (c.mem 29-1).toNat=remain := by
    have h : (1:BitVec w) ≤ c.mem 29 := by
      rw [BitVec.le_def,one,counter]
      omega
    rw [BitVec.toNat_sub_of_le h,counter,one,Nat.add_sub_cancel]
  have keep (i : ℕ) (outside : i∉regCells slotAdvanceOps) : a.mem i=c.mem i := by
    obtain ⟨h24,h8,h29,h1,h2,h3,h4⟩ :
        i≠24 ∧ i≠8 ∧ i≠29 ∧ i≠1 ∧ i≠2 ∧ i≠3 ∧ i≠4 := by
      simpa [regCells,slotAdvanceOps,and_assoc] using outside
    rw [aMem]
    simp [slotAdvanceOps,regEval,Assignment.apply,Function.update_of_ne,h24,h8,h29,h1,h2,h3,h4]
  dsimp only
  rw [final]
  refine ⟨rfl,inp,out,cur,?_,?_,?_,?_,?_,?_,keep,?_⟩
  · change (a.mem 24).toNat=off+width
    rw [aMem]; exact advance
  · change (a.mem 29).toNat=remain
    rw [aMem]; exact sub
  · change a.mem 1=a.mem 24
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 2=c.mem 25
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 3=c.mem 26
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 4=c.mem 27
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [final]
    exact writes.le

end ExactPatternStream.CounterProof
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

theorem slots_output {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) :
    (slotsOf t s).2=cellDigit (pipeOut t s) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih s.2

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

theorem slots_sumK (k N : ℕ) (xs : List (ℕ×ℕ))
    (valid : ∀ z∈xs,IsCounter k z) (cap : (xs.map val).sum≤ N) :
    let t:=Nat.clog 2 xs.length
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    let q:=padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    decodeDigit k q.2=sumK k xs := by
  let t:=Nat.clog 2 xs.length
  let padded:=xs++List.replicate (2^t-xs.length) (0,0)
  have len : padded.length=2^t := by
    have h:=Nat.le_pow_clog (by decide : 1<2) xs.length
    simp [padded,t]; omega
  have good : ∀ z∈padded,IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with yes|zero
    · exact valid z yes
    · have eqn:=(List.mem_replicate.mp zero).2; subst z; simp [IsCounter]
  have total : (padded.map val).sum≤ N := by simpa [padded,val] using cap
  dsimp only
  change decodeDigit k (padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))).2=_
  rw [←slots_init,slots_fold,slots_output,decode_cell,pipeline_reads k N t padded len good total]
  rfl

end ExactPatternStream.CounterProof
end

/- Stage.PackedCounterCodec -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof

theorem inline_decode_counter_pair {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< decodeCounterPairOps.length,Q[c.pc+j]?=decodeCounterPairOps[j]?.map Assignment.instr)
    (k left right : ℕ) (hl : 0< left) (hr : 0< right)
    (a : (c.mem 20).toNat=left) (b : (c.mem 21).toNat=right)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 8).toNat=1) :
    let d := run Q ω c decodeCounterPairOps.length
    d.pc=c.pc+6 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    ((d.mem 1).toNat,(d.mem 2).toNat)=decodeDigit k left ∧
    ((d.mem 3).toNat,(d.mem 4).toNat)=decodeDigit k right ∧
    d.mem 5=c.mem 5 ∧ d.mem 23=c.mem 23 ∧ d.written=c.written∪regCells decodeCounterPairOps := by
  obtain ⟨pc,mem,input,output,coin,charged⟩ := reg_circuit Q ω decodeCounterPairOps c code
  have x : (c.mem 20-c.mem 8).toNat=left-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,unit,a]; omega),a,unit]
  have y : (c.mem 21-c.mem 8).toNat=right-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,unit,b]; omega),b,unit]
  refine ⟨pc,input,output,coin,?_,?_,?_,?_,charged⟩ <;>
    rw [mem] <;> simp [decodeCounterPairOps,regEval,Assignment.apply,RegOp.eval,
      decodeDigit,BitVec.toNat_udiv,BitVec.toNat_umod,x,y,radix]

theorem inline_encode_counter_result {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< encodeCounterResultOps.length,Q[c.pc+j]?=encodeCounterResultOps[j]?.map Assignment.instr)
    (k m e : ℕ) (mantissa : (c.mem 8).toNat=m) (exponent : (c.mem 9).toNat=e)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 6).toNat=1)
    (fit : 1+(m+2^(k+1)*e)<2^w) :
    let d := run Q ω c encodeCounterResultOps.length
    d.pc=c.pc+3 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 15).toNat=1+(m+2^(k+1)*e) ∧ d.written=c.written∪regCells encodeCounterResultOps := by
  obtain ⟨pc,mem,input,output,coin,charged⟩ := reg_circuit Q ω encodeCounterResultOps c code
  have prod : 2^(k+1)*e<2^w := by omega
  have packed : 2^(k+1)*e+m<2^w := by omega
  have sum : 2^(k+1)*e+m+1<2^w := by omega
  have word : (c.mem 23*c.mem 9+c.mem 8+c.mem 6).toNat=1+(m+2^(k+1)*e) := by
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,radix,exponent,mantissa,unit,
      Nat.mod_eq_of_lt prod,Nat.mod_eq_of_lt packed,Nat.mod_eq_of_lt sum]
    omega
  refine ⟨pc,input,output,coin,?_,charged⟩
  rw [mem]
  exact word

end ExactPatternStream.CounterProof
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

/- Stage.PackedCounterCarry -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof ImplementationProof PackedRAM

private theorem lemma92PackedCounterCarry_carry_decode_at {Q : Program} {entry : ℕ} (code : CounterCarryAt Q entry) :
    ∀ j< decodeCounterPairOps.length,Q[entry+j]?=decodeCounterPairOps[j]?.map Assignment.instr := by
  intro j hj
  rw [code j (by change j<6 at hj; omega),counterCarryCode,
    List.getElem?_append_left (by simpa [List.length_append] using (show j<18 by change j<6 at hj; omega) : j<18),
    List.getElem?_append_left (by simpa using hj),List.getElem?_map]

private theorem lemma92PackedCounterCarry_carry_merge_at {Q : Program} {entry : ℕ} (code : CounterCarryAt Q entry) :
    AtBoundary Q mergeCounterCode (entry+6) 12 := by
  intro j hj
  rw [Nat.add_assoc,code (6+j) (by omega),counterCarryCode,
    List.getElem?_append_left (by simpa using (show 6+j<18 by omega) : 6+j<18),
    List.getElem?_append_right (by change 6≤6+j; omega)]
  change (mergeCounterCode.map (offsetInstr (entry+6)))[6+j-6]?=_
  rw [Nat.add_sub_cancel_left,List.getElem?_map]

private theorem lemma92PackedCounterCarry_carry_encode_at {Q : Program} {entry : ℕ} (code : CounterCarryAt Q entry) :
    ∀ j< encodeCounterResultOps.length,Q[entry+18+j]?=encodeCounterResultOps[j]?.map Assignment.instr := by
  intro j hj
  have bound : j<3 := hj
  rw [Nat.add_assoc,code (18+j) (by omega),counterCarryCode,
    List.getElem?_append_right (by change 18≤18+j; omega)]
  change (encodeCounterResultOps.map Assignment.instr)[18+j-18]?=_
  rw [Nat.add_sub_cancel_left,List.getElem?_map]

private theorem lemma92PackedCounterCarry_reg_eval_frame {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    (i : ℕ) (keep : i∉regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons op ops ih =>
    have outside : i≠op.dst ∧ i∉regCells ops := by simpa [regCells] using keep
    change regEval ops (op.apply mem) i=mem i
    rw [ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

theorem inline_counter_carry {Q : Program} {w entry : ℕ} (code : CounterCarryAt Q entry)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry) (k n left right : ℕ)
    (hl : 0< left) (hr : 0< right)
    (a : (c.mem 20).toNat=left) (b : (c.mem 21).toNat=right)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 8).toNat=1)
    (precision : (c.mem 5).toNat=k) (kFit : k+1<2^w) (nFit : n<2^w)
    (sum : val (decodeDigit k left)+val (decodeDigit k right)≤ n)
    (fit : let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      1+(z.1+2^(k+1)*z.2)<2^w) :
    ∃ t, let d := run Q ω c t
      let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      d.pc=entry+21 ∧ (d.mem 15).toNat=1+(z.1+2^(k+1)*z.2) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i∉counterCarryCells,d.mem i=c.mem i) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪counterCarryCells := by
  let u := decodeDigit k left
  let v := decodeDigit k right
  let z := roundK k (val u+val v)
  let p := run Q ω c 6
  have dec : ∀ j< decodeCounterPairOps.length,
      Q[c.pc+j]?=decodeCounterPairOps[j]?.map Assignment.instr := pc.symm ▸ lemma92PackedCounterCarry_carry_decode_at code
  obtain ⟨lP,iP,oP,rP,hU,hV,kP,bP,wP⟩ :=
    inline_decode_counter_pair Q ω c dec k left right hl hr a b radix unit
  have lP' : p.pc=entry+6 := lP.trans (congrArg (·+6) pc)
  change p.mem 5=c.mem 5 at kP
  change p.mem 23=c.mem 23 at bP
  change p.written=c.written∪regCells decodeCounterPairOps at wP
  have pMem : p.mem=regEval decodeCounterPairOps c.mem := (reg_circuit Q ω _ c dec).2.1
  obtain ⟨loop,lM,res,one,iM,oM,rM,fM,wM⟩ :=
    inline_counter_merge_framed (lemma92PackedCounterCarry_carry_merge_at code) ω p lP' u v k n
      (congrArg Prod.fst hU) (congrArg Prod.snd hU) (congrArg Prod.fst hV) (congrArg Prod.snd hV)
      (by rw [kP,precision]) kFit nFit sum
  let m := run Q ω p loop
  have lM' : m.pc=entry+18 := lM
  have bM : (m.mem 23).toNat=2^(k+1) := by rw [fM 23 (by decide),bP,radix]
  have enc : ∀ j< encodeCounterResultOps.length,
      Q[m.pc+j]?=encodeCounterResultOps[j]?.map Assignment.instr := lM'.symm ▸ lemma92PackedCounterCarry_carry_encode_at code
  obtain ⟨lD,iD,oD,rD,digit,wD⟩ :=
    inline_encode_counter_result Q ω m enc k z.1 z.2
      (congrArg Prod.fst res) (congrArg Prod.snd res)
      bM (by rw [one]; exact BitVec.toNat_one (by
        by_contra h
        have hw : w=0 := by omega
        simp [hw] at nFit kFit)) fit
  let d := run Q ω m 3
  change d.written=m.written∪regCells encodeCounterResultOps at wD
  have dMem : d.mem=regEval encodeCounterResultOps m.mem := (reg_circuit Q ω _ m enc).2.1
  have lD' : d.pc=entry+21 := lD.trans (congrArg (·+3) lM')
  have full : run Q ω c (6+loop+3)=d := by rw [run_add,run_add]
  have charge : d.written⊆c.written∪counterCarryCells := by
    rw [wD]
    have mid : m.written⊆(c.written∪regCells decodeCounterPairOps)∪{6,7,8,9,10} := by
      have writes := wM loop le_rfl
      rwa [wP] at writes
    simpa [counterCarryCells,Finset.union_assoc] using
      Finset.union_subset_union mid (Finset.Subset.refl _)
  refine ⟨6+loop+3,?_⟩
  dsimp only
  rw [full]
  refine ⟨lD',digit,iD.trans (iM.trans iP),oD.trans (oM.trans oP),rD.trans (rM.trans rP),?_,?_⟩
  · intro i outside
    simp only [counterCarryCells,Finset.mem_union,not_or] at outside
    rw [dMem,lemma92PackedCounterCarry_reg_eval_frame _ _ _ outside.2,fM _ outside.1.2,pMem,lemma92PackedCounterCarry_reg_eval_frame _ _ _ outside.1.1]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rwa [full]

end ExactPatternStream.CounterProof
end

/- Stage.OccupiedCounterSlotRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92OccupiedCounterSlotRAM_carry_cells_below : counterCarryCells⊆Finset.range 28 := by decide
private theorem lemma92OccupiedCounterSlotRAM_clear_cells_below : regCells clearCarryOps⊆Finset.range 28 := by decide

theorem inline_occupied_counter_slot {Q : Program} {w entry : ℕ}
    (code : CounterCarryAt Q entry)
    (prepare : ∀ j < clearCarryOps.length,Q[entry+21+j]?=clearCarryOps[j]?.map Assignment.instr)
    (store : ∀ j < 26,Q[entry+27+j]?=putFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (k n left right base offset width : ℕ)
    (hl : 0 < left) (hr : 0 < right)
    (a : (c.mem 20).toNat=left) (b : (c.mem 21).toNat=right)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 8).toNat=1)
    (precision : (c.mem 5).toNat=k) (kFit : k+1 < 2^w) (nFit : n < 2^w)
    (sum : val (decodeDigit k left)+val (decodeDigit k right) ≤ n)
    (fit : let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      1+(z.1+2^(k+1)*z.2) < 2^w)
    (hw : 0 < w) (hq : width ≤ w) (offsetAt : (c.mem 24).toNat=offset)
    (wordAt : (c.mem 25).toNat=w) (baseAt : (c.mem 26).toNat=base)
    (widthAt : (c.mem 27).toNat=width)
    (safe : 28 ≤ base) (cap : base+offset/w+1 < 2^w) :
    ∃ t,let d := run Q ω c t
      let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      d.pc=entry+53 ∧ (d.mem 21).toNat=1+(z.1+2^(k+1)*z.2) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j,readBit d.mem base j=if offset ≤ j ∧ j < (offset+width) then false else readBit c.mem base j) ∧
      (∀ i∉occupiedSlotCells base offset w,d.mem i=c.mem i) ∧
      ∀ s ≤ t,(run Q ω c s).written⊆c.written∪occupiedSlotCells base offset w := by
  obtain ⟨t,loc,digit,inp,out,cur,frame,charges⟩ :=
    inline_counter_carry code ω c pc k n left right hl hr a b radix unit precision kFit nFit sum fit
  let x := run Q ω c t
  change (∀ i∉counterCarryCells,x.mem i=c.mem i) at frame
  have prep : ∀ j < clearCarryOps.length,Q[x.pc+j]?=clearCarryOps[j]?.map Assignment.instr :=
    loc.symm ▸ prepare
  obtain ⟨locY,memY,inpY,outY,curY,chargesY⟩ := reg_circuit Q ω clearCarryOps x prep
  let y := run Q ω x 6
  change y.mem=regEval clearCarryOps x.mem at memY
  change y.written=x.written∪regCells clearCarryOps at chargesY
  have yLoc : y.pc=entry+27 := locY.trans (congrArg (·+6) loc)
  have yOffset : (y.mem 1).toNat=offset := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 24 (by decide)] using offsetAt
  have yWord : (y.mem 2).toNat=w := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 25 (by decide)] using wordAt
  have yBase : (y.mem 3).toNat=base := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 26 (by decide)] using baseAt
  have yWidth : (y.mem 4).toNat=width := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 27 (by decide)] using widthAt
  have yDigit : y.mem 21=x.mem 15 := by
    rw [memY]
    simp [clearCarryOps,regEval,Assignment.apply,RegOp.eval]
  have yValue : y.mem 15=0 := by
    rw [memY]
    simp [clearCarryOps,regEval,Assignment.apply,RegOp.eval]
  have yKeep (i : ℕ) (away : i∉regCells clearCarryOps) : y.mem i=x.mem i := by
    have outside : i≠1 ∧ i≠2 ∧ i≠3 ∧ i≠4 ∧ i≠15 ∧ i≠21 := by
      simpa [regCells,clearCarryOps,and_assoc,and_left_comm,and_comm] using away
    obtain ⟨h1,h2,h3,h4,h15,h21⟩ := outside
    rw [memY]
    simp [clearCarryOps,regEval,Assignment.apply,Function.update_of_ne,h1,h2,h3,h4,h15,h21]
  have original (j : ℕ) : readBit y.mem base j=readBit c.mem base j := by
    unfold readBit
    have hi : base+j/w∉Finset.range 28 := fun h=>
      (Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _))) (Finset.mem_range.mp h)
    rw [yKeep _ (fun h=> hi (lemma92OccupiedCounterSlotRAM_clear_cells_below h)),frame _ (fun h=> hi (lemma92OccupiedCounterSlotRAM_carry_cells_below h))]
  obtain ⟨locD,inpD,outD,curD,bits,keepD,chargesD⟩ :=
    inline_packed_field_store (base:=base) (i:=offset) (q:=width) store ω y yLoc hw hq yOffset yWord yBase yWidth (by omega) cap
  let d := run Q ω y 26
  have hLow : 21 < base+offset/w := (by decide : 21 < 28).trans_le (safe.trans (Nat.le_add_right _ _))
  have hHigh : 21 < base+offset/w+1 := hLow.trans_le (Nat.le_succ _)
  have carryD : d.mem 21=y.mem 21 :=
    keepD 21 (by simp [putFieldCells,hLow.ne,hHigh.ne])
  have full : run Q ω c (t+6+26)=d := by rw [run_add,run_add]
  have footprint : d.written⊆c.written∪occupiedSlotCells base offset w := by
    have up := chargesD 26 le_rfl
    rw [chargesY] at up
    have upX := charges t le_rfl
    simpa only [occupiedSlotCells,Finset.union_assoc] using
      up.trans (Finset.union_subset_union (Finset.union_subset_union upX (Finset.Subset.refl _))
        (Finset.Subset.refl _))
  refine ⟨t+6+26,?_⟩
  dsimp only
  rw [full]
  refine ⟨locD,by rw [carryD,yDigit]; exact digit,inpD.trans (inpY.trans inp),
    outD.trans (outY.trans out),curD.trans (curY.trans cur),?_,?_,?_⟩
  · intro j
    rw [bits,yValue,original]
    split <;> simp
  · intro i away
    simp only [occupiedSlotCells,Finset.mem_union,not_or] at away
    rw [keepD _ away.2,yKeep _ away.1.2,frame _ away.1.1]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rwa [full]

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotReadRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem inline_load_counter_slot {Q : Program} {w entry vacant base off width digit : ℕ}
    (load : ∀ j < 16,Q[entry+j]?=getFieldCode[j]?)
    (test : ∀ j < 5,Q[entry+16+j]?=(slotDispatchCode vacant)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (digit::rest))
    (fit : digit < 2^width) (sign : width+1 ≤ w)
    (offsetAt : (c.mem 1).toNat=off) (wordAt : (c.mem 2).toNat=w)
    (baseAt : (c.mem 3).toNat=base) (widthAt : (c.mem 4).toNat=width)
    (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w) :
    let d := run Q ω c 21
    d.pc=(if digit=0 then vacant else entry+21) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 20).toNat=digit ∧ d.mem 5=c.mem 28 ∧ d.mem 8=1 ∧
    (∀ i∉loadSlotCells,d.mem i=c.mem i) ∧
    ∀ s ≤ 21,(run Q ω c s).written⊆c.written∪loadSlotCells := by
  let a := run Q ω c 16
  have hw : 0 < w := by omega
  obtain ⟨locA,inpA,outA,curA,bits,keepA,writeA⟩ :=
    inline_packed_field_read (base:=base) (i:=off) (q:=width) load ω c loc hw (by omega)
      offsetAt wordAt baseAt widthAt (by omega) cap
  have hasDigit : a.mem 7=BitVec.ofNat w digit := slot_read_exact rest image fit _ bits
  have fullFit : digit < 2^w := fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have natDigit : (a.mem 7).toNat=digit := by rw [hasDigit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fullFit]
  have lower : 2*(a.mem 7).toNat < 2^w := by
    rw [natDigit]
    exact slot_signed_bound fit sign
  obtain ⟨locB,inpB,outB,curB,valB,precB,oneB,keepB,writeB⟩ := inline_slot_dispatch test ω a locA hw lower
  let b := run Q ω a 5
  have isVacant : a.mem 7=0 ↔ digit=0 := by
    exact (BitVec.toNat_eq (x:=a.mem 7) (y:=0)).trans (by
      change (a.mem 7).toNat=0 ↔ digit=0
      rw [natDigit])
  have final : run Q ω c 21=b := by
    change run Q ω c (16+5)=b
    rw [run_add]
  dsimp only
  rw [final]
  refine ⟨by simpa only [isVacant] using locB,inpB.trans inpA,outB.trans outA,curB.trans curA,
    by rw [valB]; exact natDigit,precB.trans (keepA 28 (by decide)),oneB,?_,?_⟩
  · intro i outside
    have notA : i∉getFieldCells := fun h=> outside (Finset.mem_union_left _ h)
    have notB : i∉regCells slotDispatchOps := fun h=> outside (Finset.mem_union_right _ h)
    exact (keepB i notB).trans (keepA i notA)
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [final]
    exact (writeB 5 le_rfl).trans (by
      simpa [loadSlotCells,Finset.union_assoc] using
        Finset.union_subset_union (writeA 16 le_rfl) (Finset.Subset.refl _))

end ExactPatternStream.CounterProof
end

/- Stage.VacantCounterSlotRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem inline_vacant_counter_slot {Q : Program} {w entry base offset width : ℕ}
    (copy : Q[entry]?=some (.bor 15 21 21))
    (store : ∀ j < 26,Q[entry+1+j]?=putFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (hw : 0 < w) (hq : width ≤ w) (offsetAt : (c.mem 1).toNat=offset)
    (wordAt : (c.mem 2).toNat=w) (baseAt : (c.mem 3).toNat=base)
    (widthAt : (c.mem 4).toNat=width) (safe : 28 ≤ base) (cap : base+offset/w+1 < 2^w) :
    let d := run Q ω c 27
    d.pc=entry+27 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,readBit d.mem base j =
      if offset ≤ j ∧ j < (offset+width) then (c.mem 21).getLsbD (j-offset) else readBit c.mem base j) ∧
    (∀ i∉putFieldCells base offset w,d.mem i=c.mem i) ∧
    ∀ s ≤ 27,(run Q ω c s).written⊆c.written∪putFieldCells base offset w := by
  let a := c.assign 15 (c.mem 21)
  have firstInstr : step Q ω c=a := by simp [step,loc,copy,a]
  have aLoc : a.pc=entry+1 := by simp [a,Config.assign,loc]
  have live (i : ℕ) (away : i≠15) : a.mem i=c.mem i := Function.update_of_ne away _ _
  have heap (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
    unfold readBit
    have ge : 28 ≤ base+j/w := safe.trans (Nat.le_add_right _ _)
    rw [live _ ((show 15 < 28 by decide).trans_le ge).ne.symm]
  obtain ⟨dLoc,inp,out,cur,bits,keep,charge⟩ :=
    inline_packed_field_store store ω a aLoc hw hq
      (by rwa [live 1 (by decide)]) (by rwa [live 2 (by decide)]) (by rwa [live 3 (by decide)])
      (by rwa [live 4 (by decide)]) (by omega) cap
  have allSteps : run Q ω c 27=run Q ω a 26 := by
    change run Q ω c (26+1)=run Q ω a 26
    rw [run_succ_first,firstInstr]
  dsimp only
  rw [allSteps]
  refine ⟨dLoc,inp,out,cur,?_,?_,?_⟩
  · intro j
    rw [bits,heap]
    rfl
  · intro i outside
    have i15 : i≠15 := by
      intro eqn
      subst i
      exact outside (Finset.mem_union_left _ (Finset.mem_range.mpr (by decide)))
    exact (keep i outside).trans (live i i15)
  · intro s hs
    have writes : a.written∪putFieldCells base offset w=c.written∪putFieldCells base offset w := by
      change insert 15 c.written∪putFieldCells base offset w=_
      have mem : 15∈putFieldCells base offset w := Finset.mem_union_left _ (Finset.mem_range.mpr (by decide))
      rw [Finset.insert_union,Finset.insert_eq_of_mem (Finset.mem_union_right _ mem)]
    apply (run_written_mono Q ω c hs).trans
    rw [allSteps,←writes]
    exact charge 26 le_rfl

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackCode -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof

private theorem lemma92CounterStackCode_flattened_fetch (parts : List Program) (i j : ℕ)
    (hi : i < parts.length) (hj : j < (parts[i]'hi).length) :
    parts.flatten[(parts.take i).flatten.length+j]?=(parts[i]'hi)[j]? := by
  induction parts generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      have eq : (p++ps.flatten)[j]?=p[j]? := List.getElem?_append_left hj
      simpa using eq
    | succ i =>
      have small : i < ps.length := by simpa using hi
      change (p++ps.flatten)[(p++(ps.take i).flatten).length+j]?=(ps[i]'small)[j]?
      rw [List.length_append,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih i small hj

private theorem lemma92CounterStackCode_stack_site {Q : Program} {entry ret : ℕ} (code : CounterStackAt Q entry ret)
    (i : ℕ) (hi : i < (counterStackParts entry ret).length) (j : ℕ)
    (hj : j < ((counterStackParts entry ret)[i]'hi).length) :
    Q[entry+((counterStackParts entry ret).take i).flatten.length+j]?=
      ((counterStackParts entry ret)[i]'hi)[j]? := by
  let p := counterStackParts entry ret
  have bound : (p.take i).flatten.length+j < p.flatten.length := by
    by_contra! bad
    have miss := List.getElem?_eq_none bad
    rw [lemma92CounterStackCode_flattened_fetch p i j hi hj] at miss
    rw [List.getElem?_eq_getElem hj] at miss
    cases miss
  rw [Nat.add_assoc,code _ bound]
  exact lemma92CounterStackCode_flattened_fetch p i j hi hj

theorem counter_stack_sites {Q : Program} {entry ret : ℕ} (code : CounterStackAt Q entry ret) :
    CounterStackSites Q entry ret := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 0 (by change 0 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 1 (by change 1 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 2 (by change 2 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 3 (by change 3 < 9; decide) j hj
  · intro j hj
    have h := lemma92CounterStackCode_stack_site code 4 (by change 4 < 9; decide) j (by simpa [counterStackParts] using hj)
    change Q[entry+45+j]?=(clearCarryOps.map Assignment.instr)[j]? at h
    rw [List.getElem?_map] at h
    exact h
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 5 (by change 5 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 6 (by change 6 < 9; decide) j hj
  · exact lemma92CounterStackCode_stack_site code 7 (by change 7 < 9; decide) 0 (by change 0 < 27; decide)
  · intro j hj
    have h := lemma92CounterStackCode_stack_site code 7 (by change 7 < 9; decide) (1+j) (by change 1+j < 27; omega)
    rw [show entry+86+j=entry+85+(1+j) by omega]
    change Q[entry+85+(1+j)]?=([.bor 15 21 21]++putFieldCode)[1+j]? at h
    rw [h,List.getElem?_append_right (by change 1 ≤ 1+j; omega)]
    change putFieldCode[1+j-1]?=putFieldCode[j]?
    rw [Nat.add_sub_cancel_left]
  · exact lemma92CounterStackCode_stack_site code 8 (by change 8 < 9; decide) 0 (by change 0 < 1; decide)

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotBudget -/
section
namespace ExactPatternStream.CounterProof

theorem empty_slot_weight (k : ℕ) : slotWeight k 0=0 := by
  simp [slotWeight,decodeDigit,val]

private theorem lemma92CounterSlotBudget_digit_of_pair {k N : ℕ} {z : ℕ×ℕ} (legal : IsCounter k z) (bound : val z ≤ N) :
    cellDigit (pack k N z)=1+(z.1+2^(k+1)*z.2) := by
  have eqn := unpack_pack (N:=N) legal bound
  change (↑(pack k N z).1,↑(pack k N z).2)=z at eqn
  exact congrArg (fun a : ℕ×ℕ => 1+(a.1+2^(k+1)*a.2)) eqn

theorem merge_digit_layout (k N left right : ℕ) (bound : slotWeight k left+slotWeight k right ≤ N) :
    let z := roundK k (slotWeight k left+slotWeight k right)
    mergeDigit k N left right=1+(z.1+2^(k+1)*z.2) := by
  let x := slotWeight k left+slotWeight k right
  exact lemma92CounterSlotBudget_digit_of_pair (round_spec k x).1 ((round_spec k x).2.1.trans bound)

theorem merge_digit_valid (k N left right : ℕ) (bound : slotWeight k left+slotWeight k right ≤ N) :
    0 < mergeDigit k N left right ∧ mergeDigit k N left right < 2^slotBits k N ∧
      IsCounter k (decodeDigit k (mergeDigit k N left right)) ∧
      slotWeight k (mergeDigit k N left right) ≤ slotWeight k left+slotWeight k right := by
  let x := slotWeight k left+slotWeight k right
  let z := roundK k x
  have rounded := round_spec k x
  have decoded : decodeDigit k (mergeDigit k N left right)=z :=
    (decode_cell (pack k N z)).trans (unpack_pack rounded.1 (rounded.2.1.trans bound))
  refine ⟨by simp [mergeDigit,cellDigit],digit_bounded _,?_,?_⟩
  · rw [decoded]
    exact rounded.1
  · unfold slotWeight
    exact (congrArg val decoded).le.trans rounded.2.1

theorem slot_carry_budget (k N left carry : ℕ) (rest : List ℕ) (R : ℕ)
    (budget : slotMass k (left::rest)+R+slotWeight k carry ≤ N) :
    let next := mergeDigit k N left carry
    slotWeight k left+slotWeight k carry ≤ N ∧
      slotMass k rest+R+slotWeight k next ≤ N ∧
      0 < next ∧ next < 2^slotBits k N := by
  simp only [slotMass,List.map_cons,List.sum_cons] at budget
  have sum : slotWeight k left+slotWeight k carry ≤ N := by omega
  have next := merge_digit_valid k N left carry sum
  exact ⟨sum,by unfold slotMass; omega,next.1,next.2.1⟩

theorem push_slots_budget (k N : ℕ) (xs : List ℕ) (root carry : ℕ)
    (budget : slotMass k xs+slotWeight k root+slotWeight k carry ≤ N) :
    let out := pushSlots k N xs root carry
    out.1.length=xs.length ∧ slotMass k out.1+slotWeight k out.2≤
      slotMass k xs+slotWeight k root+slotWeight k carry := by
  induction xs generalizing carry with
  | nil => simp [pushSlots,slotMass]
  | cons left rest ih =>
    by_cases vacant : left=0
    · subst left
      simp [pushSlots,slotMass,empty_slot_weight] <;> omega
    · have h := slot_carry_budget k N left carry rest (slotWeight k root) budget
      let next := mergeDigit k N left carry
      obtain ⟨length,weight⟩ := ih next h.2.1
      have shrinks : slotWeight k next ≤ slotWeight k left+slotWeight k carry :=
        (merge_digit_valid k N left carry h.1).2.2.2
      simp only [pushSlots,if_neg vacant,List.length_cons]
      refine ⟨congrArg (·+1) length,?_⟩
      dsimp only [next] at weight shrinks
      simp only [slotMass,List.map_cons,List.sum_cons,empty_slot_weight,zero_add] at weight ⊢
      omega

end ExactPatternStream.CounterProof
end

/- Stage.StackPushPrologue -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_push_prologue {Q : Program} {w k base off width remain carry incoming origin depth : ℕ}
    (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ j < 7, Q[c.pc+j]?=(stackPushOps incoming origin depth)[j]?.map Assignment.instr)
    (arg0 : 30 ≤ incoming) (arg1 : 30 ≤ origin) (arg2 : 30 ≤ depth) (safe : 30 ≤ base)
    (value : (c.mem incoming).toNat=carry) (start : (c.mem origin).toNat=off)
    (count : (c.mem depth).toNat=remain) (radix : (c.mem 23).toNat=2^(k+1))
    (ww : (c.mem 25).toNat=w) (heap : (c.mem 26).toNat=base)
    (bits : (c.mem 27).toNat=width) (prec : (c.mem 28).toNat=k) :
    let d := run Q ω c 7
    d.pc=c.pc+7 ∧ StackRegs w k base off width remain carry d ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j, readBit d.mem base j=readBit c.mem base j) ∧
    (∀ i, 30 ≤ i → d.mem i=c.mem i) ∧
    d.written = c.written ∪ {21,24,29,1,2,3,4} := by
  let ops := stackPushOps incoming origin depth
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω ops c code
  let d := run Q ω c 7
  change d.mem=regEval ops c.mem at mem
  have orig_ne : origin ≠ 21 := by omega
  have depth_ne_21 : depth ≠ 21 := by omega
  have depth_ne_24 : depth ≠ 24 := by omega
  have permanent (i : ℕ) (lo : 30 ≤ i) : d.mem i=c.mem i := by
    rw [mem]
    simp [ops,stackPushOps,regEval,Assignment.apply,Function.update_of_ne,show i≠1 by omega,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠21 by omega,
      show i≠24 by omega,show i≠29 by omega]
  have regs : StackRegs w k base off width remain carry d := by
    constructor <;> rw [mem] <;>
      simp [ops,stackPushOps,regEval,Assignment.apply,RegOp.eval,orig_ne,
        depth_ne_21,depth_ne_24,value,start,count,radix,ww,heap,bits,prec]
  refine ⟨pc,regs,inp,out,coin,?_,permanent,?_⟩
  · intro j
    unfold readBit
    exact congrArg (fun v : BitVec w => v.getLsbD (j%w)) (permanent _ (safe.trans (Nat.le_add_right _ _)))
  · exact writes.trans (congrArg (c.written ∪ ·) (show regCells ops={21,24,29,1,2,3,4} by
      change ([21,24,29,1,2,3,4] : List ℕ).toFinset=_
      decide))

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingControl -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_pad_test {Q : Program} {w entry done n : ℕ}
    (code : ∀ j < 4,Q[entry+j]?=(stackPadTest done)[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (hw : 0 < w)
    (num : (c.mem 34).toNat=n) (bound : 2*n < 2^w) :
    let d := run Q ω c (if n=0 then 3 else 4)
    d.pc=(if n=0 then done else entry+4) ∧
    (d.mem 32).toNat=1 ∧ (d.mem 34).toNat=n-1 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i∉({32,34,35}:Finset ℕ),d.mem i=c.mem i) ∧
    d.written ⊆ c.written∪{32,34,35} := by
  let a := c.assign 32 1
  let b := a.assign 35 (c.mem 34-1)
  have e0 : step Q ω c=a := by
    have h : Q[entry]?=some (.one 32) := code 0 (by decide)
    rw [step,pc,h]
  have pcA : a.pc=entry+1 := by simp [a,Config.assign,pc]
  have e1 : step Q ω a=b := by
    have h : Q[entry+1]?=some (.sub 35 34 32) := code 1 (by decide)
    rw [step,pcA,h]
    rfl
  have pcB : b.pc=entry+2 := by simp [b,Config.assign,pcA]
  have guard : (b.mem 35).msb=decide (n=0) := by
    have h := header_zero_test hw (c.mem 34) (by rwa [num])
    simpa only [b,Config.assign,Function.update_self,num] using h
  have run2 : run Q ω c 2=b := by
    change run Q ω c (0+1+1)=b
    rw [run_succ,run_succ,run_zero,e0,e1]
  have test := code 2 (by decide)
  change Q[entry+2]?=some (.bltz 35 done) at test
  have finish (d : Config w) (mem : ∀ i∉({32,34,35}:Finset ℕ), d.mem i=c.mem i)
      (writes : d.written ⊆ c.written∪{32,34,35}) :
      (∀ i∉({32,34,35}:Finset ℕ), d.mem i=c.mem i) ∧ d.written⊆c.written∪{32,34,35} :=
    ⟨mem,writes⟩
  by_cases zero : n=0
  · have ran : run Q ω c 3={b with pc:=done} := by
      change run Q ω c (2+1)=_
      rw [run_succ,run2,step,pcB,test]
      simp [guard,zero]
    simp only [if_pos zero,ran]
    refine ⟨by trivial,BitVec.toNat_one hw,?_,rfl,rfl,rfl,?_⟩
    · change (c.mem 34).toNat=n-1
      simpa only [zero,Nat.zero_sub] using num
    apply finish
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [a,b,Config.assign,Function.update_of_ne,hi.1,hi.2.2]
    · change insert 35 (insert 32 c.written) ⊆ _
      simp [Finset.insert_subset_iff]
      exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
  · let u : Config w := {b with pc:=entry+3}
    have ran : run Q ω c 3=u := by
      change run Q ω c (2+1)=_
      rw [run_succ,run2,step,pcB,test]
      simp [guard,zero,u,pcB]
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    have sub : (c.mem 34-1).toNat=n-1 := by
      have le : (1:BitVec w) ≤ c.mem 34 := by
        rw [BitVec.le_def,one,num]
        omega
      rw [BitVec.toNat_sub_of_le le,one,num]
    have e3 : step Q ω u=u.assign 34 (c.mem 34-1) := by
      have h : Q[entry+3]?=some (.bor 34 35 35) := code 3 (by decide)
      rw [step,show u.pc=entry+3 from rfl,h]
      simp [u,b,Config.assign]
    have final : run Q ω c 4=u.assign 34 (c.mem 34-1) := by
      change run Q ω c (3+1)=_
      rw [run_succ,ran,e3]
    simp only [if_neg zero,final]
    refine ⟨rfl,BitVec.toNat_one hw,sub,rfl,rfl,rfl,?_⟩
    apply finish
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [u,b,a,Config.assign,Function.update_of_ne,hi.1,hi.2.1,hi.2.2]
    · change insert 34 (insert 35 (insert 32 c.written)) ⊆ _
      simp [Finset.insert_subset_iff]
      exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))

end ExactPatternStream.CounterProof
end

/- Stage.HashReaderWords -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream DynBrooks MachineProof ImplementationProof

theorem parser_word_step {Q : Type} (w : ℕ) (emit : Q→ℕ→Q) (xs : BitBuffer w) (q : Q) (a : Bool) :
    let st := blockStep w (fun s ys => emit s (bitsVal ys)) (xs,q) a
    (bufferWords st.1,st.2)=parserWordStep w emit (bufferWords xs,q) a := by
  by_cases h : xs.val.length+1< w <;> simp [blockStep,bufferWords,parserWordStep,h,emptyBuf,bitsVal,bitStep]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderNumeric -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem coordinate_val {p : ℕ} [NeZero p] (x α a : ZMod p) :
    coordinate p x.val α.val a.val=(a+α*x).val := by
  rw [show a+α*x=x*α+a by ring,ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod]
  rfl

theorem push_words_correct {p : ℕ} [Fact p.Prime] (s : List (ZMod p×ZMod p))
    (st : RoundState (ZMod p) (ZMod p×ZMod p) s.length) (x : ZMod p) :
    pushWords p s.length (encodeWords s st) x.val=encodeWords s (roundStep lemma92HashReaderNumeric_put s st x) := by
  induction s generalizing x with
  | nil => rfl
  | cons seed rest ih =>
    rcases st with ⟨f,tail⟩
    rcases f with _ | ⟨a,_|b⟩
    · rfl
    · rfl
    · simp only [encodeWords,lemma92HashReaderNumeric_frame,List.length_cons,pushWords,stageStep,roundStep,
        Nat.reduceEqDiff,if_false,coordinate_val,ih,Prod.mk.eta]

theorem flush_words_correct {p : ℕ} [Fact p.Prime] (s : List (ZMod p×ZMod p))
    (st : RoundState (ZMod p) (ZMod p×ZMod p) s.length) :
    flushWords p s.length (encodeWords s st)=
      ((roundOut lemma92HashReaderNumeric_put s st).1.val,(roundOut lemma92HashReaderNumeric_put s st).2.val) := by
  induction s with
  | nil => rfl
  | cons seed rest ih =>
    rcases st with ⟨f,tail⟩
    rcases f with _ | ⟨a,_|b⟩
    all_goals simp only [encodeWords,lemma92HashReaderNumeric_frame,List.length_cons,flushWords,Nat.reduceEqDiff,
      if_true,if_false,Prod.mk.eta,push_words_correct,ih,roundOut,finishStage,contents,List.foldl]

theorem init_words_correct {p : ℕ} [NeZero p] (s : List (ZMod p×ZMod p)) :
    initWords (s.map (fun z => (z.1.val,z.2.val))) =
      encodeWords s (roundInit (0,0) s.length) := by
  induction s with
  | nil => simp [initWords,encodeWords,roundInit]
  | cons seed rest ih =>
    simp only [List.map_cons,initWords,encodeWords,roundInit,List.length_cons,lemma92HashReaderNumeric_frame]
    rw [←ih]
    rfl

theorem projection_words_correct {p : ℕ} [Fact p.Prime] (s : List (ZMod p×ZMod p)) (xs : List (ZMod p)) :
    let out := (applyRounds s xs).foldl lemma92HashReaderNumeric_put (0,0)
    projectionWords p (s.map (fun z => (z.1.val,z.2.val))) (xs.map ZMod.val) = (out.1.val,out.2.val) := by
  have consume (ys : List (ZMod p)) (st : RoundState (ZMod p) (ZMod p×ZMod p) s.length) :
      (ys.map ZMod.val).foldl (pushWords p s.length) (encodeWords s st)=
        encodeWords s (ys.foldl (roundStep lemma92HashReaderNumeric_put s) st) := by
    induction ys generalizing st with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.foldl_cons,push_words_correct,ih]
  simp only [projectionWords,List.length_map,init_words_correct,consume,flush_words_correct,projection_stream]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderDispatch -/
section
namespace ExactPatternStream.HashProof

theorem push_words_length (p n : ℕ) (fs : List ProjectionFrame) (q : ℕ×ℕ) (x : ℕ) (hl : fs.length=n) :
    (pushWords p n (fs,q) x).1.length=n := by
  induction n generalizing fs q x with
  | zero => rfl
  | succ n ih =>
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      have ht : fs.length=n := Nat.succ.inj hl
      by_cases h0 : f.count=0
      · simp [pushWords,h0,ht]
      by_cases h1 : f.count=1
      · simp [pushWords,h0,h1,ht]
      let a := pushWords p n (fs,q) (coordinate p x f.alpha f.first)
      have ha : a.1.length=n := ih _ _ _ ht
      have hb := ih _ a.2 (coordinate p x f.beta f.second) ha
      simpa [pushWords,h0,h1,a,Prod.mk.eta] using congrArg Nat.succ hb

theorem dispatch_one (p n : ℕ) (fs pre : List ProjectionFrame) (q : ℕ×ℕ) (x : ℕ)
    (more : List (ℕ×ℕ)) (hlen : fs.length=n) :
    let initial : ProjectionDispatch := ⟨pre++fs,q,(pre.length,x)::more⟩
    let result := pushWords p n (fs,q) x
    ∃ t, (dispatch p)^[t] initial=⟨pre++result.1,result.2,more⟩ ∧
      ∀ u ≤ t, ((dispatch p)^[u] initial).jobs.length ≤ more.length+n+1 := by
  induction n generalizing fs pre q x more with
  | zero =>
    obtain rfl : fs=[] := List.length_eq_zero_iff.mp hlen
    refine ⟨1,by simp [dispatch,pushWords],?_⟩
    intro u hu
    interval_cases u <;> simp [dispatch]
  | succ n ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      have ht : fs.length=n := Nat.succ.inj hlen
      by_cases h0 : f.count=0
      · refine ⟨1,by simp [dispatch,pushWords,h0],?_⟩
        intro u hu
        interval_cases u <;> simp [dispatch,h0] <;> omega
      by_cases h1 : f.count=1
      · refine ⟨1,by simp [dispatch,pushWords,h0,h1],?_⟩
        intro u hu
        interval_cases u <;> simp [dispatch,h0,h1] <;> omega
      let next := pre++[{f with count:=0,first:=0,second:=0}]
      let y := coordinate p x f.alpha f.first
      let z := coordinate p x f.beta f.second
      let m := (next.length,z)::more
      let a := pushWords p n (fs,q) y
      let b := pushWords p n a z
      have ha : a.1.length=n := push_words_length p n fs q y ht
      obtain ⟨t1,e1,b1⟩:=ih fs next q y m ht
      obtain ⟨t2,e2,b2⟩:=ih a.1 next a.2 z more ha
      let start : ProjectionDispatch:=⟨pre++f::fs,q,(pre.length,x)::more⟩
      let child : ProjectionDispatch:=⟨next++fs,q,(next.length,y)::m⟩
      let sibling : ProjectionDispatch:=⟨next++a.1,a.2,(next.length,z)::more⟩
      have first : dispatch p start=child := by simp [start,dispatch,child,next,h0,h1,m,y,z]
      have left : (dispatch p)^[t1] child=sibling := e1
      have right : (dispatch p)^[t2] sibling=⟨next++b.1,b.2,more⟩ := by simpa [sibling,b] using e2
      have split (v : ℕ) : (dispatch p)^[v+(t1+1)] start=(dispatch p)^[v] sibling := by
        rw [Function.iterate_add_apply,Function.iterate_succ_apply,first,left]
      refine ⟨t2+(t1+1),?_,?_⟩
      · change (dispatch p)^[t2+(t1+1)] start=_
        rw [split,right]
        simp [pushWords,h0,h1,b,a,next,y,z]
      · intro u hu
        change ((dispatch p)^[u] start).jobs.length≤ _
        cases u with
        | zero => simp [start]
        | succ v =>
          by_cases hv : v ≤ t1
          · rw [Function.iterate_succ_apply,first]
            have H:=b1 v hv
            change ((dispatch p)^[v] child).jobs.length ≤ m.length+n+1 at H
            simp only [m,List.length_cons] at H
            omega
          · have he : v+1=(v-t1)+(t1+1) := by omega
            rw [he,split]
            have H:=b2 (v-t1) (by omega)
            change ((dispatch p)^[v-t1] sibling).jobs.length ≤ more.length+n+1 at H
            omega

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameJobDriver -/
section
namespace ExactPatternStream.HashProof

theorem projection_frame_lane_values_le {p cap : Nat} (pos : 0< p) (le : p≤ cap) :
    LaneValues cap (projectionFrameLane p) := by
  rintro ⟨frames,out⟩ i x y z hx emitted
  simp only [projectionFrameLane] at emitted
  cases h : frames.drop i with
  | nil => simp [h] at emitted
  | cons frame tail =>
    by_cases first : frame.count=0
    · simp [h,frameAction,first] at emitted
    by_cases second : frame.count=1
    · simp [h,frameAction,first,second] at emitted
    simp [h,frameAction,first,second] at emitted
    obtain ⟨ey,ez⟩:=emitted
    rw [←ey,←ez]
    exact ⟨Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le,Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le⟩

theorem projection_frame_lane_length (p : Nat) (s : ProjectionWords) (i x : Nat) :
    (projectionFrameLane p s i x).1.1.length=s.1.length := by
  unfold projectionFrameLane
  split
  · rfl
  · rename_i f tail drop
    have whole := congrArg List.length (List.take_append_drop i s.1)
    rw [drop] at whole
    simpa only [List.length_append,List.length_cons] using whole

theorem projection_frame_job_step (p d : Nat) (s : ProjectionJobs ProjectionWords)
    (length : s.state.1.length=d) :
    frameDispatchOf (projectionJobStep d (projectionFrameLane p) s)=dispatch p (frameDispatchOf s) := by
  rcases s with ⟨⟨frames,out⟩,_|⟨⟨i,x⟩,more⟩⟩
  · rfl
  change frames.length=d at length
  cases drop : frames.drop i with
  | nil => simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop]
  | cons f tail =>
    have remaining := congrArg List.length drop
    simp only [List.length_drop,List.length_cons] at remaining
    have internal : i< d := by omega
    by_cases first : f.count=0
    · simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop,frameAction,first]
    by_cases second : f.count=1
    · simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop,frameAction,first,second]
    · simp [projectionJobStep,projectionFrameLane,frameDispatchOf,dispatch,drop,frameAction,first,second,internal]

private theorem lemma92ProjectionFrameJobDriver_projection_frame_job_step_length (p d : Nat) (s : ProjectionJobs ProjectionWords) :
    (projectionJobStep d (projectionFrameLane p) s).state.1.length=s.state.1.length := by
  rcases s with ⟨state,_|⟨⟨i,x⟩,more⟩⟩
  · rfl
  have len:=projection_frame_lane_length p state i x
  rcases action : projectionFrameLane p state i x with ⟨next,_|⟨y,z⟩⟩ <;>
    simpa only [projectionJobStep,action] using len

theorem projection_frame_job_run (p d t : Nat) (s : ProjectionJobs ProjectionWords)
    (length : s.state.1.length=d) :
    frameDispatchOf (projectionJobRun d (projectionFrameLane p) t s)=(dispatch p)^[t] (frameDispatchOf s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [projectionJobRun, Function.iterate_succ_apply,
      ih _ ((lemma92ProjectionFrameJobDriver_projection_frame_job_step_length p d s).trans length), projection_frame_job_step p d s length]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLanePush -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionLanePush_finished_dispatch (p : Nat) (s : ProjectionDispatch) (ready : s.jobs=[]) (t : Nat) :
    (dispatch p)^[t] s=s := by
  have fixed : dispatch p s=s := by simp [dispatch,ready]
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,fixed,ih]

private theorem lemma92ProjectionLanePush_finish_unique (p : Nat) (s : ProjectionDispatch) (t u : Nat)
    (atT : ((dispatch p)^[t] s).jobs=[]) (atU : ((dispatch p)^[u] s).jobs=[]) :
    (dispatch p)^[t] s=(dispatch p)^[u] s := by
  calc
    _ = (dispatch p)^[u] ((dispatch p)^[t] s) := (lemma92ProjectionLanePush_finished_dispatch p _ atT u).symm
    _ = (dispatch p)^[t] ((dispatch p)^[u] s) := by
      rw [← Function.iterate_add_apply,Nat.add_comm u t,Function.iterate_add_apply]
    _ = _ := lemma92ProjectionLanePush_finished_dispatch p _ atU t

theorem projection_slot_push (p : Nat) (st : ProjectionWords) (x : Nat) (pos : 0 < p) :
    let d := st.1.length
    let initial : ProjectionJobs ProjectionWords := ⟨st,[(0,x)]⟩
    let result := projectionSlotRun d (projectionFrameLane p) (jobTicket d 0) (jobSlotsOf initial)
    result.state=pushWords p d st x ∧ ∀ i,result.slots i=[] := by
  intro d initial result
  let lane := projectionFrameLane p
  let fuel := jobTicket d 0
  let final := projectionJobRun d lane fuel initial
  let cap := max p (x+1)
  have safe : LaneValues cap lane := projection_frame_lane_values_le pos (Nat.le_max_left ..)
  have fit : x < cap := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
  have inv : JobInvariant d cap initial := by
    refine ⟨⟨Nat.zero_le _,True.intro⟩,?_,?_⟩
    · intro i
      by_cases h : i=0 <;> simp [initial,jobsAt,h]
    · intro z hz
      have eq : z=(0,x) := List.mem_singleton.mp hz
      simpa only [eq] using fit
  have bridge := (projection_driver_invariant d cap lane safe fuel initial inv).2
  have limit : projectionJobRank d initial.pending ≤ fuel := Nat.le_refl _
  have done : final.pending=[] := projection_driver_terminates d cap lane safe fuel initial inv limit
  let start := frameDispatchOf initial
  have sim : frameDispatchOf final=(dispatch p)^[fuel] start :=
    projection_frame_job_run p d fuel initial rfl
  let pushed := pushWords p d st x
  obtain ⟨t,drained,_⟩ := dispatch_one p d st.1 [] st.2 x [] rfl
  have target : (dispatch p)^[t] start=⟨pushed.1,pushed.2,[]⟩ := by
    simpa only [start,frameDispatchOf,initial,pushed,Prod.mk.eta,List.nil_append,List.length_nil] using drained
  have atFuel : ((dispatch p)^[fuel] start).jobs=[] := by rw [←sim]; exact done
  have atTime : ((dispatch p)^[t] start).jobs=[] := by rw [target]
  have eq := sim.trans ((lemma92ProjectionLanePush_finish_unique p start fuel t atFuel atTime).trans target)
  have state : final.state=pushed := Prod.ext (congrArg ProjectionDispatch.frames eq) (congrArg ProjectionDispatch.out eq)
  refine ⟨?_,projection_driver_single_ready d cap lane safe st x fit⟩
  change (projectionSlotRun d lane fuel (jobSlotsOf initial)).state=pushed
  rw [bridge]
  exact state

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

theorem decode_positive_counter {Q : Program} {w σ m i : ℕ} {x : Label}
    (ω : ℕ → BitVec w) (c : Config w) (legal : Coded σ m (i+1) x)
    (fit : levelBits σ m (i+1) ≤ w)
    (site : ∀ j < 6,Q[c.pc+j]?=positiveCounterOps[j]?.map Assignment.instr)
    (label : c.mem 37=packedLabelWord w σ m (i+1) x)
    (width : (c.mem 38).toNat=expBits σ m) (radix : (c.mem 23).toNat=2^(kCnt σ m+1)) :
    let d := run Q ω c 6
    d.pc=c.pc+6 ∧ (d.mem 10).toNat=(cntOf σ m x).1 ∧ (d.mem 11).toNat=(cntOf σ m x).2 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14,15,16}:Finset ℕ),d.mem j=c.mem j) ∧
    d.written=c.written∪{10,11,14,15,16} := by
  have bound : expBits σ m < w := by simp [levelBits,bCnt] at fit; omega
  have carry : 2^expBits σ m < 2^w := Nat.pow_lt_pow_right (by decide) bound
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω positiveCounterOps c site
  let d := run Q ω c 6
  change d.mem=regEval positiveCounterOps c.mem at mem
  obtain ⟨mant,expo⟩ := packed_positive_counter legal fit
  have one := BitVec.toNat_one (show 0< w by omega)
  refine ⟨pc,?_,?_,inp,out,coin,?_,?_⟩
  · change (d.mem 10).toNat=_
    rw [mem]
    simpa [positiveCounterOps,regEval,Assignment.apply,RegOp.eval,radix,width,label,one,
      Nat.shiftRight_eq_div_pow] using mant
  · change (d.mem 11).toNat=_
    rw [mem]
    simpa [positiveCounterOps,regEval,Assignment.apply,RegOp.eval,width,label,one,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt carry] using expo
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [positiveCounterOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    decide

end ExactPatternStream.MachineProof
end

/- Stage.ParentHashWord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

private theorem lemma92ParentHashWord_unsigned_nat_bits (q n : ℕ) :
    (BitVec.ofBoolListBE (natBits q n)).toNat=n%2^q := by
  have same : natBits q n=natBits q (n%2^q) := by
    unfold natBits
    apply List.map_congr_left
    intro j hj
    have low : j< q := List.mem_range.mp (List.mem_reverse.mp hj)
    simp [Nat.testBit_mod_two_pow,low]
  rw [same]
  exact decode_reversed_test_bits (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem short_child_hash {Q : Program} {w σ m i : ℕ} {x : Label}
    (ω : ℕ→BitVec w) (c : Config w) (pre : List Bool)
    (site : ∀ j<2,Q[c.pc+j]?=shortChildHashOps[j]?.map Assignment.instr)
    (legal : Coded σ m i x) (fit : pre.length+levelBits σ m i≤ w)
    (start : (c.mem 41).toNat=(BitVec.ofBoolListBE pre).toNat)
    (width : (c.mem 4).toNat=levelBits σ m i) (child : c.mem 37=packedLabelWord w σ m i x) :
    let d := run Q ω c 2
    d.pc=c.pc+2 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (pre++codeLabel σ m i x)).toNat ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,j≠41→d.mem j=c.mem j) ∧ d.written=c.written∪{41} := by
  let bits := codeLabel σ m i x
  have len : bits.length=levelBits σ m i := code_width legal
  have appended := label_append_value pre bits
  have lim := (BitVec.ofBoolListBE (pre++bits)).isLt.trans_le (Nat.pow_le_pow_right (by decide)
    (show (pre++bits).length≤ w by simp [len]; omega))
  rw [appended] at lim
  have digit : (c.mem 37).toNat=(BitVec.ofBoolListBE bits).toNat := by
    rw [child,packedLabelWord,BitVec.toNat_setWidth_of_le (len.trans_le (by omega))]
  have shift : (c.mem 41 <<< (c.mem 4).toNat).toNat=(BitVec.ofBoolListBE pre).toNat*2^bits.length := by
    rw [BitVec.toNat_shiftLeft,start,width,←len,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω shortChildHashOps c site
  let d := run Q ω c 2
  change d.mem=regEval shortChildHashOps c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,writes⟩
  · change (d.mem 41).toNat=_
    rw [mem]
    simpa [shortChildHashOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,shift,digit,
      Nat.mod_eq_of_lt lim] using appended.symm
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp [shortChildHashOps,regEval,Assignment.apply,Function.update_of_ne,hj]

theorem short_hash_word {Q : Program} {w L b : ℕ} (s : HSeed L b) (xs : List Bool)
    (len : xs.length=L) (short : L≤ b) (fit : b≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (site : ∀ j<1,Q[c.pc+j]?=shortHashEndOps[j]?.map Assignment.instr)
    (acc : (c.mem 41).toNat=(BitVec.ofBoolListBE xs).toNat) (pad : (c.mem 5).toNat=b-L) :
    let d := run Q ω c 1
    d.pc=c.pc+1 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b s xs)).toNat ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,j≠41→d.mem j=c.mem j) ∧ d.written=c.written∪{41} := by
  have width : (xs++List.replicate (b-L) false).length≤ w := by simp [len]; omega
  have bound := (BitVec.ofBoolListBE (xs++List.replicate (b-L) false)).isLt.trans_le
    (Nat.pow_le_pow_right (by decide) width)
  rw [label_append_value,label_zero_suffix,List.length_replicate,Nat.add_zero] at bound
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω shortHashEndOps c site
  let d := run Q ω c 1
  change d.mem=regEval shortHashEndOps c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,writes⟩
  · change (d.mem 41).toNat=_
    rw [mem,show hashEval L b s xs=xs++List.replicate (b-L) false by simp [hashEval,short],
      label_append_value,label_zero_suffix,List.length_replicate,Nat.add_zero]
    simp [shortHashEndOps,regEval,Assignment.apply,RegOp.eval,acc,pad,Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound]
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp [shortHashEndOps,regEval,Assignment.apply,Function.update_of_ne,hj]

theorem flushed_hash_word {Q : Program} {w b : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (xs : List Bool) (hb : 4≤ b) (fit : b≤ w) (u v : ℕ)
    (value : natBits (hashQ b) u++natBits (hashQ b) v++List.replicate (b-2*hashQ b) false=xs)
    (site : ∀ j<7,Q[c.pc+j]?=pairHashEndOps[j]?.map Assignment.instr)
    (first : (c.mem 7).toNat=u) (second : (c.mem 8).toNat=v)
    (width : (c.mem 4).toNat=hashQ b) (pad : (c.mem 5).toNat=b-2*hashQ b) :
    let d := run Q ω c 7
    d.pc=c.pc+7 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE xs).toNat ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14,16,41}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{10,11,14,16,41} := by
  let q := hashQ b
  let E := 2^q
  let r := b-2*q
  let lo := u%E
  let hi := v%E
  let pair := lo*E+hi
  have spec : (BitVec.ofBoolListBE xs).toNat=pair*2^r := by
    rw [←value,label_append_value,label_append_value,label_zero_suffix,List.length_replicate,
      lemma92ParentHashWord_unsigned_nat_bits,lemma92ParentHashWord_unsigned_nat_bits]
    simp [natBits,q,r,pair,E,lo,hi]
  have field : q< w := by dsimp [q,hashQ]; omega
  have eFit : E<2^w := Nat.pow_lt_pow_right (by decide) field
  have full : xs.length=b := by rw [←value]; simp [natBits,hashQ]; omega
  have bound : pair*2^r<2^w := by
    rw [←spec]
    exact (BitVec.ofBoolListBE xs).isLt.trans_le (Nat.pow_le_pow_right (by decide) (full.trans_le fit))
  have pairLe : pair≤ pair*2^r := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have lowLe : lo*E≤ pair := Nat.le_add_right .. 
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have pow : ((1:BitVec w) <<< (c.mem 4).toNat).toNat=E := by
    rw [BitVec.toNat_shiftLeft,one,width,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt eFit]
  let ew := (1:BitVec w) <<< (c.mem 4).toNat
  let a := (c.mem 7%ew) <<< (c.mem 4).toNat
  let vword := a+(c.mem 8%ew)
  have av : a.toNat=lo*E := by
    change ((c.mem 7%ew) <<< (c.mem 4).toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_umod,show ew.toNat=E from pow,first,width,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (show lo*E<2^w by omega)
  have pv : vword.toNat=pair := by
    change (a+(c.mem 8%ew)).toNat=_
    rw [BitVec.toNat_add,av,BitVec.toNat_umod,show ew.toNat=E from pow,second]
    exact Nat.mod_eq_of_lt (show pair<2^w by omega)
  have finalVal : (vword <<< (c.mem 5).toNat).toNat=(BitVec.ofBoolListBE xs).toNat := by
    rw [BitVec.toNat_shiftLeft,pv,pad,spec,Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound]
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω pairHashEndOps c site
  let d := run Q ω c 7
  change d.mem=regEval pairHashEndOps c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · change (d.mem 41).toNat=_
    rw [mem]
    simpa [pairHashEndOps,regEval,Assignment.apply,RegOp.eval,vword,a,ew] using finalVal
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [pairHashEndOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    decide

end ExactPatternStream.HashProof
end

/- Stage.HashReaderExecutable -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem parser_word_fold {Q : Type} (w : ℕ) (emit : Q→ℕ→Q) (x : List Bool) (st : BitBuffer w×Q) :
    lemma92HashReaderExecutable_parserImage (x.foldl (blockStep w (fun q ys => emit q (bitsVal ys))) st) =
      x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage st) := by
  induction x generalizing st with
  | nil => rfl
  | cons a x ih =>
    rcases st with ⟨buf,q⟩
    simp only [List.foldl_cons,ih]
    rw [show lemma92HashReaderExecutable_parserImage (blockStep w (fun s ys => emit s (bitsVal ys)) (buf,q) a) =
        parserWordStep w emit (lemma92HashReaderExecutable_parserImage (buf,q)) a from parser_word_step w emit buf q a]

theorem bit_hash_words_correct (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    bitHashWords L b (hashPrime b) ((List.ofFn s).map (fun z => (z.1.val,z.2.val))) x=hashEval L b s x := by
  by_cases hL : L≤ b
  · simp [bitHashWords,hashEval,hL]
  by_cases hs : b≤3
  · simp [bitHashWords,hashEval,hL,hs]
  let p:=hashPrime b
  let seed:=List.ofFn s
  let ns:=seed.map (fun z => (z.1.val,z.2.val))
  let w:=hashQ b-1
  let emit := fun (st : ProjectionWords) (z : ℕ) => pushWords p seed.length st (z%p)
  let field := fun (st : ProjectionWords) (z : ZMod p) => pushWords p seed.length st z.val
  let pad:=List.replicate (hashBlocks L b*w-L) false
  let init:=(emptyBuf w,initWords ns)
  have caststep : (fun (q : ProjectionWords) (ys : List Bool) => field q (bitsVal ys)) =
      (fun q ys => emit q (bitsVal ys)) := by
    funext q ys
    simp [field,emit,ZMod.val_natCast]
  have parsed : (pad.foldl (parserWordStep w emit) (x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage init))).2=
      (hashPhi L b x).foldl field (initWords ns) := by
    rw [←List.foldl_append,←parser_word_fold]
    rw [←caststep,List.foldl_append]
    exact congrArg (fun st => (lemma92HashReaderExecutable_parserImage st).2) (phi_fold (by omega) x hx field (initWords ns))
  have hd := at_least_three_blocks (Nat.lt_of_not_ge hL) (show 4≤ b by omega)
  have sz : (applyRounds seed (hashPhi L b x)).length=2 := by
    rw [rounds_len,List.length_ofFn]
    simpa [hashRounds,hL,hs,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
  obtain ⟨u,v,hpair⟩:=List.length_eq_two.mp sz
  have ff : flushWords p seed.length ((hashPhi L b x).foldl field (initWords ns))=(u.val,v.val) := by
    have h := projection_words_correct seed (hashPhi L b x)
    rw [hpair] at h
    simp [projectionWords,field,p,ns,List.foldl_map] at h
    exact h.trans (by rfl)
  simp only [bitHashWords,hashEval,if_neg hL,if_neg hs,List.length_map]
  change natBits (hashQ b) (flushWords p seed.length
    (pad.foldl (parserWordStep w emit) (x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage init))).2).1 ++
    natBits (hashQ b) (flushWords p seed.length
    (pad.foldl (parserWordStep w emit) (x.foldl (parserWordStep w emit) (lemma92HashReaderExecutable_parserImage init))).2).2 ++ _ = hashPsi b (applyRounds seed (hashPhi L b x))
  rw [parsed,ff,hpair]
  simp [hashPsi]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSlotHash -/
section
namespace ExactPatternStream.HashProof

private theorem lemma92ProjectionSlotHash_slot_push_eq (p d : Nat) (pos : 0 < p) (st : ProjectionWords) (x : Nat)
    (width : st.1.length=d) : slotHashPush p st x=pushWords p d st x := by
  subst d
  exact (projection_slot_push p st x pos).1

theorem slot_hash_flush (p : Nat) (pos : 0 < p) (d : Nat) (s : ProjectionWords) (width : s.1.length=d) :
    slotHashFlush p d s=flushWords p d s := by
  induction d generalizing s with
  | zero => cases s; rfl
  | succ d ih =>
    obtain ⟨_|⟨f,fs⟩,out⟩ := s
    · rfl
    · have len : fs.length=d := Nat.succ.inj width
      let a := if f.count=0 then (fs,out) else pushWords p d (fs,out) f.first
      have sizeA : a.1.length=d := by
        dsimp only [a]
        split
        · exact len
        · exact push_words_length p d fs out f.first len
      let b := if f.count=2 then pushWords p d a f.second else a
      have sizeB : b.1.length=d := by
        dsimp only [b]
        split
        · exact push_words_length p d a.1 a.2 f.second sizeA
        · exact sizeA
      simp only [slotHashFlush,flushWords,lemma92ProjectionSlotHash_slot_push_eq p d pos (fs,out) f.first len]
      change slotHashFlush p d (if f.count=2 then slotHashPush p a f.second else a)=flushWords p d b
      rw [lemma92ProjectionSlotHash_slot_push_eq p d pos a f.second sizeA]
      exact ih b sizeB

private theorem lemma92ProjectionSlotHash_slot_parser_fold (p d w : Nat) (pos : 0 < p) (bits : List Bool)
    (s : (Nat×Nat)×ProjectionWords) (width : s.2.1.length=d) :
    let step := parserWordStep w (fun st x=> pushWords p d st (x%p))
    let packed := parserWordStep w (fun st x=> slotHashPush p st (x%p))
    bits.foldl packed s=bits.foldl step s ∧ (bits.foldl step s).2.1.length=d := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,width⟩
  | cons x xs ih =>
    let val := bitStep s.1.2 x
    by_cases small : s.1.1+1 < w
    · simpa only [List.foldl_cons,parserWordStep,if_pos small] using ih ((s.1.1+1,val),s.2) width
    · have eq := lemma92ProjectionSlotHash_slot_push_eq p d pos s.2 (val%p) width
      have len := push_words_length p d s.2.1 s.2.2 (val%p) width
      simpa only [List.foldl_cons,parserWordStep,if_neg small,←eq,val] using
        ih ((0,0),pushWords p d s.2 (val%p)) len

theorem slot_hash_words_refine (L b p : Nat) (pos : 0 < p) (seed : List (Nat×Nat)) (xs : List Bool) :
    slotHashWords L b p seed xs=bitHashWords L b p seed xs := by
  by_cases short : L ≤ b
  · simp [slotHashWords,bitHashWords,short]
  by_cases small : b ≤ 3
  · simp [slotHashWords,bitHashWords,small,short]
  let w := hashQ b-1
  let bits := xs++List.replicate (hashBlocks L b*w-L) false
  let start := ((0,0),initWords seed)
  have width : start.2.1.length=seed.length := by simp [start,initWords]
  obtain ⟨eq,len⟩ := lemma92ProjectionSlotHash_slot_parser_fold p seed.length w pos bits start width
  simp only [slotHashWords,bitHashWords,if_neg short,if_neg small,←List.foldl_append]
  change natBits _ (slotHashFlush p seed.length _).1 ++ natBits _ (slotHashFlush p seed.length _).2 ++ _=_
  rw [eq,slot_hash_flush p pos seed.length _ len]

theorem slot_hash_words_correct (L b : Nat) (s : HSeed L b) (xs : List Bool) (width : xs.length=L) :
    slotHashWords L b (hashPrime b) ((List.ofFn s).map (fun z=>(z.1.val,z.2.val))) xs=hashEval L b s xs :=
  (slot_hash_words_refine _ _ _ (hashPrime_prime b).pos _ _).trans (bit_hash_words_correct _ _ _ _ width)

end ExactPatternStream.HashProof
end

/- Stage.FlushedParentHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem reader_final_code {L b : ℕ} (seed : HSeed L b) (key : List Bool)
    (len : key.length=L) (large : b< L) (ordinary : 4≤ b) :
    let seeds := (List.ofFn seed).map (fun p=>(p.1.val,p.2.val))
    let out := slotReaderFinalPair L b (hashPrime b) seeds key
    natBits (hashQ b) out.1++natBits (hashQ b) out.2++List.replicate (b-2*hashQ b) false=
      hashEval L b seed key := by
  simpa only [slotHashWords,if_neg (show ¬L≤ b by omega),if_neg (show ¬b≤3 by omega),slotReaderFinalPair]
    using slot_hash_words_correct L b seed key len

theorem reader_flushed_hash_word {Q : Program} {w L b : ℕ} (seed : HSeed L b) (key : List Bool)
    (len : key.length=L) (large : b< L) (ordinary : 4≤ b) (fit : b≤ w) (ω : ℕ→BitVec w) :
    let seeds := (List.ofFn seed).map (fun p=>(p.1.val,p.2.val))
    let out := slotReaderFinalPair L b (hashPrime b) seeds key
    ∀ c : Config w, (∀ j<7,Q[c.pc+j]?=pairHashEndOps[j]?.map Assignment.instr) →
      (c.mem 7).toNat=out.1 → (c.mem 8).toNat=out.2 →
      (c.mem 4).toNat=hashQ b → (c.mem 5).toNat=b-2*hashQ b →
      let d := run Q ω c 7
      d.pc=c.pc+7 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed key)).toNat ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j∉({10,11,14,16,41}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{10,11,14,16,41} := by
  intro seeds out c site left right width pad
  exact flushed_hash_word ω c (hashEval L b seed key) ordinary fit out.1 out.2
    (reader_final_code seed key len large ordinary) site left right width pad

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

/- Stage.HashReturnSelect -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92HashReturnSelect_hash_selector_range {w b L : ℕ} (minB : 4≤ b) (fits : b≤ w) (key : L<2^w) :
    b+1<2^w ∧ 2*(L/(b+1))<2^w := by
  constructor
  · have w2 : 2≤ w := by omega
    obtain ⟨n,eqn⟩ := Nat.exists_eq_add_of_le w2
    have p := Nat.lt_two_pow_self (n:=n)
    rw [eqn,Nat.pow_add]
    omega
  · calc
      2*(L/(b+1)) = (L/(b+1))*2 := Nat.mul_comm .. 
      _ ≤ (L/(b+1))*(b+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ L := Nat.div_mul_le_self .. 
      _ < 2^w := key

theorem select_hash_return {Q : Program} {w L b entry shortDest longDest : ℕ}
    (tape : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (site : ∀ j<11,Q[entry+j]?=(hashReturnSelectCode entry shortDest longDest)[j]?)
    (len : (c.mem 46).toNat=L) (bits : (c.mem 45).toNat=b) (ordinary : 4≤ b) (fit : b≤ w) :
    let clocks := if L≤ b then 7 else 9
    let d := run Q tape c clocks
    d.pc=(if L≤ b then shortDest else longDest) ∧
    (L≤ b → (d.mem 5).toNat=b-L) ∧ (b< L → (d.mem 4).toNat=hashQ b ∧ (d.mem 5).toNat=b-2*hashQ b) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉hashSelectCells,d.mem j=c.mem j) ∧
    ∀ s≤ clocks,(run Q tape c s).written ⊆ c.written∪hashSelectCells := by
  let a := run Q tape c 4
  have key : L<2^w := len ▸ (c.mem 46).isLt
  obtain ⟨bFits,qFits⟩ := lemma92HashReturnSelect_hash_selector_range ordinary fit key
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have head (j : ℕ) (hj : j<4) : Q[c.pc+j]?=hashSizeTest[j]?.map Assignment.instr := by
    rw [pc]
    interval_cases j <;> exact site _ (by decide)
  obtain ⟨at4,mem4,in4,out4,coin4,used4⟩ := reg_circuit Q tape hashSizeTest c head
  change a.mem=regEval hashSizeTest c.mem at mem4
  have p4 : a.pc=entry+4 := (show a.pc=c.pc+4 from at4).trans (congrArg (·+4) pc)
  have quotient : (c.mem 46/(c.mem 45+1)).toNat=L/(b+1) := by
    rw [BitVec.toNat_udiv,BitVec.toNat_add,one,bits,len,Nat.mod_eq_of_lt bFits]
  have test : (a.mem 15).msb=decide (L≤ b) := by
    have raw := header_zero_test (show 0< w by omega) (c.mem 46/(c.mem 45+1)) (by rwa [quotient])
    have eqn : (L/(b+1)=0) ↔ L≤ b := by
      constructor
      · intro zero
        by_contra! h
        have yes : 1≤ L/(b+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      · intro h
        exact Nat.div_eq_of_lt (by omega)
    rw [mem4]
    change (c.mem 46/(c.mem 45+1)-1).msb=decide (L≤ b)
    rw [raw,quotient]
    simp only [eqn]
  let u : Config w := {a with pc:=if L≤ b then entry+9 else entry+5}
  have branched : run Q tape c 5=u := by
    change run Q tape c (4+1)=_
    rw [run_succ]
    change step Q tape a=_
    have h : Q[entry+4]?=some (.bltz 15 (entry+9)) := site 4 (by decide)
    rw [step,p4,h]
    by_cases short : L≤ b <;> simp [test,u,short,p4]
  have firstFrame (j : ℕ) (h : j∉({14,15,16}:Finset ℕ)) : u.mem j=c.mem j := by
    change a.mem j=_
    rw [mem4]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [hashSizeTest,regEval,Assignment.apply,Function.update_of_ne,h]
  have saved (j : ℕ) (h : j∉hashSelectCells) : u.mem j=c.mem j :=
    firstFrame j (fun e=> h ((by decide : ({14,15,16}:Finset ℕ)⊆hashSelectCells) e))
  have firstWrites : u.written⊆c.written∪hashSelectCells := by
    change a.written⊆_
    exact used4.le.trans (Finset.union_subset_union_right (by decide : regCells hashSizeTest⊆hashSelectCells))
  have sameWidth : (u.mem 45).toNat=b := (congrArg BitVec.toNat (firstFrame 45 (by decide))).trans bits
  by_cases short : L≤ b
  · have loc : u.pc=entry+9 := by simp [u,short]
    have setup (j : ℕ) (hj : j<1) : Q[u.pc+j]?=shortHashSetup[j]?.map Assignment.instr := by
      rw [loc]; interval_cases j; exact site 9 (by decide)
    obtain ⟨atJump,words,inp,out,coin,writes⟩ := reg_circuit Q tape shortHashSetup u setup
    let v := run Q tape u 1
    have jump : Q[entry+10]?=some (.jmp shortDest) := site 10 (by decide)
    have vp : v.pc=entry+10 := (show v.pc=u.pc+1 from atJump).trans (congrArg (·+1) loc)
    have total : run Q tape c 7={v with pc:=shortDest} := by
      change run Q tape c ((5+1)+1)=_
      rw [run_succ,run_add,branched]
      change step Q tape v=_
      rw [step,vp,jump]
    have eqn : (u.mem 46).toNat=L := (congrArg BitVec.toNat (firstFrame 46 (by decide))).trans len
    have diff : (u.mem 45-u.mem 46).toNat=b-L := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,eqn,sameWidth]; exact short),sameWidth,eqn]
    simp only [if_pos short,total]
    refine ⟨by trivial,fun _=>?_,fun no=> False.elim ((Nat.not_lt_of_ge short) no),
      inp.trans in4,out.trans out4,coin.trans coin4,?_,?_⟩
    · change (v.mem 5).toNat=_
      rw [show v.mem=regEval shortHashSetup u.mem from words]
      simpa [shortHashSetup,regEval,Assignment.apply,RegOp.eval] using diff
    · intro j outside
      change v.mem j=_
      rw [show v.mem=regEval shortHashSetup u.mem from words]
      have away : j≠5 := fun eq=> outside (eq ▸ (by decide : 5∈hashSelectCells))
      simpa [shortHashSetup,regEval,Assignment.apply,Function.update_of_ne,away] using saved j outside
    · intro s hs
      apply (run_written_mono Q tape c hs).trans
      rw [total]
      exact writes.le.trans (Finset.union_subset firstWrites
        ((by decide : regCells shortHashSetup⊆hashSelectCells).trans Finset.subset_union_right))
  · have loc : u.pc=entry+5 := by simp [u,short]
    have setup (j : ℕ) (hj : j<3) : Q[u.pc+j]?=longHashSetup[j]?.map Assignment.instr := by
      have h := site (5+j) (by omega)
      rw [loc,Nat.add_assoc]
      interval_cases j <;> exact h
    obtain ⟨atJump,words,inp,out,coin,writes⟩ := reg_circuit Q tape longHashSetup u setup
    let v := run Q tape u 3
    have vp : v.pc=entry+8 := (show v.pc=u.pc+3 from atJump).trans (congrArg (·+3) loc)
    have jump : Q[entry+8]?=some (.jmp longDest) := site 8 (by decide)
    have total : run Q tape c 9={v with pc:=longDest} := by
      change run Q tape c ((5+3)+1)=_
      rw [run_succ,run_add,branched]
      change step Q tape v=_
      rw [step,vp,jump]
    have unit : u.mem 14=1 := by change a.mem 14=1; rw [mem4]; simp [hashSizeTest,regEval,Assignment.apply,RegOp.eval]
    have two : (u.mem 14+u.mem 14).toNat=2 := by
      rw [unit,BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega : 1+1<2^w)]
    have remn : b%2=b-2*hashQ b := by unfold hashQ; omega
    simp only [if_neg short,total]
    refine ⟨by trivial,fun yes=> False.elim (short yes),fun _=>?_,inp.trans in4,out.trans out4,coin.trans coin4,?_,?_⟩
    · change (v.mem 4).toNat=_ ∧ (v.mem 5).toNat=_
      rw [show v.mem=regEval longHashSetup u.mem from words]
      simp [longHashSetup,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_udiv,BitVec.toNat_umod,
        two,sameWidth,remn,hashQ]
    · intro j outside
      change v.mem j=_
      rw [show v.mem=regEval longHashSetup u.mem from words]
      have away : j∉({4,5,16}:Finset ℕ) := fun h=> outside ((by decide : ({4,5,16}:Finset ℕ)⊆hashSelectCells) h)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
      simpa [longHashSetup,regEval,Assignment.apply,Function.update_of_ne,away] using saved j outside
    · intro s hs
      apply (run_written_mono Q tape c hs).trans
      rw [total]
      exact writes.le.trans (Finset.union_subset firstWrites
        ((by decide : regCells longHashSetup⊆hashSelectCells).trans Finset.subset_union_right))

end ExactPatternStream.HashProof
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

/- Stage.StackRunImage -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stepCells_subset_span {w base off last : ℕ} (order : off ≤ last) :
    stackStepCells base off w ⊆ stackSpan w base off last := by
  have h : off/w ≤ last/w := Nat.div_le_div_right order
  intro i hi
  simp only [stackStepCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
  simp only [stackSpan,Finset.mem_union,Finset.mem_Icc]
  rcases hi with lo | eq | eq
  · exact Or.inl lo
  · right; omega
  · right; omega

theorem stackSpan_suffix {w base off next last : ℕ} (order : off ≤ next) :
    stackSpan w base next last ⊆ stackSpan w base off last := by
  have h : off/w ≤ next/w := Nat.div_le_div_right order
  intro i hi
  simp only [stackSpan,Finset.mem_union,Finset.mem_Icc] at hi ⊢
  exact hi.imp_right fun h' => ⟨by omega,h'.2⟩

theorem same_stack_parameters {w k base off next width n m a b : ℕ} {c d : Config w}
    (x : StackRegs w k base off width n a c) (y : StackRegs w k base next width m b d) :
    ∀ i ∈ ({23,25,26,27,28} : Finset ℕ), d.mem i = c.mem i := by
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> apply BitVec.eq_of_toNat_eq
  · exact y.radix.trans x.radix.symm
  · exact y.wordSaved.trans x.wordSaved.symm
  · exact y.baseSaved.trans x.baseSaved.symm
  · exact y.widthSaved.trans x.widthSaved.symm
  · exact y.precision.trans x.precision.symm

theorem prepend_cleared_slot {w ret base off width last : ℕ} {c a d : Config w}
    {digits : List ℕ} (order : off + width ≤ last)
    (inp : a.input = c.input) (out : a.output = c.output) (coin : a.coinPos = c.coinPos)
    (bits : ∀ j, readBit a.mem base j =
      if off ≤ j ∧ j < off+width then false else readBit c.mem base j)
    (writes : a.written ⊆ c.written ∪ stackStepCells base off w)
    (same : ∀ i ∈ ({23,25,26,27,28} : Finset ℕ), a.mem i = c.mem i)
    (tail : StackRunImage a d ret base (off+width) width last digits) :
    StackRunImage c d ret base off width last (0::digits) := by
  refine ⟨tail.pc,tail.input.trans inp,tail.output.trans out,tail.coin.trans coin,
    ⟨?_,tail.image⟩,?_,?_,fun i h => (tail.saved i h).trans (same i h)⟩
  · intro j hj
    rw [tail.outside _ (Or.inl (by omega)),bits,if_pos (by omega)]
    simp
  · intro j hj
    rw [tail.outside j (by omega), bits,if_neg (by omega)]
  · apply tail.writes.trans
    apply Finset.union_subset
    · exact writes.trans (Finset.union_subset_union_right (stepCells_subset_span (by omega)))
    · exact (stackSpan_suffix (Nat.le_add_right _ _)).trans Finset.subset_union_right

end ExactPatternStream.CounterProof
end

/- Stage.StackNonrootPrefix -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stackPrefixCells_subset : stackPrefixCells ⊆ Finset.range 21 := by decide

theorem counter_stack_nonroot_prefix {Q : Program} {w entry ret remain base off width digit : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w)
    (loc : c.pc = entry) (hw : 0 < w)
    (left : (c.mem 29).toNat = remain) (bound : 2 * remain < 2 ^ w) (nonroot : remain ≠ 0)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (digit :: rest))
    (fit : digit < 2 ^ width) (sign : width + 1 ≤ w)
    (offsetAt : (c.mem 1).toNat = off) (wordAt : (c.mem 2).toNat = w)
    (baseAt : (c.mem 3).toNat = base) (widthAt : (c.mem 4).toNat = width)
    (safe : 28 ≤ base) (cap : base + off / w + 1 < 2 ^ w) :
    let d := run Q ω c 24
    d.pc = (if digit = 0 then entry + 85 else entry + 24) ∧
    d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (d.mem 20).toNat = digit ∧ d.mem 5 = c.mem 28 ∧ d.mem 8 = 1 ∧
    (∀ i ∉ stackPrefixCells, d.mem i = c.mem i) ∧
    (∀ j, readBit d.mem base j = readBit c.mem base j) ∧
    d.written ⊆ c.written ∪ stackPrefixCells := by
  have sites := counter_stack_sites code
  let a := run Q ω c 3
  obtain ⟨pcA,inA,outA,coinA,keepA,writesA⟩ := inline_slot_root sites.root ω c loc hw left bound
  have aLoc : a.pc = entry + 3 := by simpa [a,nonroot] using pcA
  have heapA (j : ℕ) : readBit a.mem base j = readBit c.mem base j := by
    have ge : 28 ≤ base+j/w := safe.trans (Nat.le_add_right _ _)
    unfold readBit
    rw [show a.mem (base+j/w)=c.mem (base+j/w) from keepA _ (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨((by decide : 8 < 28).trans_le ge).ne.symm, ((by decide : 14 < 28).trans_le ge).ne.symm⟩)]
  obtain ⟨pcB,inB,outB,coinB,digitB,precB,oneB,keepB,writesB⟩ :=
    inline_load_counter_slot sites.load sites.dispatch ω a aLoc rest
      (slots_same _ image (fun j _ => heapA j)) fit sign
      (by rw [show a.mem 1 = c.mem 1 from keepA 1 (by decide)]; exact offsetAt)
      (by rw [show a.mem 2 = c.mem 2 from keepA 2 (by decide)]; exact wordAt)
      (by rw [show a.mem 3 = c.mem 3 from keepA 3 (by decide)]; exact baseAt)
      (by rw [show a.mem 4 = c.mem 4 from keepA 4 (by decide)]; exact widthAt) safe cap
  have keeps (i : ℕ) (outside : i ∉ stackPrefixCells) : (run Q ω a 21).mem i = c.mem i :=
    (keepB i (fun h => outside (Finset.mem_union_right _ h))).trans
      (keepA i (fun h => outside (Finset.mem_union_left _ h)))
  change _ ∧ _
  rw [show 24=3+21 by decide,run_add]
  refine ⟨pcB,inB.trans inA,outB.trans outA,coinB.trans coinA,digitB,
    precB.trans (keepA 28 (by decide)),oneB,keeps,?_,?_⟩
  · intro j
    unfold readBit
    exact congrArg (fun v : BitVec w => v.getLsbD (j%w)) (keeps _ (by
      intro h
      exact (Nat.not_lt_of_ge ((by decide : 21 ≤ 28).trans (safe.trans (Nat.le_add_right _ _))))
        (Finset.mem_range.mp (stackPrefixCells_subset h))))
  · exact (writesB 21 le_rfl).trans (by
      simpa [stackPrefixCells, Finset.union_assoc] using
        Finset.union_subset_union (writesA 3 le_rfl) (Finset.Subset.refl loadSlotCells))

end ExactPatternStream.CounterProof
end

/- Stage.StackOccupiedBranch -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92StackOccupiedBranch_occupied_cells_small {base off w : ℕ} :
    occupiedSlotCells base off w ⊆ Finset.range 23 ∪ {base+off/w,base+off/w+1} := by
  apply Finset.union_subset
  · exact (show counterCarryCells ∪ regCells clearCarryOps ⊆ Finset.range 23 by decide).trans
      Finset.subset_union_left
  · apply Finset.union_subset_union
    · decide
    · exact Finset.Subset.refl _

theorem stack_occupied_branch {Q : Program} {w entry ret k N base off width remain left carry : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (regs : StackRegs w k base off width (remain+1) carry c)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (left::rest))
    (hl : 0 < left) (hr : 0 < carry) (digitFit : left < 2^width)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (bound : 2*(remain+1) < 2^w) (cap : base+off/w+1 < 2^w)
    (nextFit : off+width < 2^w) (kFit : k+1 < 2^w) (nFit : N < 2^w)
    (sum : slotWeight k left+slotWeight k carry ≤ N) :
    ∃ t, let d := run Q ω c t
      d.pc=entry ∧ StackRegs w k base (off+width) width remain (mergeDigit k N left carry) d ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j,readBit d.mem base j=if off ≤ j ∧ j < off+width then false else readBit c.mem base j) ∧
      d.written ⊆ c.written ∪ stackStepCells base off w := by
  have sites := counter_stack_sites code
  have hw : 0 < w := by omega
  obtain ⟨ap,ai,ao,ac,al,ak,au,akeep,abits,aw⟩ :=
    counter_stack_nonroot_prefix code ω c pc hw regs.remaining bound (by omega)
      rest image digitFit sign regs.offsetAt regs.wordAt regs.baseAt regs.widthAt (by omega) cap
  let a := run Q ω c 24
  have locA : a.pc=entry+24 := by simpa [a,hl.ne'] using ap
  have sameA {i : ℕ} (hi : 21 ≤ i) : (a.mem i).toNat=(c.mem i).toNat := by
    apply congrArg BitVec.toNat (akeep i _)
    exact fun h => (Nat.not_lt_of_ge hi) (Finset.mem_range.mp (stackPrefixCells_subset h))
  have layout := merge_digit_layout k N left carry sum
  have mergedFit : mergeDigit k N left carry < 2^w :=
    (merge_digit_valid k N left carry sum).2.1.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have fit : let z := roundK k (val (decodeDigit k left)+val (decodeDigit k carry))
      1+(z.1+2^(k+1)*z.2) < 2^w := by
    rw [layout] at mergedFit
    exact mergedFit
  obtain ⟨t,bp,bval,bi,bo,bc,bbits,bkeep,bw⟩ := inline_occupied_counter_slot
    sites.carry sites.clear sites.store ω a locA k N left carry base off width hl hr
    al ((sameA (by decide)).trans regs.carryAt) ((sameA (by decide)).trans regs.radix)
    ((congrArg BitVec.toNat au).trans (BitVec.toNat_one hw))
    ((congrArg BitVec.toNat ak).trans regs.precision)
    kFit nFit sum fit hw (by omega)
    ((sameA (by decide)).trans regs.cursor) ((sameA (by decide)).trans regs.wordSaved)
    ((sameA (by decide)).trans regs.baseSaved) ((sameA (by decide)).trans regs.widthSaved)
    (by omega) cap
  let b := run Q ω a t
  have sameB {i : ℕ} (lo : 23 ≤ i) (hi : i < 30) : (b.mem i).toNat=(c.mem i).toNat := by
    apply Eq.trans _ (sameA (by omega))
    apply congrArg BitVec.toNat (bkeep i _)
    intro h
    have v := lemma92StackOccupiedBranch_occupied_cells_small h
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at v
    have above : i < base+off/w := hi.trans_le (safe.trans (Nat.le_add_right _ _))
    exact v.elim (Nat.not_lt_of_ge lo) (fun e => e.elim above.ne (above.trans (Nat.lt_succ_self _)).ne)
  obtain ⟨dp,di,dout,dc,dpos,drem,d1,d2,d3,d4,dkeep,dw⟩ :=
    inline_slot_advance sites.advance ω b bp hw ((sameB (by decide) (by decide)).trans regs.cursor)
      ((sameB (by decide) (by decide)).trans regs.widthSaved)
      ((sameB (by decide) (by decide)).trans regs.remaining) nextFit
  let d := run Q ω b 8
  have after {i : ℕ} (keep : i ∉ regCells slotAdvanceOps) : (d.mem i).toNat=(b.mem i).toNat :=
    congrArg BitVec.toNat (dkeep i keep)
  have reg : StackRegs w k base (off+width) width remain (mergeDigit k N left carry) d := by
    refine ⟨(congrArg BitVec.toNat d1).trans dpos,?_,?_,?_,?_,?_,dpos,?_,?_,?_,?_,drem⟩
    · exact (congrArg BitVec.toNat d2).trans ((sameB (by decide) (by decide)).trans regs.wordSaved)
    · exact (congrArg BitVec.toNat d3).trans ((sameB (by decide) (by decide)).trans regs.baseSaved)
    · exact (congrArg BitVec.toNat d4).trans ((sameB (by decide) (by decide)).trans regs.widthSaved)
    · exact (after (by decide)).trans (bval.trans layout.symm)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.radix)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.wordSaved)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.baseSaved)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.widthSaved)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.precision)
  have joined : run Q ω c (24+t+8)=d := by rw [run_add,run_add]
  refine ⟨24+t+8,?_⟩
  dsimp only
  rw [joined]
  refine ⟨dp,reg,di.trans (bi.trans ai),dout.trans (bo.trans ao),dc.trans (bc.trans ac),?_,?_⟩
  · intro j
    have address : base+j/w ∉ regCells slotAdvanceOps := by
      have below : regCells slotAdvanceOps ⊆ Finset.range 30 := by decide
      intro h
      exact Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _)) (Finset.mem_range.mp (below h))
    have eqn : readBit d.mem base j=readBit b.mem base j := by
      unfold readBit
      rw [dkeep _ address]
    rw [eqn,bbits,abits]
  · have allA : stackPrefixCells ⊆ stackStepCells base off w :=
      (by decide : stackPrefixCells ⊆ Finset.range 30).trans Finset.subset_union_left
    have allB : occupiedSlotCells base off w ⊆ stackStepCells base off w :=
      lemma92StackOccupiedBranch_occupied_cells_small.trans (Finset.union_subset_union (by decide) (Finset.Subset.refl _))
    have allD : regCells slotAdvanceOps ⊆ stackStepCells base off w :=
      (by decide : regCells slotAdvanceOps ⊆ Finset.range 30).trans Finset.subset_union_left
    have usedA := aw.trans (Finset.union_subset_union (Finset.Subset.refl _) allA)
    have usedB := (bw t le_rfl).trans (Finset.union_subset usedA (allB.trans Finset.subset_union_right))
    exact (dw 8 le_rfl).trans (Finset.union_subset usedB (allD.trans Finset.subset_union_right))

end ExactPatternStream.CounterProof
end

/- Stage.StackReturnBranch -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem stackReturnCells_subset_range (base off w : ℕ) :
    stackReturnCells base off w ⊆ Finset.range 30 ∪ {base+off/w,base+off/w+1} := by
  have regs : stackPrefixCells ⊆ Finset.range 30 := by decide
  exact Finset.union_subset (regs.trans Finset.subset_union_left)
    (Finset.union_subset_union (Finset.range_mono (by decide : 16≤30)) (Finset.Subset.refl _))

private theorem lemma92StackReturnBranch_finish_return {Q : Program} {w entry ret s base off width : ℕ}
    (sites : CounterStackSites Q entry ret) (ω : ℕ → BitVec w) (c : Config w)
    (hw : 0 < w) (hq : width ≤ w) (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w)
    (index : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width)
    (prefixRun : let a := run Q ω c s
      a.pc=entry+85 ∧ a.input=c.input ∧ a.output=c.output ∧ a.coinPos=c.coinPos ∧
      (∀ i∉stackPrefixCells,a.mem i=c.mem i) ∧ a.written⊆c.written∪stackPrefixCells) :
    StackReturnFacts c (run Q ω c (s+28)) ret base off width := by
  let a := run Q ω c s
  obtain ⟨loc,inp,out,coin,keep,used⟩ := prefixRun
  obtain ⟨locB,inpB,outB,coinB,bitsB,keepB,usedB⟩ :=
    inline_vacant_counter_slot sites.vacant sites.vacantStore ω a loc hw hq
      (by rw [show a.mem 1 = c.mem 1 from keep 1 (by decide)]; exact index)
      (by rw [show a.mem 2 = c.mem 2 from keep 2 (by decide)]; exact word)
      (by rw [show a.mem 3 = c.mem 3 from keep 3 (by decide)]; exact area)
      (by rw [show a.mem 4 = c.mem 4 from keep 4 (by decide)]; exact field) safe cap
  let b := run Q ω a 27
  have locB' : b.pc=entry+112 := locB
  have jump : step Q ω b = {b with pc := ret} := by rw [step,locB',sites.leave]
  have final : run Q ω c (s+28)={b with pc:=ret} := by
    rw [run_add]
    change run Q ω a (27+1)=_
    rw [run_succ]
    exact jump
  rw [final]
  refine ⟨rfl,inpB.trans inp,outB.trans out,coinB.trans coin,?_,?_,?_⟩
  · intro j
    have below : stackPrefixCells ⊆ Finset.range 28 := by decide
    have away : base+j/w ∉ stackPrefixCells := by
      intro h
      exact (Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _))) (Finset.mem_range.mp (below h))
    have heap : readBit a.mem base j=readBit c.mem base j := by
      unfold readBit
      rw [show a.mem (base+j/w)=c.mem (base+j/w) from keep _ away]
    change readBit b.mem base j=_
    rw [bitsB,heap,show a.mem 21 = c.mem 21 from keep 21 (by decide)] <;> rfl
  · intro i hi
    exact (keepB i (fun h=> hi (Finset.mem_union_right _ h))).trans
      (keep i (fun h=> hi (Finset.mem_union_left _ h)))
  · have h := (usedB 27 le_rfl).trans (Finset.union_subset_union used (Finset.Subset.refl _))
    simpa only [stackReturnCells,←Finset.union_assoc] using h

theorem stack_root_return {Q : Program} {w entry ret base off width : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (root : (c.mem 29).toNat=0) (hw : 0 < w) (hq : width ≤ w)
    (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w)
    (index : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width) :
    StackReturnFacts c (run Q ω c 31) ret base off width := by
  have sites := counter_stack_sites code
  apply lemma92StackReturnBranch_finish_return (s:=3) sites ω c hw hq safe cap index word area field
  obtain ⟨loc,inp,out,coin,keep,used⟩ :=
    inline_slot_root sites.root ω c pc hw root (by simpa using Nat.two_pow_pos w)
  exact ⟨by simpa using loc,inp,out,coin,
    fun i hi=> keep i (fun h=> hi (Finset.mem_union_left _ h)),
    (used 3 le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left)⟩

theorem stack_vacant_return {Q : Program} {w entry ret base off width remain : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (left : (c.mem 29).toNat=remain+1) (bound : 2*(remain+1) < 2^w)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (0::rest))
    (sign : width+1 ≤ w) (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w)
    (index : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width) :
    StackReturnFacts c (run Q ω c 52) ret base off width := by
  have sites := counter_stack_sites code
  have hw : 0 < w := by omega
  apply lemma92StackReturnBranch_finish_return (s:=24) sites ω c hw (by omega) safe cap index word area field
  obtain ⟨loc,inp,out,coin,_,_,_,keep,_,used⟩ :=
    counter_stack_nonroot_prefix code ω c pc hw left bound (Nat.succ_ne_zero _) rest image
      (Nat.two_pow_pos _) sign index word area field safe cap
  exact ⟨by simpa using loc,inp,out,coin,keep,used⟩

end ExactPatternStream.CounterProof
end

/- Stage.ConcreteCounterStack -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92ConcreteCounterStack_finish_slot_image {w ret base off width last old carry : ℕ}
    {c d : Config w} (tail : List ℕ) (order : off ≤ last) (safe : 30 ≤ base)
    (carryAt : (c.mem 21).toNat = carry)
    (image : SlotsAt c.mem base off width (old::tail))
    (h : StackReturnFacts c d ret base off width) :
    StackRunImage c d ret base off width last (carry::tail) := by
  have bits := h.bits
  rw [carryAt] at bits
  refine ⟨h.pc,h.input,h.output,h.coin,slots_head_write tail image bits,?_,?_,?_⟩
  · intro j hj
    rw [bits,if_neg (by omega)]
  · apply h.writes.trans
    apply Finset.union_subset_union_right
    apply Finset.Subset.trans _ (stepCells_subset_span order)
    exact stackReturnCells_subset_range ..
  · intro i hi
    apply h.frame
    have low : stackPrefixCells ⊆ Finset.range 21 := by decide
    have below : i < base+off/w := by
      have h₁ : i < 30 := Finset.mem_range.mp
        ((by decide : ({23,25,26,27,28} : Finset ℕ) ⊆ Finset.range 30) hi)
      exact h₁.trans_le (safe.trans (Nat.le_add_right _ _))
    have above : 21 ≤ i := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    intro used
    simp only [stackReturnCells,putFieldCells,Finset.mem_union,Finset.mem_range,
      Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with p | small | eq | eq
    · exact (Nat.not_lt_of_ge above) (Finset.mem_range.mp (low p))
    all_goals omega

theorem concrete_stack_push {Q : Program} {w entry ret k N base width : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (kFit : k+1 < 2^w) (nFit : N < 2^w)
    (xs : List ℕ) (root carry off : ℕ) (c : Config w)
    (pc : c.pc=entry) (regs : StackRegs w k base off width xs.length carry c)
    (image : SlotsAt c.mem base off width (xs++[root]))
    (digitsFit : ∀ x ∈ xs, x < 2^width) (carryPos : 0 < carry)
    (budget : slotMass k xs + slotWeight k root + slotWeight k carry ≤ N)
    (countFit : 2*xs.length < 2^w)
    (cursorFit : off+xs.length*width < 2^w)
    (heapFit : base+(off+xs.length*width)/w+1 < 2^w) :
    ∃ t, let d := run Q ω c t
      let result := pushSlots k N xs root carry
      StackRunImage c d ret base off width (off+xs.length*width) (result.1++[result.2]) ∧
        ∀ s ≤ t, (run Q ω c s).written ⊆ c.written ∪ stackSpan w base off (off+xs.length*width) := by
  suffices ex : ∃ t, let result := pushSlots k N xs root carry
      StackRunImage c (run Q ω c t) ret base off width (off+xs.length*width)
        (result.1++[result.2]) by
    obtain ⟨t,h⟩ := ex
    exact ⟨t,h,fun _ hs => (run_written_mono Q ω c hs).trans h.writes⟩
  induction xs generalizing off carry c with
  | nil =>
    simp only [List.length_nil,zero_mul,Nat.add_zero] at heapFit ⊢
    have h := stack_root_return code ω c pc regs.remaining (by omega) (by omega)
      (by omega) heapFit regs.offsetAt regs.wordAt regs.baseAt regs.widthAt
    exact ⟨31,lemma92ConcreteCounterStack_finish_slot_image [] le_rfl safe regs.carryAt image h⟩
  | cons left tail ih =>
    let last := off + (left::tail).length * width
    have eqLast : last = (off+width)+tail.length*width := by
      simp [last,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have order : off+width ≤ last := by rw [eqLast]; omega
    have cap : base+off/w+1 < 2^w := by
      have h : off/w ≤ last/w := Nat.div_le_div_right (by omega)
      change base+last/w+1 < 2^w at heapFit
      omega
    by_cases zero : left=0
    · subst left
      have h := stack_vacant_return code ω c pc regs.remaining countFit (tail++[root])
        image sign (by omega) cap regs.offsetAt regs.wordAt regs.baseAt regs.widthAt
      refine ⟨52,?_⟩
      simpa [pushSlots,last] using
        (lemma92ConcreteCounterStack_finish_slot_image (tail++[root]) (show off ≤ last by omega) safe regs.carryAt image h)
    · obtain ⟨localBudget,tailBudget,pos,_⟩ :=
        slot_carry_budget k N left carry tail (slotWeight k root) budget
      change last < 2^w at cursorFit
      obtain ⟨t,loc,regs',inp,out,coin,bits,writes⟩ :=
        stack_occupied_branch code ω c pc regs (tail++[root]) image (Nat.pos_of_ne_zero zero)
          carryPos (digitsFit left List.mem_cons_self) slotWidth sign safe countFit cap
          (by omega) kFit nFit localBudget
      let a := run Q ω c t
      have cleared : SlotsAt a.mem base off width (0::(tail++[root])) := by
        apply slots_head_write (tail++[root]) (old:=left) image
        simpa using bits
      have cursor' : off+width+tail.length*width < 2^w := eqLast ▸ cursorFit
      change base+last/w+1 < 2^w at heapFit
      obtain ⟨s,done⟩ := ih (mergeDigit k N left carry) (off+width) a loc regs'
        cleared.2 (fun x hx=> digitsFit x (List.mem_cons_of_mem _ hx)) pos tailBudget
        (by simp only [List.length_cons] at countFit; omega) cursor' (eqLast ▸ heapFit)
      refine ⟨t+s,?_⟩
      rw [run_add]
      simp only [pushSlots,if_neg zero,List.cons_append]
      apply prepend_cleared_slot order inp out coin bits writes (same_stack_parameters regs regs')
      rwa [eqLast]

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackCallerFrame -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem concrete_stack_push_framed {Q : Program} {w entry ret k N base width : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (kFit : k+1 < 2^w) (nFit : N < 2^w)
    (xs : List ℕ) (root carry off : ℕ) (c : Config w)
    (pc : c.pc=entry) (regs : StackRegs w k base off width xs.length carry c)
    (image : SlotsAt c.mem base off width (xs++[root]))
    (digitsFit : ∀ x ∈ xs, x < 2^width) (carryPos : 0 < carry)
    (budget : slotMass k xs + slotWeight k root + slotWeight k carry ≤ N)
    (countFit : 2*xs.length < 2^w)
    (cursorFit : off+xs.length*width < 2^w)
    (heapFit : base+(off+xs.length*width)/w+1 < 2^w) :
    ∃ t, let last := off+xs.length*width
      let result := pushSlots k N xs root carry
      StackRunImage c (run Q ω c t) ret base off width last (result.1++[result.2]) ∧
      ∀ s ≤ t, let d := run Q ω c s
        d.written ⊆ c.written ∪ stackSpan w base off last ∧
        ∀ i ∉ stackSpan w base off last, d.mem i = c.mem i := by
  let z : Config w := {c with written := ∅}
  have zg : StackRegs w k base off width xs.length carry z := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := regs
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  obtain ⟨t,res,charge⟩ := concrete_stack_push code ω slotWidth sign safe kFit nFit
    xs root carry off z pc zg image digitsFit carryPos budget countFit cursorFit heapFit
  let arena := stackSpan w base off (off+xs.length*width)
  have clean (s : ℕ) (hs : s ≤ t) : (run Q ω z s).written ⊆ arena := by
    simpa [z,arena] using charge s hs
  have eqStart : withPriorWrites c.written z = c := by simp [withPriorWrites,z]
  have same (s : ℕ) : run Q ω c s = withPriorWrites c.written (run Q ω z s) := by
    simpa only [eqStart] using run_prior Q ω c.written z s
  have allTimes (s : ℕ) (hs : s ≤ t) :
      (run Q ω c s).written ⊆ c.written ∪ arena ∧
      ∀ i ∉ arena, (run Q ω c s).mem i = c.mem i := by
    rw [same]
    constructor
    · exact Finset.union_subset ((clean s hs).trans Finset.subset_union_right)
        Finset.subset_union_left
    · intro i hi
      exact run_mem_of_unwritten Q ω z s i (fun h => hi (clean s hs h))
  refine ⟨t,?_,allTimes⟩
  have used := (allTimes t le_rfl).1
  rw [same] at used ⊢
  exact ⟨res.pc,res.input,res.output,res.coin,res.image,res.outside,used,res.saved⟩

end ExactPatternStream.CounterProof
end

/- Stage.StackPreparedPush -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem concrete_prepared_push {Q : Program} {w ret k N base width incoming origin depth : ℕ}
    (ω : ℕ → BitVec w) (xs : List ℕ) (root carry off : ℕ) (c : Config w)
    (setup : ∀ j < 7, Q[c.pc+j]?=(stackPushOps incoming origin depth)[j]?.map Assignment.instr)
    (code : CounterStackAt Q (c.pc+7) ret)
    (arg0 : 30 ≤ incoming) (arg1 : 30 ≤ origin) (arg2 : 30 ≤ depth)
    (value : (c.mem incoming).toNat=carry) (start : (c.mem origin).toNat=off)
    (count : (c.mem depth).toNat=xs.length) (radix : (c.mem 23).toNat=2^(k+1))
    (ww : (c.mem 25).toNat=w) (heap : (c.mem 26).toNat=base)
    (field : (c.mem 27).toNat=width) (prec : (c.mem 28).toNat=k)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (nFit : N < 2^w) (image : SlotsAt c.mem base off width (xs++[root]))
    (digitsFit : ∀ x ∈ xs, x < 2^width) (carryPos : 0 < carry)
    (budget : slotMass k xs + slotWeight k root + slotWeight k carry ≤ N)
    (countFit : 2*xs.length < 2^w) (cursorFit : off+xs.length*width < 2^w)
    (heapFit : base+(off+xs.length*width)/w+1 < 2^w) :
    ∃ t, let d := run Q ω c t
      let last := off+xs.length*width
      let result := pushSlots k N xs root carry
      StackRunImage c d ret base off width last (result.1++[result.2]) ∧
      (∀ i ∉ stackSpan w base off last, d.mem i = c.mem i) ∧
      ∀ s ≤ t, (run Q ω c s).written ⊆ c.written ∪ stackSpan w base off last := by
  let a := run Q ω c 7
  obtain ⟨pc,regs,inp,out,coin,bits,mem,writes⟩ :=
    stack_push_prologue ω c setup arg0 arg1 arg2 safe value start count radix ww heap field prec
  have kFit : k+1 < 2^w := (Nat.lt_pow_self (by decide : 1<2)).trans
    (radix ▸ (c.mem 23).isLt)
  have im := slots_same (xs++[root]) image (fun j _ => bits j)
  obtain ⟨t,result,clock⟩ := concrete_stack_push_framed code ω slotWidth sign safe kFit nFit
    xs root carry off a pc regs im digitsFit carryPos budget countFit cursorFit heapFit
  let last := off+xs.length*width
  let arena := stackSpan w base off last
  have regsSmall : ({21,24,29,1,2,3,4} : Finset ℕ) ⊆ arena :=
    (by decide : ({21,24,29,1,2,3,4} : Finset ℕ) ⊆ Finset.range 30).trans Finset.subset_union_left
  have usedA : a.written ⊆ c.written ∪ arena := by
    change a.written = c.written ∪ {21,24,29,1,2,3,4} at writes
    rw [writes]
    exact Finset.union_subset_union_right regsSmall
  have used : (run Q ω a t).written ⊆ c.written ∪ arena := by
    have bound := result.writes
    exact bound.trans (Finset.union_subset
      usedA Finset.subset_union_right)
  have saved (i : ℕ) (h : i ∈ ({23,25,26,27,28} : Finset ℕ)) : a.mem i=c.mem i := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> apply BitVec.eq_of_toNat_eq
    · exact regs.radix.trans radix.symm
    · exact regs.wordSaved.trans ww.symm
    · exact regs.baseSaved.trans heap.symm
    · exact regs.widthSaved.trans field.symm
    · exact regs.precision.trans prec.symm
  refine ⟨7+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨⟨result.pc,result.input.trans inp,result.output.trans out,result.coin.trans coin,
    result.image,fun j h => (result.outside j h).trans (bits j),used,
    fun i h => (result.saved i h).trans (saved i h)⟩,?_,?_⟩
  · intro i hi
    have atLeast : 30 ≤ i := by
      by_contra! small
      exact hi (Finset.mem_union_left _ (Finset.mem_range.mpr small))
    exact ((clock t le_rfl).2 i hi).trans (mem i atLeast)
  · intro s hs
    exact (run_written_mono Q ω c hs).trans (by rw [run_add]; exact used)

end ExactPatternStream.CounterProof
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

private theorem lemma92CounterStackGroupTrace_packed_weight {k N : ℕ} {z : ℕ × ℕ}
    (good : IsCounter k z) (cap : val z ≤ N) :
    slotWeight k (cellDigit (pack k N z)) = val z := by
  rw [slotWeight,decode_cell,unpack_pack good cap]

private theorem lemma92CounterStackGroupTrace_running_mass (k N : ℕ) (xs : List (ℕ × ℕ)) (q : SlotStack)
    (good : ∀ z ∈ xs, IsCounter k z)
    (cap : slotMass k q.1 + slotWeight k q.2 + (xs.map val).sum ≤ N) :
    let out := xs.foldl (slotsRead k N) q
    slotMass k out.1 + slotWeight k out.2 ≤
      slotMass k q.1 + slotWeight k q.2 + (xs.map val).sum := by
  induction xs generalizing q with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons] at cap ⊢
    let carry := cellDigit (pack k N z)
    have hw : slotWeight k carry = val z := lemma92CounterStackGroupTrace_packed_weight (good z (by simp)) (by omega)
    have h := (push_slots_budget k N q.1 q.2 carry (by omega)).2
    change slotMass k (slotsRead k N q z).1 + slotWeight k (slotsRead k N q z).2 ≤
      slotMass k q.1 + slotWeight k q.2 + slotWeight k carry at h
    have next := ih (slotsRead k N q z) (fun a ha => good a (List.mem_cons_of_mem _ ha)) (by omega)
    change slotMass k (xs.foldl (slotsRead k N) (slotsRead k N q z)).1 +
      slotWeight k (xs.foldl (slotsRead k N) (slotsRead k N q z)).2 ≤ _
    omega

private theorem lemma92CounterStackGroupTrace_empty_mass (k N t : ℕ) :
    slotMass k (emptySlotStack k N t).1 + slotWeight k (emptySlotStack k N t).2 = 0 := by
  have z : slotWeight k (cellDigit (pack k N (0,0))) = 0 :=
    lemma92CounterStackGroupTrace_packed_weight (by simp [IsCounter]) (by simp [val])
  simp [emptySlotStack,slotMass,empty_slot_weight,z]

theorem group_slot_trace (k N : ℕ) (xs : List (ℕ × ℕ))
    (good : ∀ z ∈ xs, IsCounter k z) (cap : (xs.map val).sum ≤ N) :
    GroupSlotTrace k N xs := by
  let t := Nat.clog 2 xs.length
  let padded := xs ++ List.replicate (2^t-xs.length) (0,0)
  have safe : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact good _ h
    · rw [(List.mem_replicate.mp h).2]
      simp [IsCounter]
  have total : (padded.map val).sum ≤ N := by simpa [padded,val] using cap
  refine ⟨?_,slots_sumK k N xs good cap⟩
  intro pre z post split
  change padded = pre ++ z :: post at split
  rw [split] at safe total
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
  let start := emptySlotStack k N t
  let q := pre.foldl (slotsRead k N) start
  have startEq : start = slotsOf t (pipeInit (pack k N (0,0)) t) := (slots_init _ _).symm
  have layout := slots_layout t ((pre.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
    (pipeInit (pack k N (0,0)) t))
  rw [← slots_fold,← startEq] at layout
  have initMass : slotMass k start.1 + slotWeight k start.2 = 0 := lemma92CounterStackGroupTrace_empty_mass _ _ _
  have prefixSafe : ∀ a ∈ pre, IsCounter k a := fun a ha =>
    safe _ (List.mem_append_left _ ha)
  have prefixMass := lemma92CounterStackGroupTrace_running_mass k N pre start prefixSafe (by omega)
  change slotMass k q.1 + slotWeight k q.2 ≤ _ at prefixMass
  have hz := lemma92CounterStackGroupTrace_packed_weight (safe z (by simp)) (by omega : val z ≤ N)
  change SlotPushDomain k N t q _
  exact ⟨layout.1,layout.2.1,layout.2.2, by simp [cellDigit],digit_bounded _, by omega⟩

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingLoop -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_padding_append (pre post : Program) (done : ℕ) :
    PadLoopAt (pre++stackPaddingCode pre.length done++post) pre.length done := by
  let guard := stackPadTest done
  let args := (stackPushOps 32 30 31).map Assignment.instr
  let call := counterStackCode (pre.length+11) pre.length
  have gl : guard.length = 4 := rfl
  have al : args.length = 7 := rfl
  constructor
  · intro j hj
    have h := inline_append pre guard (args++call++post) j (show j < guard.length from hj)
    simpa only [stackPaddingCode,guard,args,call,List.append_assoc] using h
  · intro j hj
    have h := inline_append (pre++guard) args (call++post) j (show j < args.length from hj)
    rw [List.length_append,gl] at h
    simpa only [stackPaddingCode,guard,args,call,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++guard++args) call post j hj
    rw [List.length_append,List.length_append,gl,al] at h
    simpa only [stackPaddingCode,guard,args,call,List.append_assoc] using h

private theorem lemma92StackPaddingLoop_pad_params_transfer {w k base off width depth : ℕ} {c d : Config w}
    (s : PadParameters w k base off width depth c)
    (h : ∀ i ∈ ({30,31,23,25,26,27,28}:Finset ℕ),d.mem i=c.mem i) :
    PadParameters w k base off width depth d :=
  ⟨(congrArg BitVec.toNat (h 30 (by decide))).trans s.start,
   (congrArg BitVec.toNat (h 31 (by decide))).trans s.height,
   (congrArg BitVec.toNat (h 23 (by decide))).trans s.radix,
   (congrArg BitVec.toNat (h 25 (by decide))).trans s.ww,
   (congrArg BitVec.toNat (h 26 (by decide))).trans s.area,
   (congrArg BitVec.toNat (h 27 (by decide))).trans s.field,
   (congrArg BitVec.toNat (h 28 (by decide))).trans s.precision⟩

theorem pad_zero_digit (k N : ℕ) : cellDigit (pack k N (0,0))=1 := by
  simp [cellDigit,pack]

theorem padding_count_le (r : ℕ) : 2^Nat.clog 2 r-r ≤ max 1 r := by
  cases h : Nat.clog 2 r with
  | zero => simp
  | succ t =>
    have lower := Nat.pow_lt_of_lt_clog (b:=2) (x:=r) (y:=t) (by omega)
    have upper := Nat.le_pow_clog (by decide : 1<2) r
    rw [h,pow_succ] at upper
    rw [pow_succ]
    omega

theorem pad_domain_after_children (k N : ℕ) (xs : List (ℕ×ℕ)) (trace : GroupSlotTrace k N xs) :
    let depth := Nat.clog 2 xs.length
    padDomain k N depth (2^depth-xs.length) (xs.foldl (slotsRead k N) (emptySlotStack k N depth)) := by
  let depth := Nat.clog 2 xs.length
  let padded := xs ++ List.replicate (2^depth-xs.length) (0,0)
  let start := emptySlotStack k N depth
  have all (n : ℕ) (pre : List (ℕ×ℕ)) (split : padded=pre++List.replicate n (0,0)) :
      padDomain k N depth n (pre.foldl (slotsRead k N) start) := by
    induction n generalizing pre with
    | zero => trivial
    | succ n ih =>
      have eq := split
      rw [List.replicate_succ] at eq
      constructor
      · simpa only [pad_zero_digit] using trace.1 pre (0,0) (List.replicate n (0,0)) eq
      · have suffix := ih (pre++[(0,0)]) (by simpa [List.append_assoc] using eq)
        simpa [List.foldl_append] using suffix
  exact all _ xs rfl

theorem concrete_padding_loop {Q : Program} {w k N entry done base off depth : ℕ}
    (code : PadLoopAt Q entry done) (ω : ℕ → BitVec w)
    (sign : slotBits k N+1 ≤ w) (safe : 36 ≤ base) (nFit : N < 2^w)
    (countFit : 2*depth < 2^w) (posFit : off+depth*slotBits k N < 2^w)
    (cap : base+(off+depth*slotBits k N)/w+1 < 2^w)
    (n : ℕ) (q : SlotStack) (c : Config w) (pc : c.pc=entry)
    (params : PadParameters w k base off (slotBits k N) depth c)
    (count : (c.mem 34).toNat=n) (signCount : 2*n < 2^w)
    (image : SlotsAt c.mem base off (slotBits k N) (q.1++[q.2]))
    (domain : padDomain k N depth n q) :
    ∃ t, let d := run Q ω c t
      let out := (List.replicate n (0,0)).foldl (slotsRead k N) q
      let last := off+depth*slotBits k N
      let arena := stackSpan w base off last ∪ {32,34,35}
      d.pc=done ∧ SlotsAt d.mem base off (slotBits k N) (out.1++[out.2]) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      PadParameters w k base off (slotBits k N) depth d ∧
      (∀ j,j < off ∨ last+slotBits k N ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      ∀ s ≤ t,(run Q ω c s).written ⊆ c.written∪arena := by
  let width := slotBits k N
  let last := off+depth*width
  let span := stackSpan w base off last
  let ctrl : Finset ℕ := {32,34,35}
  let arena := span ∪ ctrl
  have hw : 0 < w := by omega
  induction n generalizing q c with
  | zero =>
    obtain ⟨p,_,_,i,o,h,keep,wr⟩ := stack_pad_test code.test ω c pc hw count signCount
    simp only [if_true] at p i o h keep wr
    have bits (j : ℕ) : readBit (run Q ω c 3).mem base j=readBit c.mem base j := by
      unfold readBit
      rw [keep]
      have ge := safe.trans (Nat.le_add_right base (j/w))
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
    have next := lemma92StackPaddingLoop_pad_params_transfer params (d:=run Q ω c 3) (fun j hj => keep _ (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj ⊢; omega))
    exact ⟨3,p,slots_same _ image (fun j _ => bits j),i,o,h,next,fun j _=> bits j,
      fun s hs => (run_written_mono Q ω c hs).trans (wr.trans
        (Finset.union_subset_union_right (show ctrl ⊆ arena from Finset.subset_union_right)))⟩
  | succ n ih =>
    obtain ⟨p,one,rem,i,o,h,keep,wr⟩ := stack_pad_test code.test ω c pc hw count signCount
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at p one rem i o h keep wr
    let a := run Q ω c 4
    have paramsA := lemma92StackPaddingLoop_pad_params_transfer params (d:=a) (fun j hj => keep _ (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj ⊢; omega))
    have bitsA (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
      unfold readBit
      rw [keep]
      have ge := safe.trans (Nat.le_add_right base (j/w))
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
    have stepDomain := domain.1
    have site : CounterStackAt Q (a.pc+7) entry := by rw [show a.pc=entry+4 from p]; exact code.push
    obtain ⟨s,result,frame,writes⟩ := concrete_prepared_push ω q.1 q.2 1 off a
      (by rw [show a.pc=entry+4 from p]; exact code.setup) site
      (by decide : 30≤32) (by decide : 30≤30) (by decide : 30≤31)
      one paramsA.start (paramsA.height.trans stepDomain.depth_eq.symm) paramsA.radix
      paramsA.ww paramsA.area paramsA.field paramsA.precision le_rfl sign (by omega) nFit
      (slots_same _ image (fun j _ => bitsA j)) stepDomain.fields (by decide) stepDomain.weight
      (stepDomain.depth_eq ▸ countFit) (stepDomain.depth_eq ▸ posFit) (stepDomain.depth_eq ▸ cap)
    let b := run Q ω a s
    rw [stepDomain.depth_eq] at result frame writes
    have away {j : ℕ} (lo : 30 ≤ j) (hi : j < 36) : j∉span := by
      have lt : j < base+off/w := hi.trans_le (safe.trans (Nat.le_add_right _ _))
      simp only [span,stackSpan,Finset.mem_union,Finset.mem_range,Finset.mem_Icc,not_or]; omega
    have paramsB := lemma92StackPaddingLoop_pad_params_transfer paramsA (d:=b) (by
      intro j hj
      by_cases lo : 30 ≤ j
      · apply frame _ (away lo _)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega
      · apply result.saved
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢; omega)
    have remB : (b.mem 34).toNat=n := (congrArg BitVec.toNat (frame _ (away (by decide) (by decide)))).trans rem
    let next := slotsRead k N q (0,0)
    have stepImage : SlotsAt b.mem base off width (next.1++[next.2]) := by
      simpa only [next,slotsRead,pad_zero_digit] using result.image
    obtain ⟨t,dp,im,di,dout,dc,dparams,dbits,dwr⟩ :=
      ih next b result.pc paramsB remB (by omega) stepImage domain.2
    have full : run Q ω c (4+s+t)=run Q ω b t := by rw [run_add,run_add]
    refine ⟨4+s+t,?_⟩
    dsimp only
    rw [full]
    refine ⟨dp,?_,di.trans (result.input.trans i),dout.trans (result.output.trans o),
      dc.trans (result.coin.trans h),dparams,?_,?_⟩
    · simpa only [List.replicate_succ,List.foldl_cons,next] using im
    · intro j hj
      exact (dbits j hj).trans ((result.outside j hj).trans (bitsA j))
    · have ua : a.written⊆c.written∪arena :=
        wr.trans (Finset.union_subset_union_right Finset.subset_union_right)
      have ub : b.written⊆c.written∪arena := (writes s le_rfl).trans
        (Finset.union_subset ua (Finset.subset_union_left.trans Finset.subset_union_right))
      intro j hj
      apply (run_written_mono Q ω c hj).trans
      rw [full]
      exact (dwr t le_rfl).trans (Finset.union_subset ub Finset.subset_union_right)

end ExactPatternStream.CounterProof
end

/- Stage.ParentLabelEmit -/
section
namespace ExactPatternStream.MachineProof
open SoundProof CounterProof DynBrooks

theorem publish_parent_word {Q : Program} {w σ m i : ℕ}
    (ω : ℕ→BitVec w) (c : Config w) (y : List Bool) (z : ℕ×ℕ) (flag : Bool)
    (code : ∀ j<10,Q[c.pc+j]?=parentPublishOps[j]?.map Assignment.instr)
    (legal : Coded σ m (i+1) (.node y z flag)) (fit : levelBits σ m (i+1)≤ w)
    (occupied : 0<(c.mem 7).toNat) (decoded : decodeDigit (kCnt σ m) (c.mem 7).toNat=z)
    (radix : (c.mem 23).toNat=2^(kCnt σ m+1)) (width : (c.mem 38).toNat=expBits σ m)
    (hash : (c.mem 41).toNat=(BitVec.ofBoolListBE y).toNat) (bit : (c.mem 44).toNat=flag.toNat) :
    let d := run Q ω c 10
    d.pc=c.pc+10 ∧ d.mem 37=packedLabelWord w σ m (i+1) (.node y z flag) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14,16,37}:Finset ℕ),d.mem j=c.mem j) ∧
    d.written=c.written∪{10,11,14,16,37} := by
  have size : (codeLabel σ m (i+1) (.node y z flag)).length≤ w := (code_width legal).trans_le fit
  obtain ⟨hm,he⟩ : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by cases legal; constructor <;> assumption
  let Y := (BitVec.ofBoolListBE y).toNat
  let M := 2^(kCnt σ m+1)
  let E := 2^expBits σ m
  let hashMant := Y*M+z.1
  let body := hashMant*E+z.2
  have value : (packedLabelWord w σ m (i+1) (.node y z flag)).toNat=body*2+flag.toNat := by
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le size]
    exact positive_label_value i y z flag hm he
  have limit : body*2+flag.toNat<2^w := value ▸ (packedLabelWord w σ m (i+1) (.node y z flag)).isLt
  have ebig : hashMant≤ hashMant*E := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have above : hashMant*E≤ body := Nat.le_add_right ..
  have below : Y*M≤ hashMant := Nat.le_add_right ..
  have hw : 0< w := by simp [bCnt,levelBits] at fit; omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have sub : (c.mem 7-1).toNat=(c.mem 7).toNat-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one]; exact occupied),one]
  let mWord := (c.mem 7-1)%c.mem 23
  let eWord := (c.mem 7-1)/c.mem 23
  have mant : mWord.toNat=z.1 := by
    change ((c.mem 7-1)%c.mem 23).toNat=z.1
    rw [BitVec.toNat_umod,sub,radix]
    exact congrArg Prod.fst decoded
  have expo : eWord.toNat=z.2 := by
    change ((c.mem 7-1)/c.mem 23).toNat=z.2
    rw [BitVec.toNat_udiv,sub,radix]
    exact congrArg Prod.snd decoded
  let p := c.mem 41*c.mem 23+mWord
  let b := (p <<< (c.mem 38).toNat)+eWord
  have hashVal : (c.mem 41*c.mem 23).toNat=Y*M := by
    rw [BitVec.toNat_mul,hash,radix]
    exact Nat.mod_eq_of_lt (by change Y*M<2^w; omega)
  have pVal : p.toNat=hashMant := by
    change (c.mem 41*c.mem 23+mWord).toNat=hashMant
    rw [BitVec.toNat_add,hashVal,mant]
    exact Nat.mod_eq_of_lt (show hashMant<2^w by omega)
  have shift : (p <<< (c.mem 38).toNat).toNat=hashMant*E := by
    rw [BitVec.toNat_shiftLeft,pVal,width,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (show hashMant*E<2^w by omega)
  have bVal : b.toNat=body := by
    change ((p <<< (c.mem 38).toNat)+eWord).toNat=body
    rw [BitVec.toNat_add,shift,expo]
    exact Nat.mod_eq_of_lt (show body<2^w by omega)
  have whole : b+b+c.mem 44=packedLabelWord w σ m (i+1) (.node y z flag) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_add,bVal,bit,value,Nat.mod_eq_of_lt (show body+body < 2^w by omega)]
    rw [show body+body=body*2 by omega,Nat.mod_eq_of_lt limit]
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω parentPublishOps c code
  let d := run Q ω c 10
  change d.mem=regEval parentPublishOps c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · change d.mem 37=_
    rw [mem]
    simpa [parentPublishOps,regEval,Assignment.apply,RegOp.eval,b,p,mWord,eWord] using whole
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [parentPublishOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    decide

end ExactPatternStream.MachineProof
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

/- Stage.CounterRecordAlphaField -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader

private theorem lemma92CounterRecordAlphaField_and_bit (w : ℕ) (a b : Bool) :
    bitWord w a &&& bitWord w b = bitWord w (a && b) := by
  cases a <;> cases b <;> simp [bitWord]

private theorem lemma92CounterRecordAlphaField_or_bit (w : ℕ) (a b : Bool) :
    bitWord w a ||| bitWord w b = bitWord w (a || b) := by
  cases a <;> cases b <;> simp [bitWord]

private theorem lemma92CounterRecordAlphaField_neg_bit (w : ℕ) (b : Bool) :
    1 ^^^ bitWord w b = bitWord w (!b) := by cases b <;> simp [bitWord]

theorem counter_alpha_registers {w : ℕ} (m : ℕ→BitVec w) (i : ℕ) (u v x : Label)
    (q : AlphaState) (done spare : Bool)
    (child : m 0=bitWord w (alphaOf x)) (eu : m 1=bitWord w (decide (x=u)))
    (ev : m 2=bitWord w (decide (x=v))) (mark : m 3=bitWord w (decide (x=Label.marker i)))
    (start : m 4=bitWord w (counterAlphaFlags q done spare 0))
    (good : m 5=bitWord w (counterAlphaFlags q done spare 1)) :
    let d := regEval counterAlphaOps m
    let next := alphaRead i u v q x
    d 4=bitWord w (counterAlphaFlags next done spare 0) ∧
    d 5=bitWord w (counterAlphaFlags next done spare 1) ∧
    d 6=bitWord w (counterAlphaFlags next done spare 2) := by
  have answer : regEval counterAlphaOps m 6 = m 4 &&& ((m 5 &&& m 2) ||| m 3) := rfl
  have middle : regEval counterAlphaOps m 5 = (m 4 &&& (m 5 &&& m 1)) ||| ((1 ^^^ m 4) &&& m 0) := rfl
  have present : regEval counterAlphaOps m 4 = 1 := rfl
  dsimp only
  rw [present,middle,answer,child,eu,ev,mark,start,good]
  simp only [lemma92CounterRecordAlphaField_and_bit,lemma92CounterRecordAlphaField_or_bit,lemma92CounterRecordAlphaField_neg_bit]
  cases q with
  | none => simp [counterAlphaFlags,alphaRead,alphaOut,bitWord]
  | some p => cases p; simp [counterAlphaFlags,alphaRead,alphaOut,bitWord,Bool.or_comm]

theorem counter_alpha_block {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< counterAlphaOps.length,Q[c.pc+j]?=counterAlphaOps[j]?.map Assignment.instr)
    (i : ℕ) (u v x : Label) (q : AlphaState) (done spare : Bool)
    (child : c.mem 0=bitWord w (alphaOf x)) (eu : c.mem 1=bitWord w (decide (x=u)))
    (ev : c.mem 2=bitWord w (decide (x=v))) (mark : c.mem 3=bitWord w (decide (x=Label.marker i)))
    (start : c.mem 4=bitWord w (counterAlphaFlags q done spare 0))
    (good : c.mem 5=bitWord w (counterAlphaFlags q done spare 1)) :
    let d := run Q ω c 10
    let next := alphaRead i u v q x
    d.pc=c.pc+10 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.written=c.written∪regCells counterAlphaOps ∧
    d.mem 4=bitWord w (counterAlphaFlags next done spare 0) ∧
    d.mem 5=bitWord w (counterAlphaFlags next done spare 1) ∧
    d.mem 6=bitWord w (counterAlphaFlags next done spare 2) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω counterAlphaOps c code
  refine ⟨pc,inp,out,coin,wr,?_⟩
  change (run Q ω c counterAlphaOps.length).mem 4 = _ ∧
    (run Q ω c counterAlphaOps.length).mem 5 = _ ∧ (run Q ω c counterAlphaOps.length).mem 6 = _
  rw [mem]
  exact counter_alpha_registers c.mem i u v x q done spare child eu ev mark start good

theorem counter_alpha_complete (i : ℕ) (u v : Label) (c : ℕ) (xs : List Label)
    (len : xs.length=c+2) (done spare : Bool) :
    counterAlphaFlags (xs.foldl (alphaRead i u v) none) done spare 2 = alphaGroup i u v c xs :=
  alpha_stream i u v c xs len

end ExactPatternStream.MachineProof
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

theorem packed_alpha_transition {Q : Program} {w σ m i : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (inputs : ∀ j < packedAlphaInputOps.length,Q[c.pc+j]?=packedAlphaInputOps[j]?.map Assignment.instr)
    (update : ∀ j < 10,Q[c.pc+packedAlphaInputOps.length+j]?=counterAlphaOps[j]?.map Assignment.instr)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v) (fit : levelBits σ m i ≤ w)
    (arriving : c.mem 37=packedLabelWord w σ m i x)
    (first : c.mem 44=packedLabelWord w σ m i u) (second : c.mem 45=packedLabelWord w σ m i v)
    (level : (c.mem 40).toNat=i) (size : (c.mem 39).toNat=σ) (width : (c.mem 46).toNat=levelBits σ m i)
    (present : c.mem 4=MachineProof.bitWord w (counterAlphaFlags q done spare 0))
    (good : c.mem 5=MachineProof.bitWord w (counterAlphaFlags q done spare 1)) :
    let ticks := packedAlphaInputOps.length+10
    let d := run Q ω c ticks
    let next := alphaRead i u v q x
    d.pc=c.pc+ticks ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 4=MachineProof.bitWord w (counterAlphaFlags next done spare 0) ∧
    d.mem 5=MachineProof.bitWord w (counterAlphaFlags next done spare 1) ∧
    d.mem 6=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
    ∀ t ≤ ticks,(run Q ω c t).written ⊆ c.written∪Finset.range 11 := by
  let a := run Q ω c packedAlphaInputOps.length
  obtain ⟨loc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω packedAlphaInputOps c inputs
  obtain ⟨flag,eu,ev,marker,p,g⟩ := prepare_packed_alpha c.mem x u v xGood uGood vGood fit
    arriving first second level size width
  change a.mem=regEval packedAlphaInputOps c.mem at mem
  obtain ⟨pc,i',o',coin',used,n4,n5,n6⟩ := counter_alpha_block Q ω a
    (by rw [show a.pc=c.pc+packedAlphaInputOps.length from loc]; exact update) i u v x q done spare
    (mem ▸ flag) (mem ▸ eu) (mem ▸ ev) (mem ▸ marker) (mem ▸ p.trans present) (mem ▸ g.trans good)
  have initial : a.written ⊆ c.written∪Finset.range 11 := writes.le.trans (Finset.union_subset_union_right
    (by decide : regCells packedAlphaInputOps ⊆ Finset.range 11))
  have final := used.le.trans (Finset.union_subset initial ((by decide : regCells counterAlphaOps ⊆ Finset.range 11).trans
    Finset.subset_union_right))
  dsimp only
  rw [run_add]
  refine ⟨pc.trans (congrArg (·+10) loc),i'.trans inp,o'.trans out,coin'.trans coin,n4,n5,n6,?_⟩
  intro t ht
  exact (run_written_mono Q ω c ht).trans (by rw [run_add]; exact final)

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

theorem reachable_counter_arrival {σ : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) →
      let g := L.c+2
      let i := r%g
      let xs := payloadCounterInputs σ P.length L S A (r/g)
      let z := cntOf σ P.length (Z[r]).2.label
      i< xs.length ∧ xs.length≤ g ∧ xs[i]?=some z ∧ xs=xs.take i++z::xs.drop (i+1) ∧
        IsCounter (kCnt σ P.length) z ∧ val z≤ T.length ∧
        (∀ a∈xs, IsCounter (kCnt σ P.length) a) ∧ (xs.map val).sum≤ T.length := by
  intro L S A side Z r live g i xs z
  obtain ⟨valid,size,elt,cut⟩ := aligned_child_cut (fun a : Bool×ParseTree=> cntOf σ P.length a.2.label)
    Z g r (by dsimp [g]; omega) live
  change xs=xs.take i++z::xs.drop (i+1) at cut
  have dom := reachable_payload_domain P T seed hm hmn hn j hj (r/g) S A side
  change (∀ a∈xs, IsCounter (kCnt σ P.length) a) ∧ (xs.map val).sum≤ T.length at dom
  have mass := dom.2
  rw [cut] at mass
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at mass
  refine ⟨valid,size,elt,cut,dom.1 z ?_,by omega,dom⟩
  nth_rw 1 [cut]
  simp

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterFixedTrace -/
section
namespace ExactPatternStream.CounterProof

theorem fixed_depth_push_domain (k N t : ℕ) (xs : List (ℕ×ℕ))
    (valid : ∀ z∈xs, IsCounter k z) (mass : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length≤ t) :
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    ∀ pre z post, padded=pre++z::post →
      SlotPushDomain k N t (pre.foldl (slotsRead k N) (emptySlotStack k N t))
        (cellDigit (pack k N z)) := by
  intro padded pre z post split
  have cap := (Nat.le_pow_clog (by decide : 1<2) xs.length).trans
    (Nat.pow_le_pow_right (by decide) deep)
  have len : padded.length=2^t := by simp [padded]; omega
  have legal : ∀ y∈padded, IsCounter k y := by
    intro y member
    rcases List.mem_append.mp member with h|h
    · exact valid _ h
    · rw [(List.mem_replicate.mp h).2]; simp [IsCounter]
  have total : (padded.map val).sum≤ N := by simpa [padded,val] using mass
  have trace := (group_slot_trace k N padded legal total).1
  simp only [len,Nat.clog_pow _ _ (by decide : 1<2),Nat.sub_self,List.replicate_zero,
    List.append_nil] at trace
  exact trace pre z post split

end ExactPatternStream.CounterProof
end

/- Stage.StackChildPush -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_child_append (pre post : Program) (ret mant expo : ℕ) :
    let Q := pre++stackChildCode pre.length ret mant expo++post
    (∀ j < 4,Q[pre.length+j]?=(stackChildOps mant expo)[j]?.map Assignment.instr) ∧
    (∀ j < 7,Q[pre.length+4+j]?=(stackPushOps 32 30 31)[j]?.map Assignment.instr) ∧
    CounterStackAt Q (pre.length+11) ret := by
  let enc := (stackChildOps mant expo).map Assignment.instr
  let args := (stackPushOps 32 30 31).map Assignment.instr
  let call := counterStackCode (pre.length+11) ret
  have el : enc.length = 4 := rfl
  have al : args.length = 7 := rfl
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have h := inline_append pre enc (args++call++post) j (show j < enc.length from hj)
    simpa only [stackChildCode,enc,args,call,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++enc) args (call++post) j (show j < args.length from hj)
    rw [List.length_append,el] at h
    simpa only [stackChildCode,enc,args,call,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++enc++args) call post j hj
    rw [List.length_append,List.length_append,el,al] at h
    simpa only [stackChildCode,enc,args,call,List.append_assoc] using h

theorem stack_child_encode {Q : Program} {w k N mant expo : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (z : ℕ×ℕ)
    (site : ∀ j < 4,Q[c.pc+j]?=(stackChildOps mant expo)[j]?.map Assignment.instr)
    (m : (c.mem mant).toNat=z.1) (e : (c.mem expo).toNat=z.2) (sep : mant ≠ 32)
    (radix : (c.mem 23).toNat=2^(k+1)) (good : IsCounter k z) (mass : val z ≤ N)
    (width : slotBits k N ≤ w) (hw : 0 < w) :
    let d := run Q ω c 4
    d.pc=c.pc+4 ∧ (d.mem 32).toNat=cellDigit (pack k N z) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j, j≠14 → j≠32 → d.mem j=c.mem j) ∧ d.written=c.written ∪ {14,32} := by
  have encoded := congrArg (fun p : ℕ×ℕ => 1+(p.1+2^(k+1)*p.2)) (unpack_pack good mass)
  change cellDigit (pack k N z)=1+(z.1+2^(k+1)*z.2) at encoded
  have fit := (digit_bounded (pack k N z)).trans_le (Nat.pow_le_pow_right (by decide) width)
  rw [encoded] at fit
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω (stackChildOps mant expo) c site
  let d := run Q ω c 4
  change d.mem=regEval (stackChildOps mant expo) c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · change (d.mem 32).toNat=_
    rw [mem,encoded]
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    simp [stackChildOps,regEval,Assignment.apply,RegOp.eval,sep,
      BitVec.toNat_mul,BitVec.toNat_add,m,e,radix,one,
      Nat.mod_eq_of_lt (show 2^(k+1)*z.2 < 2^w by omega),
      Nat.mod_eq_of_lt (show 2^(k+1)*z.2+z.1 < 2^w by omega),
      Nat.mod_eq_of_lt (show 2^(k+1)*z.2+z.1+1 < 2^w by omega)] <;> omega
  · intro j j14 j32
    change d.mem j=_
    rw [mem]
    simp [stackChildOps,regEval,Assignment.apply,Function.update_of_ne,j14,j32]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    change ([32,32,14,32] : List ℕ).toFinset={14,32}
    decide

set_option maxHeartbeats 800000 in

theorem push_real_child {Q : Program} {w k N base off ret mant expo : ℕ}
    (ω : ℕ → BitVec w) (q : SlotStack) (z : ℕ×ℕ) (c : Config w)
    (encode : ∀ j < 4,Q[c.pc+j]?=(stackChildOps mant expo)[j]?.map Assignment.instr)
    (setup : ∀ j < 7,Q[c.pc+4+j]?=(stackPushOps 32 30 31)[j]?.map Assignment.instr)
    (code : CounterStackAt Q (c.pc+11) ret)
    (m : (c.mem mant).toNat=z.1) (e : (c.mem expo).toNat=z.2) (sep : mant≠32)
    (start : (c.mem 30).toNat=off) (height : (c.mem 31).toNat=q.1.length)
    (radix : (c.mem 23).toNat=2^(k+1)) (ww : (c.mem 25).toNat=w)
    (area : (c.mem 26).toNat=base) (field : (c.mem 27).toNat=slotBits k N)
    (prec : (c.mem 28).toNat=k) (good : IsCounter k z) (mass : val z≤ N)
    (sign : slotBits k N+1 ≤ w) (safe : 33 ≤ base) (nFit : N<2^w)
    (image : SlotsAt c.mem base off (slotBits k N) (q.1++[q.2]))
    (digits : ∀ x∈q.1,x < 2^slotBits k N)
    (budget : slotMass k q.1+slotWeight k q.2+slotWeight k (cellDigit (pack k N z)) ≤ N)
    (countFit : 2*q.1.length < 2^w) (cursorFit : off+q.1.length*slotBits k N < 2^w)
    (heapFit : base+(off+q.1.length*slotBits k N)/w+1 < 2^w) :
    ∃ t, let d := run Q ω c t
      let last := off+q.1.length*slotBits k N
      let out := slotsRead k N q z
      d.pc=ret ∧ SlotsAt d.mem base off (slotBits k N) (out.1++[out.2]) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j,j < off ∨ last+slotBits k N ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      (∀ x∈({23,25,26,27,28}:Finset ℕ), d.mem x=c.mem x) ∧
      (∀ x∉insert 32 (stackSpan w base off last), d.mem x=c.mem x) ∧
      ∀ s ≤ t,(run Q ω c s).written ⊆ c.written ∪ insert 32 (stackSpan w base off last) := by
  obtain ⟨pc,digit,i,o,h,keep,writes⟩ := stack_child_encode ω c z encode m e sep radix good mass
    (by omega) (by omega)
  let a := run Q ω c 4
  have heapEq (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
    unfold readBit
    have hi := safe.trans (Nat.le_add_right base (j/w))
    rw [keep _ (by omega) (by omega)]
  obtain ⟨t,runPush,frame,charge⟩ := concrete_prepared_push ω q.1 q.2 (cellDigit (pack k N z)) off a
    (by rw [show a.pc=c.pc+4 from pc]; exact setup) (by rw [show a.pc=c.pc+4 from pc]; exact code)
    (by decide : 30≤32) (by decide : 30≤30) (by decide : 30≤31) digit
    ((congrArg BitVec.toNat (keep 30 (by decide) (by decide))).trans start)
    ((congrArg BitVec.toNat (keep 31 (by decide) (by decide))).trans height)
    ((congrArg BitVec.toNat (keep 23 (by decide) (by decide))).trans radix)
    ((congrArg BitVec.toNat (keep 25 (by decide) (by decide))).trans ww)
    ((congrArg BitVec.toNat (keep 26 (by decide) (by decide))).trans area)
    ((congrArg BitVec.toNat (keep 27 (by decide) (by decide))).trans field)
    ((congrArg BitVec.toNat (keep 28 (by decide) (by decide))).trans prec)
    le_rfl sign (by omega) nFit (slots_same _ image (fun j _=> heapEq j)) digits
    (by simp [cellDigit]) budget countFit cursorFit heapFit
  let span := stackSpan w base off (off+q.1.length*slotBits k N)
  have small : 14 ∈ span := Finset.mem_union_left _ (Finset.mem_range.mpr (by decide))
  have used : ({14,32} : Finset ℕ) ⊆ insert 32 span := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_insert_of_mem small
    · exact Finset.mem_insert_self ..
  have control : a.written ⊆ c.written ∪ insert 32 span := by
    change (run Q ω c 4).written ⊆ _
    rw [writes]
    exact Finset.union_subset_union_right used
  have total : (run Q ω a t).written ⊆ c.written ∪ insert 32 span := (charge t le_rfl).trans
    (Finset.union_subset control ((Finset.subset_insert 32 span).trans Finset.subset_union_right))
  refine ⟨4+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨runPush.pc,runPush.image,runPush.input.trans i,runPush.output.trans o,runPush.coin.trans h,
    fun j hj=>(runPush.outside j hj).trans (heapEq j),?_,?_,?_⟩
  · intro x hx
    apply (runPush.saved x hx).trans
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact keep x (by omega) (by omega)
  · intro x hx
    simp only [Finset.mem_insert,not_or] at hx
    exact (frame x hx.2).trans (keep x (fun eq => hx.2 (eq ▸ small)) hx.1)
  · intro j hj
    apply (run_written_mono Q ω c hj).trans
    rw [run_add]
    exact total

end ExactPatternStream.CounterProof
end

/- Stage.CounterArrivalCall -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof DynBrooks MachineProof PackedRAM

theorem push_arriving_counter_framed (framed : Bool) {σ w base off ret mant expo : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) (pre post : Program)
    (tape : ℕ→BitVec w) (safe : 33≤ base) (sep : mant≠32) :
    ArrivalCounterCall base off ret mant expo P T seed j pre post tape framed := by
  unfold ArrivalCounterCall
  intro Q L g depth n k width last S A side Z r hr i xs z state c pc mantissa exponent
    params image sign nFit countFit cursorFit heapFit
  obtain ⟨hi,capacity,element,cut,good,mass,valid,total⟩ :=
    reachable_counter_arrival P T seed hm hmn hn j hj S A side r hr
  change xs[i]?=some z at element
  change i< xs.length at hi
  change xs=xs.take i++z::xs.drop (i+1) at cut
  let zeros := List.replicate (2^depth-xs.length) ((0,0) : ℕ×ℕ)
  have cutPadded : xs++zeros=xs.take i++z::(xs.drop (i+1)++zeros) := by
    calc
      _ = (xs.take i++z::xs.drop (i+1))++zeros := congrArg (·++zeros) cut
      _ = _ := by simp [List.append_assoc]
  have domain := fixed_depth_push_domain k n depth xs valid total
    (Nat.clog_mono_right 2 capacity) (xs.take i) z (xs.drop (i+1)++zeros) cutPadded
  change SlotPushDomain k n depth (state i) (cellDigit (pack k n z)) at domain
  obtain ⟨encode,args,code⟩ := stack_child_append pre post ret mant expo
  obtain ⟨t,loc,next,inp,out,coin,bits,saved,frame,used⟩ :=
    push_real_child (Q:=Q) (w:=w) (k:=k) (N:=n) (base:=base) (off:=off) (ret:=ret)
      (mant:=mant) (expo:=expo) tape (state i) z c (by simpa only [pc] using encode)
      (by simpa only [pc] using args) (by simpa only [pc] using code)
      mantissa exponent sep params.start (params.height.trans domain.depth_eq.symm) params.radix
      params.ww params.area params.field params.precision good mass sign safe nFit image
      domain.fields domain.weight (domain.depth_eq.symm ▸ countFit)
      (domain.depth_eq.symm ▸ cursorFit) (domain.depth_eq.symm ▸ heapFit)
  have update : state (i+1)=slotsRead k n (state i) z := by
    have elt := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans element)
    simp [state,List.take_succ_eq_append_getElem hi,elt,List.foldl_append]
  rw [domain.depth_eq] at bits frame used
  exact ⟨t,loc,by rw [update]; exact next,inp,out,coin,by cases framed <;> first | exact frame | exact ⟨⟨bits,saved⟩,frame⟩,used⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.StackRootLabelDecode -/
section
namespace ExactPatternStream.MachineProof
open SoundProof DynBrooks

theorem packed_root_counter {w σ m : ℕ} {x : Label} (legal : Coded σ m 0 x)
    (alphabet : 0 < σ) (fit : levelBits σ m 0 ≤ w) :
    let q := (packedLabelWord w σ m 0 x).toNat/σ
    q+1 < 2^w ∧ 1/(q+1)=(cntOf σ m x).1 ∧ (cntOf σ m x).2=0 := by
  have cap : σ+2 ≤ 2^w := (Nat.le_pow_clog (by decide) (σ+2)).trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show Nat.clog 2 (σ+2) ≤ w from fit))
  have three : 3 < 2^w := by
    have w2 : 1 < w := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    exact (show 3 < 2^2 by decide).trans_le (Nat.pow_le_pow_right (by decide) w2)
  dsimp only
  cases legal with
  | raw ha =>
    rw [packed_raw_label w σ m _ ha,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt ha]
    refine ⟨by omega,?_,?_⟩ <;> simp [cntOf,roundK,Nat.log_one_right]
  | guard =>
    have b : σ < 2^(levelBits σ m 0) :=
      (show σ < σ+2 by omega).trans_le (Nat.le_pow_clog (by decide) _)
    have guardWord : (packedLabelWord w σ m 0 .guard).toNat=σ := by
      rw [packedLabelWord,BitVec.toNat_setWidth_of_le ((code_width (Coded.guard (σ:=σ) (m:=m))).trans_le fit)]
      exact PackedRAM.decode_reversed_test_bits b
    rw [guardWord,Nat.div_self alphabet]
    refine ⟨by omega,?_,?_⟩ <;> simp [cntOf,roundK,Nat.log_one_right]
  | marker =>
    have b : σ+1 < 2^(levelBits σ m 0) :=
      (show σ+1 < σ+2 by omega).trans_le (Nat.le_pow_clog (by decide) _)
    have marker : (packedLabelWord w σ m 0 (.marker 0)).toNat=σ+1 := by
      rw [packedLabelWord,BitVec.toNat_setWidth_of_le ((code_width (Coded.marker 0)).trans_le fit)]
      exact PackedRAM.decode_reversed_test_bits b
    rw [marker]
    have lo : 1≤(σ+1)/σ := (Nat.le_div_iff_mul_le alphabet).mpr (by omega)
    have hi : (σ+1)/σ<3 := (Nat.div_lt_iff_lt_mul alphabet).mpr (by omega)
    exact ⟨by omega,Nat.div_eq_of_lt (by omega),rfl⟩

theorem decode_root_counter {Q : Program} {w σ m : ℕ} {x : Label}
    (ω : ℕ → BitVec w) (c : Config w) (legal : Coded σ m 0 x)
    (alphabet : 0 < σ) (fit : levelBits σ m 0 ≤ w)
    (site : ∀ j < 5,Q[c.pc+j]?=rootCounterOps[j]?.map Assignment.instr)
    (label : c.mem 37=packedLabelWord w σ m 0 x) (size : (c.mem 39).toNat=σ) :
    let d := run Q ω c 5
    d.pc=c.pc+5 ∧ (d.mem 10).toNat=(cntOf σ m x).1 ∧ (d.mem 11).toNat=(cntOf σ m x).2 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14}:Finset ℕ),d.mem j=c.mem j) ∧
    d.written=c.written∪{10,11,14} := by
  obtain ⟨bound,mant,expo⟩ := packed_root_counter legal alphabet fit
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω rootCounterOps c site
  let d := run Q ω c 5
  change d.mem=regEval rootCounterOps c.mem at mem
  have hw : 0< w := by
    by_contra! h
    have eq : w=0 := by omega
    have z := (c.mem 39).isLt
    rw [show (c.mem 39).toNat=σ from size,eq] at z
    omega
  have one := BitVec.toNat_one hw
  refine ⟨pc,?_,?_,inp,out,coin,?_,?_⟩
  · change (d.mem 10).toNat=_
    rw [mem]
    simpa [rootCounterOps,regEval,Assignment.apply,RegOp.eval,label,size,one,
      BitVec.toNat_udiv,Nat.mod_eq_of_lt bound] using mant
  · change (d.mem 11).toNat=_
    rw [mem,expo]
    simp [rootCounterOps,regEval,Assignment.apply,RegOp.eval]
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [rootCounterOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    decide

end ExactPatternStream.MachineProof
end

/- Stage.StackCallbackDecode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof

theorem decode_callback_counter {Q : Program} {w σ m level : ℕ} {x : Label}
    (ω : ℕ → BitVec w) (c : Config w) (legal : Coded σ m level x)
    (alphabet : 0 < σ) (fit : levelBits σ m level ≤ w)
    (site : ∀ j < (callbackCounterOps level).length,
      Q[c.pc+j]?=(callbackCounterOps level)[j]?.map Assignment.instr)
    (label : c.mem 37=packedLabelWord w σ m level x) (size : (c.mem 39).toNat=σ)
    (width : (c.mem 38).toNat=expBits σ m) (radix : (c.mem 23).toNat=2^(kCnt σ m+1)) :
    let clocks := (callbackCounterOps level).length
    let d := run Q ω c clocks
    d.pc=c.pc+clocks ∧ (d.mem 10).toNat=(cntOf σ m x).1 ∧ (d.mem 11).toNat=(cntOf σ m x).2 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉counterDecodeCells,d.mem j=c.mem j) ∧
    d.written⊆c.written∪counterDecodeCells := by
  cases level with
  | zero =>
    obtain ⟨pc,mant,exp,inp,out,coin,frame,writes⟩ :=
      decode_root_counter ω c legal alphabet fit site label size
    have cells : ({10,11,14}:Finset ℕ)⊆counterDecodeCells := by decide
    exact ⟨pc,mant,exp,inp,out,coin,fun j hj=> frame j (fun h=> hj (cells h)),
      writes.le.trans (Finset.union_subset_union_right cells)⟩
  | succ i =>
    obtain ⟨pc,mant,exp,inp,out,coin,frame,writes⟩ :=
      decode_positive_counter ω c legal fit site label width radix
    exact ⟨pc,mant,exp,inp,out,coin,frame,writes.le⟩

end ExactPatternStream.MachineProof
end

/- Stage.CounterDispatchDecode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM SoundProof

theorem dispatch_callback_counter {Q : Program} {w σ m level entry : ℕ} {x : Label}
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (code : ∀ j < 15, Q[entry+j]?=(counterDispatchCode entry)[j]?)
    (legal : Coded σ m level x) (alphabet : 0 < σ) (fit : levelBits σ m level ≤ w)
    (lev : (c.mem 40).toNat=level) (signed : 2*level < 2^w) (hw : 0 < w)
    (label : c.mem 37=packedLabelWord w σ m level x) (size : (c.mem 39).toNat=σ)
    (width : (c.mem 38).toNat=expBits σ m) (radix : (c.mem 23).toNat=2^(kCnt σ m+1)) :
    let clocks := if level=0 then 8 else 10
    let d := run Q ω c clocks
    d.pc=entry+15 ∧ (d.mem 10).toNat=(cntOf σ m x).1 ∧ (d.mem 11).toNat=(cntOf σ m x).2 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i ∉ counterDecodeCells,d.mem i=c.mem i) ∧
    ∀ t ≤ clocks, (run Q ω c t).written ⊆ c.written∪counterDecodeCells := by
  let a := c.assign 14 1
  let b := a.assign 15 (c.mem 40-1)
  have e0 : step Q ω c=a := by
    have h : Q[entry]?=some (.one 14) := code 0 (by decide)
    rw [step,pc,h]
  have pcA : a.pc=entry+1 := by simp [a,Config.assign,pc]
  have e1 : step Q ω a=b := by
    have h : Q[entry+1]?=some (.sub 15 40 14) := code 1 (by decide)
    rw [step,pcA,h]
    rfl
  have pcB : b.pc=entry+2 := by simp [b,Config.assign,pcA]
  have run2 : run Q ω c 2=b := by
    change run Q ω c (0+1+1)=_
    rw [run_succ,run_succ,run_zero,e0,e1]
  have guard : (b.mem 15).msb=decide (level=0) := by
    simpa only [b,Config.assign,Function.update_self,lev] using
      header_zero_test hw (c.mem 40) (by rwa [lev])
  have test : Q[entry+2]?=some (.bltz 15 (entry+10)) := code 2 (by decide)
  let atBranch : Config w := {b with pc:=if level=0 then entry+10 else entry+3}
  have run3 : run Q ω c 3=atBranch := by
    change run Q ω c (2+1)=_
    rw [run_succ,run2,step,pcB,test]
    by_cases z : level=0 <;> simp [guard,atBranch,z]
  have bMem (i : ℕ) (hi : i ∉ counterDecodeCells) : atBranch.mem i=c.mem i := by
    have n14 : i ≠ 14 := fun h => hi (h ▸ (by decide : 14 ∈ counterDecodeCells))
    have n15 : i ≠ 15 := fun h => hi (h ▸ (by decide : 15 ∈ counterDecodeCells))
    simp [atBranch,b,a,Config.assign,Function.update_of_ne,n14,n15]
  have bWrites : atBranch.written ⊆ c.written∪counterDecodeCells := by
    change insert 15 (insert 14 c.written) ⊆ _
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by decide),
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by decide),Finset.subset_union_left⟩⟩
  have image := (bMem 37 (by decide)).trans label
  have alpha := (congrArg BitVec.toNat (bMem 39 (by decide))).trans size
  have hwidth := (congrArg BitVec.toNat (bMem 38 (by decide))).trans width
  have hr := (congrArg BitVec.toNat (bMem 23 (by decide))).trans radix
  cases level with
  | zero =>
    have atRoot : atBranch.pc=entry+10 := rfl
    have rootSite (j : ℕ) (hj : j < 5) :
        Q[atBranch.pc+j]?=rootCounterOps[j]?.map Assignment.instr := by
      rw [atRoot,Nat.add_assoc,code (10+j) (by omega)]
      interval_cases j <;> rfl
    obtain ⟨loc,mant,expo,inp,out,coin,frame,writes⟩ := decode_callback_counter ω atBranch
      legal alphabet fit rootSite image alpha hwidth hr
    have full : run Q ω c 8=run Q ω atBranch 5 := by
      change run Q ω c (3+5)=_; rw [run_add,run3]
    simp only [if_true,full]
    exact ⟨loc,mant,expo,inp,out,coin,fun i hi=>(frame i hi).trans (bMem i hi),
      fun t ht=>(run_written_mono Q ω c ht).trans (by
        rw [full]
        exact writes.trans (Finset.union_subset bWrites Finset.subset_union_right))⟩
  | succ i =>
    have atPositive : atBranch.pc=entry+3 := rfl
    have posSite (j : ℕ) (hj : j < 6) :
        Q[atBranch.pc+j]?=positiveCounterOps[j]?.map Assignment.instr := by
      rw [atPositive,Nat.add_assoc,code (3+j) (by omega)]
      interval_cases j <;> rfl
    obtain ⟨loc,mant,expo,inp,out,coin,frame,writes⟩ := decode_callback_counter ω atBranch
      legal alphabet fit posSite image alpha hwidth hr
    let s := run Q ω atBranch 6
    have atJump : s.pc=entry+9 := loc
    have jump : Q[entry+9]?=some (.jmp (entry+15)) := code 9 (by decide)
    have full : run Q ω c 10={s with pc:=entry+15} := by
      change run Q ω c ((3+6)+1)=_; rw [run_succ,run_add,run3]
      change step Q ω s=_
      rw [step,atJump,jump]
    simp only [Nat.succ_ne_zero,if_false,full]
    exact ⟨by trivial,mant,expo,inp,out,coin,fun j hj=>(frame j hj).trans (bMem j hj),
      fun t ht=>(run_written_mono Q ω c ht).trans (by
        rw [full]
        exact writes.trans (Finset.union_subset bWrites Finset.subset_union_right))⟩

end ExactPatternStream.MachineProof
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

theorem push_arriving_label_framed (framed : Bool) {σ w base off ret : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) (pre post : Program)
    (tape : ℕ→BitVec w) (safe : 33≤ base) :
    PackedArrivalSpec w base off ret P T seed j pre post tape framed := by
  unfold PackedArrivalSpec
  intro L decoder prePush Q g depth n k width last S A side Z r hr i xs state c pc word ew size lev fit clock
    params image sign nFit countFit cursorFit heapFit
  let clocks := if L.i=0 then 8 else 10
  let d := run Q tape c clocks
  let span := insert 32 (stackSpan w base off last)
  have small : counterDecodeCells ⊆ Finset.range 30 := by decide
  have cells : counterDecodeCells ⊆ span :=
    small.trans (Finset.subset_union_left.trans (Finset.subset_insert ..))
  have placement : ∀ l<15, Q[pre.length+l]?=decoder[l]? := by
    intro l hl
    have h := inline_append pre decoder (stackChildCode prePush.length ret 10 11++post) l
      (show l< decoder.length from hl)
    simpa only [Q,prePush,List.append_assoc] using h
  have legal := arriving_label_coded P T seed hm j hj S A side r hr
  have alphabet : 0< σ := Nat.lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have dims := dimensions (seededF seed) (rawStr P) (rawStr T) j hj.le
  have level : L.i=j := dims.1
  have top : topIndex (seededBuild P T seed)≤ P.length+2 := by
    simpa [seededBuild,rawStr] using dims.2.1
  have signed : 2*L.i<2^w := by rw [level]; omega
  obtain ⟨pcD,mant,exp,inp,out,coin,frame,charge⟩ :=
    dispatch_callback_counter tape c pc placement legal alphabet fit lev signed (by omega)
      word size ew params.radix
  have ready : d.pc=prePush.length := by simpa [prePush,show decoder.length=15 from rfl] using pcD
  have writes := charge clocks le_rfl
  have pars : PadParameters w k base off width depth d := by
    constructor
    · exact (congrArg BitVec.toNat (frame 30 (by decide))).trans params.start
    · exact (congrArg BitVec.toNat (frame 31 (by decide))).trans params.height
    · exact (congrArg BitVec.toNat (frame 23 (by decide))).trans params.radix
    · exact (congrArg BitVec.toNat (frame 25 (by decide))).trans params.ww
    · exact (congrArg BitVec.toNat (frame 26 (by decide))).trans params.area
    · exact (congrArg BitVec.toNat (frame 27 (by decide))).trans params.field
    · exact (congrArg BitVec.toNat (frame 28 (by decide))).trans params.precision
  have bitFrame (l : ℕ) : readBit d.mem base l=readBit c.mem base l := by
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (l%w))
    apply frame
    intro h
    have lt : base+l/w<30 := Finset.mem_range.mp (small h)
    exact (Nat.not_lt_of_ge ((by omega : 30≤ base).trans (Nat.le_add_right base (l/w)))) lt
  have imageD : SlotsAt d.mem base off width ((state i).1++[(state i).2]) := slots_same _ image (fun l _=> bitFrame l)
  obtain ⟨t,loc,next,iol,ool,cl,⟨extra,keep⟩,used⟩ := push_arriving_counter_framed true P T seed hm hmn hn
    j hj prePush post tape safe (by decide : 10≠32) S A side r hr d ready mant exp pars imageD
    sign nFit countFit cursorFit heapFit
  have kept (x : ℕ) (hx : x∉span) : (run Q tape d t).mem x=c.mem x :=
    (keep x hx).trans (frame x (fun h=> hx (cells h)))
  have more : ArrivalBitFrame c (run Q tape d t) base off last width := by
    refine ⟨fun l hl=>(extra.1 l hl).trans (bitFrame l),fun i hi=>(extra.2 i hi).trans (frame i ?_)⟩
    exact Finset.disjoint_left.mp (by decide : Disjoint ({23,25,26,27,28}:Finset ℕ) counterDecodeCells) hi
  refine ⟨clocks+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨loc,next,iol.trans inp,ool.trans out,cl.trans coin,
    by cases framed <;> first | exact kept | exact ⟨more,kept⟩,?_⟩
  intro s hs
  apply (run_written_mono Q tape c hs).trans
  rw [run_add]
  exact (used t le_rfl).trans (Finset.union_subset (writes.trans (Finset.union_subset_union_right cells))
    Finset.subset_union_right)

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedPackedAlpha -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SoundProof GroupReader CompletenessProof PackedRAM

private theorem lemma92EmittedPackedAlpha_emitted_parent_alpha {σ m : ℕ} (seed : Seeds σ m) {L D : Level}
    (adj : Adjacent (seededF seed) L D) (S : List ParseTree) (A : List Bool) (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T))
    (q : ℕ) (emitted : q < parents.length) :
    alphaOf parents[q].label=alphaGroup L.i L.u L.v L.c (counterChildLabels L S A q) := by
  let Z := payload S A L.i L.w L.u L.c L.v
  have hp : parents=chunks (parentNode (seededF seed) L.i L.u L.v L.c) Z (L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact adj.next.pat
    · exact adj.next.txt
  subst parents
  simp only [chunks,List.getElem_map,List.getElem_range,parentNode,seededF,ParseTree.label,alphaOf,counterChildLabels,Z]

theorem closing_alpha_state {σ : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (hm : 1 ≤ P.length)
    (j : ℕ) (active : j < topIndex (seededBuild P T seed)) :
    let B := seededBuild P T seed
    let L := lvl B j
    let D := lvl B (j+1)
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
      ∀ q, (emitted : q < parents.length) →
      let xs := counterChildLabels L S A q
      let x := xs.getD (L.c+1) default
      let state := (xs.take (L.c+1)).foldl (alphaRead L.i L.u L.v) none
      ∀ done spare, Coded σ P.length L.i x ∧ Coded σ P.length L.i L.u ∧ Coded σ P.length L.i L.v ∧
      counterAlphaFlags (alphaRead L.i L.u L.v state x) done spare 2=alphaOf parents[q].label := by
  intro B L D S A parents side q emitted xs x state done spare
  let Z := payload S A L.i L.w L.u L.c L.v
  have adj : Adjacent (seededF seed) L D := adjacent (seededF seed) (rawStr P) (rawStr T) j active
  have len := (emitted_counter_group_length adj σ P.length q S A parents side).2.mpr emitted
  have full : xs.length=L.c+2 := by simpa only [xs,counterChildLabels,payloadCounterInputs,List.length_map] using len
  have last : L.c+1 < xs.length := by omega
  have get : x=xs[L.c+1] := by simp only [x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem last,Option.getD_some]
  obtain ⟨pair,inside,eqn⟩ := List.mem_map.mp (get ▸ List.getElem_mem last : x ∈ xs)
  have member : pair ∈ Z := List.mem_of_mem_drop (List.mem_of_mem_take inside)
  obtain ⟨r,hr,item⟩ := List.mem_iff_getElem.mp member
  have xGood := arriving_label_coded P T seed hm j active S A
    (side.imp (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)) r hr
  change Coded σ P.length L.i Z[r].2.label at xGood
  rw [item,eqn] at xGood
  obtain ⟨uGood,vGood⟩ := trained_labels_coded P T seed hm j active
  have split : xs=xs.take (L.c+1)++[x] := by
    have eq := List.take_succ_eq_append_getElem last
    rw [show L.c+1+1=xs.length from full.symm,List.take_length] at eq
    exact get ▸ eq
  have finalFlag := counter_alpha_complete L.i L.u L.v L.c xs full done spare
  have fold : xs.foldl (alphaRead L.i L.u L.v) none=alphaRead L.i L.u L.v state x := by
    conv_lhs => rw [split,List.foldl_append]
    rfl
  rw [fold,←lemma92EmittedPackedAlpha_emitted_parent_alpha seed adj S A parents side q emitted] at finalFlag
  exact ⟨xGood,uGood,vGood,finalFlag⟩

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

/- Stage.CounterAlphaFooter -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM GroupReader CounterProof

theorem alpha_footer_image (q : AlphaState) (done spare : Bool) :
    List.ofFn (counterAlphaFlags q done spare)=counterField 5 (alphaFooterDigit q done spare) := by
  cases q with
  | none => cases done <;> cases spare <;> rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> cases done <;> cases spare <;> rfl

theorem alpha_footer_fit (q : AlphaState) (done spare : Bool) :
    alphaFooterDigit q done spare < 32 := by
  have a := Bool.toNat_le (counterAlphaFlags q done spare 0)
  have b := Bool.toNat_le (counterAlphaFlags q done spare 1)
  have c := Bool.toNat_le (counterAlphaFlags q done spare 2)
  have d := Bool.toNat_le done
  have e := Bool.toNat_le spare
  unfold alphaFooterDigit; omega

private theorem lemma92CounterAlphaFooter_footer_hi (q : AlphaState) (done spare : Bool) :
    alphaFooterDigit q done spare/8=done.toNat+2*spare.toNat := by
  have a := Bool.toNat_le (counterAlphaFlags q done spare 0)
  have b := Bool.toNat_le (counterAlphaFlags q done spare 1)
  have c := Bool.toNat_le (counterAlphaFlags q done spare 2)
  unfold alphaFooterDigit; omega

theorem unpack_alpha_footer {w : ℕ} (mem : ℕ → BitVec w) (q : AlphaState) (done spare : Bool)
    (hw : 0 < w) (incoming : (mem 7).toNat=alphaFooterDigit q done spare) :
    let d:=regEval unpackAlphaOps mem
    d 47=mem 7 ∧ d 4=bitWord w (counterAlphaFlags q done spare 0) ∧
    d 5=bitWord w (counterAlphaFlags q done spare 1) := by
  let d:=regEval unpackAlphaOps mem
  have unit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have bit (b : Bool) : (bitWord w b).toNat=b.toNat := by cases b <;> simp [bitWord,hw]
  have a := Bool.toNat_le (counterAlphaFlags q done spare 0)
  have b := Bool.toNat_le (counterAlphaFlags q done spare 1)
  have low : alphaFooterDigit q done spare%2=(counterAlphaFlags q done spare 0).toNat := by
    unfold alphaFooterDigit; omega
  have next : alphaFooterDigit q done spare/2%2=(counterAlphaFlags q done spare 1).toNat := by
    unfold alphaFooterDigit; omega
  refine ⟨show (mem 7 ||| mem 7)=mem 7 from BitVec.or_self,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    change (mem 7 &&& 1).toNat=_
    rw [BitVec.toNat_and,unit,Nat.and_one_is_mod,incoming,low,bit]
  · apply BitVec.eq_of_toNat_eq
    change ((mem 7 >>> (1:BitVec w).toNat) &&& 1).toNat=_
    rw [BitVec.toNat_and,unit,Nat.and_one_is_mod,BitVec.toNat_ushiftRight,incoming,Nat.shiftRight_eq_div_pow]
    exact next.trans (bit _).symm

theorem repack_alpha_footer {w : ℕ} (mem : ℕ → BitVec w) (q next : AlphaState) (done spare : Bool)
    (wide : 5 ≤ w) (old : (mem 47).toNat=alphaFooterDigit q done spare)
    (f0 : mem 4=bitWord w (counterAlphaFlags next done spare 0))
    (f1 : mem 5=bitWord w (counterAlphaFlags next done spare 1))
    (f2 : mem 6=bitWord w (counterAlphaFlags next done spare 2)) :
    (regEval repackAlphaOps mem 15).toNat=alphaFooterDigit next done spare := by
  let high := mem 47 >>> (((1:BitVec w)+1+1).toNat)
  let put (a b : BitVec w) := a+a+b
  change (put (put (put high (mem 6)) (mem 5)) (mem 4)).toNat=_
  have wide' : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  have shift : (((1:BitVec w)+1+1).toNat)=3 := by
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
    simp only [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1 < 2^w by omega),
      Nat.mod_eq_of_lt (show 1+1+1 < 2^w by omega)]
  have up : high=BitVec.ofNat w (done.toNat+2*spare.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have b := Bool.toNat_le done
    have c := Bool.toNat_le spare
    rw [show high=(mem 47 >>> ((1:BitVec w)+1+1).toNat) from rfl,shift,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,old,show 2^3=8 from rfl,lemma92CounterAlphaFooter_footer_hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have bit (b : Bool) : bitWord w b=BitVec.ofNat w b.toNat := by cases b <;> rfl
  have eq (a b : ℕ) : put (BitVec.ofNat w a) (BitVec.ofNat w b)=BitVec.ofNat w (2*a+b) := by
    simp only [put,←BitVec.ofNat_add,two_mul]
  rw [up,f0,f1,f2,bit,bit,bit,eq,eq,eq,BitVec.toNat_ofNat]
  have arithmetic : 2*(2*(2*(done.toNat+2*spare.toNat)+(counterAlphaFlags next done spare 2).toNat)+
      (counterAlphaFlags next done spare 1).toNat)+(counterAlphaFlags next done spare 0).toNat =
      alphaFooterDigit next done spare := by unfold alphaFooterDigit; omega
  rw [arithmetic,Nat.mod_eq_of_lt ((alpha_footer_fit ..).trans_le wide')]

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterAddress -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof

theorem alpha_footer_address {Q : Program} {w k base off width depth : ℕ}
    (tape : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < 9,Q[c.pc+j]?=alphaFooterAddressOps[j]?.map Assignment.instr)
    (params : PadParameters w k base off width depth c)
    (space : 5 ≤ w) (bound : off+(depth+1)*width < 2^w) :
    let d:=run Q tape c 9
    d.pc=c.pc+9 ∧ (d.mem 1).toNat=off+(depth+1)*width ∧ (d.mem 2).toNat=w ∧
    (d.mem 3).toNat=base ∧ (d.mem 4).toNat=5 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ ({1,2,3,4,8}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{1,2,3,4,8} := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q tape alphaFooterAddressOps c site
  let d := run Q tape c 9
  change d.mem=regEval alphaFooterAddressOps c.mem at mem
  have ofNat {i n : ℕ} (equal : (c.mem i).toNat=n) : c.mem i=BitVec.ofNat w n := by rw [←equal]; simp
  have idx : (d.mem 1).toNat=off+(depth+1)*width := by
    rw [mem]; change ((c.mem 31+1)*c.mem 27+c.mem 30).toNat=_
    rw [ofNat params.height,ofNat params.field,ofNat params.start,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.add_comm ((depth+1)*width) off,Nat.mod_eq_of_lt bound]
  have word : (d.mem 2).toNat=w := by rw [mem]; change (c.mem 25 ||| c.mem 25).toNat=w; simpa using params.ww
  have heap : (d.mem 3).toNat=base := by rw [mem]; change (c.mem 26 ||| c.mem 26).toNat=base; simpa using params.area
  have size : (d.mem 4).toNat=5 := by
    rw [mem]; change (((1:BitVec w)+1)+(1+1)+1).toNat=5
    have big : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) space
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
    simp only [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1 < 2^w by omega),
      Nat.mod_eq_of_lt (show 1+1+(1+1) < 2^w by omega),Nat.mod_eq_of_lt (show 1+1+(1+1)+1 < 2^w by omega)]
  dsimp only
  refine ⟨pc,idx,word,heap,size,inp,out,coin,?_,wr.trans (congrArg (c.written ∪ ·)
    (by decide : regCells alphaFooterAddressOps=({1,2,3,4,8}:Finset ℕ)))⟩
  intro j h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rw [show (run Q tape c 9).mem=regEval alphaFooterAddressOps c.mem from mem]
  simp [alphaFooterAddressOps,regEval,Assignment.apply,Function.update_of_ne,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterRead -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof

theorem read_alpha_footer {Q : Program} {w k base off width depth : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 30,Q[c.pc+j]?=alphaFooterReadCode[j]?)
    (params : PadParameters w k base off width depth c) (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let pos := off+(depth+1)*width
    pos < 2^w → base+pos/w+1 < 2^w →
    HeaderImage c base pos (List.ofFn (counterAlphaFlags q done spare)) →
    let d := run Q tape c 30
    d.pc=c.pc+30 ∧ d.mem 4=bitWord w (counterAlphaFlags q done spare 0) ∧
    d.mem 5=bitWord w (counterAlphaFlags q done spare 1) ∧ (d.mem 47).toNat=alphaFooterDigit q done spare ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ insert 47 (Finset.range 11), d.mem j=c.mem j) ∧
    ∀ t ≤ 30,(run Q tape c t).written ⊆ c.written∪insert 47 (Finset.range 11) := by
  intro pos cursor cap image
  let touched := insert 47 (Finset.range 11)
  let a := run Q tape c 9
  have setup (j : ℕ) (hj : j < 9) : Q[c.pc+j]?=alphaFooterAddressOps[j]?.map Assignment.instr := by
    rw [site j (by omega)]
    simp only [alphaFooterReadCode,List.append_assoc,List.getElem?_append_left
      (show j < (alphaFooterAddressOps.map Assignment.instr).length from hj),List.getElem?_map]
  obtain ⟨loc,offset,words,addr,field,inA,outA,coinA,memA,writesA⟩ :=
    alpha_footer_address tape c setup params wide cursor
  have middle (j : ℕ) (hj : j < 16) : Q[c.pc+9+j]?=getFieldCode[j]? := by
    rw [Nat.add_assoc,site (9+j) (by omega)]
    interval_cases j <;> rfl
  let digit := alphaFooterDigit q done spare
  have physical : HeaderImage c base pos (counterFields 5 [digit]) := by
    simpa only [counterFields,List.flatMap_cons,List.flatMap_nil,List.append_nil,alpha_footer_image] using image
  have orig := (counter_fields_image c [digit]).mp physical
  have slots : SlotsAt a.mem base pos 5 [digit] := by
    apply slots_same _ orig
    intro j _
    unfold readBit
    rw [memA]
    have lo := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  let b := run Q tape a 16
  obtain ⟨pcB,inB,outB,coinB,bits,memB,writesB⟩ := inline_packed_field_read middle tape a loc (by omega) wide
    offset words addr field (by omega) cap
  have store : (b.mem 7).toNat=digit := by
    have read := slot_read_exact [] slots (alpha_footer_fit q done spare) _ bits
    have big : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    rw [show b.mem 7=BitVec.ofNat w digit from read,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((alpha_footer_fit q done spare).trans_le big)]
  have tail (j : ℕ) (hj : j < 5) : Q[b.pc+j]?=unpackAlphaOps[j]?.map Assignment.instr := by
    rw [show b.pc=c.pc+25 from pcB,Nat.add_assoc,site (25+j) (by omega)]
    interval_cases j <;> rfl
  obtain ⟨pcD,mem,inD,outD,coinD,wr⟩ := reg_circuit Q tape unpackAlphaOps b tail
  let d := run Q tape b 5
  change d.mem=regEval unpackAlphaOps b.mem at mem
  obtain ⟨keep,first,second⟩ := unpack_alpha_footer b.mem q done spare (by omega) store
  have total : run Q tape c 30=d := by change run Q tape c (9+(16+5))=_; rw [run_add,run_add]
  have sA : ({1,2,3,4,8}:Finset ℕ) ⊆ touched := by decide
  have sB : getFieldCells ⊆ touched := by decide
  have ba := (writesB 16 le_rfl).trans (Finset.union_subset
    (writesA.le.trans (Finset.union_subset_union_right sA)) (sB.trans Finset.subset_union_right))
  have all := wr.le.trans (Finset.union_subset ba
    ((by decide : regCells unpackAlphaOps ⊆ touched).trans Finset.subset_union_right))
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+5) pcB),mem ▸ first,mem ▸ second,mem ▸ (congrArg BitVec.toNat keep).trans store,
    inD.trans (inB.trans inA),outD.trans (outB.trans outA),coinD.trans (coinB.trans coinA),?_,?_⟩
  · intro j hj
    have ge : 11 ≤ j := Nat.le_of_not_gt (fun h=> hj (Finset.mem_insert_of_mem (Finset.mem_range.mpr h)))
    have n47 : j ≠ 47 := by intro h; subst j; exact hj (Finset.mem_insert_self ..)
    rw [mem]
    simp [unpackAlphaOps,regEval,Assignment.apply,Function.update_of_ne,n47,
      show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 8 by omega]
    exact (memB j (fun h=> hj (sB h))).trans (memA j (fun h=> hj (sA h)))
  · intro t ht
    exact (run_written_mono Q tape c ht).trans (by rw [total]; exact all)

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterWrite -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof

theorem alpha_reg_keep {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    {i : ℕ} (away : i ∉ regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at away
    exact (ih (a.apply mem) away.2).trans (Function.update_of_ne away.1 _ _)

theorem write_alpha_footer {Q : Program} {w k base off width depth : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (q next : AlphaState) (done spare : Bool)
    (site : ∀ j < 45,Q[c.pc+j]?=alphaFooterWriteCode[j]?)
    (params : PadParameters w k base off width depth c) (safe : 48 ≤ base) (wide : 5 ≤ w)
    (old : (c.mem 47).toNat=alphaFooterDigit q done spare)
    (f0 : c.mem 4=bitWord w (counterAlphaFlags next done spare 0))
    (f1 : c.mem 5=bitWord w (counterAlphaFlags next done spare 1))
    (f2 : c.mem 6=bitWord w (counterAlphaFlags next done spare 2)) :
    let pos := off+(depth+1)*width
    pos < 2^w → base+pos/w+1 < 2^w →
    let d := run Q tape c 45
    d.pc=c.pc+45 ∧ HeaderImage d base pos (List.ofFn (counterAlphaFlags next done spare)) ∧
    (∀ j,j < pos ∨ pos+5 ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ putFieldCells base pos w,d.mem j=c.mem j) ∧
    ∀ t ≤ 45,(run Q tape c t).written ⊆ c.written∪putFieldCells base pos w := by
  intro pos cursor cap
  let a := run Q tape c 10
  have enc (j : ℕ) (hj : j < 10) : Q[c.pc+j]?=repackAlphaOps[j]?.map Assignment.instr := by
    rw [site j (by omega)]
    simp only [alphaFooterWriteCode,List.append_assoc,List.getElem?_append_left
      (show j < (repackAlphaOps.map Assignment.instr).length from hj),List.getElem?_map]
  obtain ⟨pcA,mem,inp,out,coin,writes⟩ := reg_circuit Q tape repackAlphaOps c enc
  change a.mem=regEval repackAlphaOps c.mem at mem
  have pack : (a.mem 15).toNat=alphaFooterDigit next done spare := by rw [mem]; exact repack_alpha_footer c.mem q next done spare wide old f0 f1 f2
  have keepA (j : ℕ) (lo : 16 ≤ j) : a.mem j=c.mem j := by
    rw [mem]; apply alpha_reg_keep
    exact fun h=>(Nat.not_lt_of_ge lo) (Finset.mem_range.mp ((by decide : regCells repackAlphaOps ⊆ Finset.range 16) h))
  have atA (j : ℕ) (lo : 16 ≤ j) : (a.mem j).toNat=(c.mem j).toNat := congrArg BitVec.toNat (keepA j lo)
  have parm : PadParameters w k base off width depth a :=
    ⟨(atA 30 (by decide)).trans params.start,(atA 31 (by decide)).trans params.height,
     (atA 23 (by decide)).trans params.radix,(atA 25 (by decide)).trans params.ww,
     (atA 26 (by decide)).trans params.area,(atA 27 (by decide)).trans params.field,
     (atA 28 (by decide)).trans params.precision⟩
  have addr (j : ℕ) (hj : j < 9) : Q[a.pc+j]?=alphaFooterAddressOps[j]?.map Assignment.instr := by
    rw [show a.pc=c.pc+10 from pcA,Nat.add_assoc,site (10+j) (by omega)]
    interval_cases j <;> rfl
  obtain ⟨pcB,index,word,area,field,inB,outB,coinB,memB,wrB⟩ :=
    alpha_footer_address tape a addr parm wide cursor
  let b := run Q tape a 9
  have pcB' : b.pc=c.pc+19 := pcB.trans (congrArg (·+9) pcA)
  have tail (j : ℕ) (hj : j < 26) : Q[c.pc+19+j]?=putFieldCode[j]? := by
    rw [Nat.add_assoc,site (19+j) (by omega),alphaFooterWriteCode,List.getElem?_append_right
      (show (repackAlphaOps.map Assignment.instr ++ alphaFooterAddressOps.map Assignment.instr).length ≤ 19+j from Nat.le_add_right 19 j)]
    simp only [show (repackAlphaOps.map Assignment.instr ++ alphaFooterAddressOps.map Assignment.instr).length=19 from rfl,Nat.add_sub_cancel_left]
  obtain ⟨stop,inD,outD,coinD,bits,keepD,used⟩ := inline_packed_field_store tail tape b pcB' (by omega) wide
    index word area field (by omega) cap
  let d := run Q tape b 26
  have val15 : (b.mem 15).toNat=alphaFooterDigit next done spare :=
    (congrArg BitVec.toNat (memB 15 (by decide))).trans pack
  have low (j : ℕ) (lo : 16 ≤ j) : b.mem j=c.mem j := by
    apply (memB j ?_).trans (keepA j lo)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have heap (j : ℕ) : readBit b.mem base j=readBit c.mem base j := by
    unfold readBit; rw [low _ ((by omega : 16 ≤ base).trans (Nat.le_add_right base (j/w)))]
  have total : run Q tape c 45=d := by change run Q tape c (10+(9+26))=_; rw [run_add,run_add]
  have sA : regCells repackAlphaOps ⊆ putFieldCells base pos w :=
    (by decide : regCells repackAlphaOps ⊆ Finset.range 16).trans Finset.subset_union_left
  have sB : ({1,2,3,4,8}:Finset ℕ) ⊆ putFieldCells base pos w :=
    (by decide : ({1,2,3,4,8}:Finset ℕ) ⊆ Finset.range 16).trans Finset.subset_union_left
  have wr := wrB.le.trans (Finset.union_subset (writes.le.trans (Finset.union_subset_union_right sA))
    (sB.trans Finset.subset_union_right))
  have all := (used 26 le_rfl).trans (Finset.union_subset wr Finset.subset_union_right)
  dsimp only
  rw [total]
  refine ⟨stop,?_,?_,inD.trans (inB.trans inp),outD.trans (outB.trans out),coinD.trans (coinB.trans coin),?_,?_⟩
  · rw [alpha_footer_image]
    intro j hj
    have inside : j < 5 := by simpa only [counterField,List.length_ofFn] using hj
    rw [bits,if_pos (by omega),Nat.add_sub_cancel_left]
    change (b.mem 15).toNat.testBit j=_
    simp only [val15,counterField,List.getElem?_ofFn,dif_pos inside,Option.getD_some]
  · intro j outside
    rw [bits,if_neg (by omega)]; exact heap j
  · intro j away
    have lo : 16 ≤ j := Nat.le_of_not_gt (fun h=> away (Finset.mem_union_left _ (Finset.mem_range.mpr h)))
    exact (keepD j away).trans (low j lo)
  · intro t ht
    exact (run_written_mono Q tape c ht).trans (by rw [total]; exact all)

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaRecordUpdate -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof SoundProof

private theorem lemma92CounterAlphaRecordUpdate_alpha_phase {Q : Program} {entry : ℕ} (pre block post : Program)
    (site : ∀ j < (pre++block++post).length,Q[entry+j]?=(pre++block++post)[j]?) :
    ∀ j < block.length,Q[entry+pre.length+j]?=block[j]? := by
  intro j hj
  rw [Nat.add_assoc,site _ (by simp only [List.length_append]; omega),inline_append pre block post j hj]

theorem alpha_record_update {Q : Program} {w k base off width depth σ m i : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 111,Q[c.pc+j]?=alphaRecordCode[j]?) (params : PadParameters w k base off width depth c)
    (safe : 48 ≤ base) (wide : 5 ≤ w) (xGood : Coded σ m i x) (uGood : Coded σ m i u)
    (vGood : Coded σ m i v) (fit : levelBits σ m i ≤ w)
    (arriving : c.mem 37=packedLabelWord w σ m i x) (first : c.mem 44=packedLabelWord w σ m i u)
    (second : c.mem 45=packedLabelWord w σ m i v) (level : (c.mem 40).toNat=i)
    (size : (c.mem 39).toNat=σ) (len : (c.mem 46).toNat=levelBits σ m i) :
    let pos := off+(depth+1)*width
    let next := alphaRead i u v q x
    pos < 2^w → base+pos/w+1 < 2^w → HeaderImage c base pos (List.ofFn (counterAlphaFlags q done spare)) →
    let d := run Q tape c 111
    d.pc=c.pc+111 ∧ d.mem 44=bitWord w (counterAlphaFlags next done spare 2) ∧
    HeaderImage d base pos (List.ofFn (counterAlphaFlags next done spare)) ∧
    (∀ j,j < pos ∨ pos+5 ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ insert 44 (insert 47 (putFieldCells base pos w)),d.mem j=c.mem j) ∧
    ∀ t ≤ 111,(run Q tape c t).written ⊆ c.written∪insert 44 (insert 47 (putFieldCells base pos w)) := by
  intro pos next cursor cap image
  let read := alphaFooterReadCode
  let pm := packedAlphaInputOps.map Assignment.instr
  let cm := counterAlphaOps.map Assignment.instr
  let ship : Program := [.bor 44 6 6]
  let store := alphaFooterWriteCode
  have rl : read.length=30 := rfl
  have pl : pm.length=25 := rfl
  have layout : alphaRecordCode=read++pm++cm++ship++store := by simp [alphaRecordCode,read,pm,cm,ship,store,List.map_append,List.append_assoc]
  have slice (pre block post : Program) (eqn : pre++block++post=alphaRecordCode) :=
    lemma92CounterAlphaRecordUpdate_alpha_phase (Q:=Q) (entry:=c.pc) pre block post (fun j hj=> by rw [eqn] at hj ⊢; exact site j hj)
  have rs := slice [] read (pm++cm++ship++store) (by simpa [List.append_assoc] using layout.symm)
  have ps := slice read pm (cm++ship++store) (by simpa [List.append_assoc] using layout.symm)
  have cs := slice (read++pm) cm (ship++store) (by simpa [List.append_assoc] using layout.symm)
  have sh := slice (read++pm++cm) ship store (by exact layout.symm)
  have ws := slice (read++pm++cm++ship) store [] (by simpa using layout.symm)
  let a := run Q tape c 30
  obtain ⟨pcA,start,good,old,inA,outA,coinA,frameA,writeA⟩ :=
    read_alpha_footer tape c q done spare rs params safe wide cursor cap image
  have outsideA (j : ℕ) (h : j ∉ insert 47 (Finset.range 11)) : a.mem j=c.mem j := frameA j h
  have prep : ∀ j < packedAlphaInputOps.length,Q[a.pc+j]?=packedAlphaInputOps[j]?.map Assignment.instr := by
    intro j hj
    rw [show a.pc=c.pc+30 from pcA]
    simpa only [rl,pm,List.getElem?_map] using ps j (show j < pm.length by simpa [pm] using hj)
  have steps : ∀ j < 10,Q[a.pc+packedAlphaInputOps.length+j]?=counterAlphaOps[j]?.map Assignment.instr := by
    intro j hj
    rw [show a.pc=c.pc+30 from pcA]
    rw [show packedAlphaInputOps.length=25 from rfl]
    simpa only [List.length_append,rl,pl,cm,List.getElem?_map] using cs j (show j < cm.length from hj)
  let ops := packedAlphaInputOps++counterAlphaOps
  let b := run Q tape a 35
  obtain ⟨pcB,inB,outB,coinB,f0,f1,f2,wrB⟩ := packed_alpha_transition tape a x u v q done spare prep steps
    xGood uGood vGood fit ((outsideA 37 (by decide)).trans arriving)
    ((outsideA 44 (by decide)).trans first) ((outsideA 45 (by decide)).trans second)
    ((congrArg BitVec.toNat (outsideA 40 (by decide))).trans level)
    ((congrArg BitVec.toNat (outsideA 39 (by decide))).trans size)
    ((congrArg BitVec.toNat (outsideA 46 (by decide))).trans len) start good
  have both := slice read (ops.map Assignment.instr) (ship++store) (by simp [ops,alphaRecordCode,read,ship,store,List.append_assoc])
  have installed (j : ℕ) (hj : j < ops.length) : Q[a.pc+j]?=ops[j]?.map Assignment.instr := by
    rw [show a.pc=c.pc+30 from pcA]
    simpa only [rl,List.getElem?_map] using both j (by simpa only [List.length_map] using hj)
  have mem := (reg_circuit Q tape ops a installed).2.1
  change b.mem=regEval ops a.mem at mem
  have after (j : ℕ) (ge : 11 ≤ j) : b.mem j=a.mem j := by
    rw [mem]
    apply alpha_reg_keep
    exact fun h=>(Nat.not_lt_of_ge ge) (Finset.mem_range.mp ((by decide : regCells ops ⊆ Finset.range 11) h))
  have restore (j : ℕ) (ge : 11 ≤ j) (away : j ∉ insert 47 (Finset.range 11)) : b.mem j=c.mem j :=
    (after j ge).trans (outsideA j away)
  have r (j : ℕ) (ge : 11 ≤ j) (away : j ∉ insert 47 (Finset.range 11)) : (b.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (restore j ge away)
  have parm : PadParameters w k base off width depth b :=
    ⟨(r 30 (by decide) (by decide)).trans params.start,(r 31 (by decide) (by decide)).trans params.height,
    (r 23 (by decide) (by decide)).trans params.radix,(r 25 (by decide) (by decide)).trans params.ww,
    (r 26 (by decide) (by decide)).trans params.area,(r 27 (by decide) (by decide)).trans params.field,
    (r 28 (by decide) (by decide)).trans params.precision⟩
  have loc : b.pc=c.pc+65 := pcB.trans (congrArg (·+35) pcA)
  let e := b.assign 44 (b.mem 6)
  have copy : step Q tape b=e := by
    have inst : Q[c.pc+65]?=some (.bor 44 6 6) := sh 0 (by decide)
    rw [step,loc,inst]
    simp [e]
  have pcE : e.pc=c.pc+66 := by change b.pc+1=_; rw [loc]
  have sameE (j : ℕ) (hj : j ≠ 44) : e.mem j=b.mem j := Function.update_of_ne hj _ _
  have nE (j : ℕ) (hj : j ≠ 44) : (e.mem j).toNat=(b.mem j).toNat := congrArg BitVec.toNat (sameE j hj)
  have parmE : PadParameters w k base off width depth e :=
    ⟨(nE 30 (by decide)).trans parm.start,(nE 31 (by decide)).trans parm.height,
     (nE 23 (by decide)).trans parm.radix,(nE 25 (by decide)).trans parm.ww,
     (nE 26 (by decide)).trans parm.area,(nE 27 (by decide)).trans parm.field,
     (nE 28 (by decide)).trans parm.precision⟩
  have placed (j : ℕ) (hj : j < 45) : Q[e.pc+j]?=alphaFooterWriteCode[j]? := by rw [pcE]; exact ws j hj
  obtain ⟨pcD,flags,exterior,inD,outD,coinD,frameD,wrD⟩ := write_alpha_footer tape e q next done spare
    placed parmE safe wide ((nE 47 (by decide)).trans ((congrArg BitVec.toNat (after 47 (by decide))).trans old))
    ((sameE 4 (by decide)).trans f0) ((sameE 5 (by decide)).trans f1) ((sameE 6 (by decide)).trans f2) cursor cap
  let touched := insert 44 (insert 47 (putFieldCells base pos w))
  have fieldIn : putFieldCells base pos w ⊆ touched := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have low : Finset.range 11 ⊆ putFieldCells base pos w :=
    (Finset.range_mono (by decide : 11 ≤ 16)).trans Finset.subset_union_left
  have incl : insert 47 (Finset.range 11) ⊆ touched := (Finset.insert_subset_insert _ low).trans (Finset.subset_insert ..)
  have wa := (writeA 30 le_rfl).trans (Finset.union_subset_union_right incl)
  have wb := (wrB 35 le_rfl).trans (Finset.union_subset wa (low.trans (fieldIn.trans Finset.subset_union_right)))
  have we : e.written ⊆ c.written∪touched := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),wb⟩
  have all := (wrD 45 le_rfl).trans (Finset.union_subset we (fieldIn.trans Finset.subset_union_right))
  have total : run Q tape c 111=run Q tape e 45 := by
    change run Q tape c (30+(35+(45+1)))=_
    rw [run_add,run_add,run_succ_first,show step Q tape (run Q tape a 35)=e from copy]
  have away : 44 ∉ putFieldCells base pos w := by
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    have address := safe.trans (Nat.le_add_right base (pos/w))
    omega
  have e44 : e.mem 44=b.mem 6 := by simp [e,Config.assign]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+45) pcE),(frameD 44 away).trans (e44.trans f2),flags,?_,inD.trans (inB.trans inA),outD.trans (outB.trans outA),
    coinD.trans (coinB.trans coinA),?_,?_⟩
  · intro j hj
    apply (exterior j hj).trans
    unfold readBit
    have ge := safe.trans (Nat.le_add_right base (j/w))
    rw [sameE _ (by omega),restore _ (by omega) (by simp only [Finset.mem_insert,Finset.mem_range,not_or]; omega)]
  · intro j hj
    have ne : j ∉ insert 47 (Finset.range 11) := fun h=> hj (incl h)
    have ge : 11 ≤ j := Nat.le_of_not_gt (fun h=> ne (Finset.mem_insert_of_mem (Finset.mem_range.mpr h)))
    have n44 : j ≠ 44 := by intro eqn; subst j; exact hj (Finset.mem_insert_self ..)
    exact (frameD j (fun h=> hj (fieldIn h))).trans ((sameE j n44).trans (restore j ge ne))
  · intro t ht
    exact (run_written_mono Q tape c ht).trans (by rw [total]; exact all)

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaPayload -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader ImplementationProof SoundProof

theorem update_alpha_payload {Q : Program} {w σ m n i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 153,Q[a.pc+j]?=alphaPayloadCode[j]?)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let k := kCnt σ m
    let h := countHashBits σ m i count
    let bits := levelBits σ m i
    let width := slotBits k n
    let depth := Nat.clog 2 (count+2)
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r t : Fin (count+2)) (slots : List ℕ),
      slots.length=depth+1 →
      let recordHead := counterRecordPrefix h bits count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
      let bank := start+recordHead.length
      let foot := bank+(depth+1)*width
      let head := recordHead++counterFields width slots
      let next := alphaRead i u v q x
      PadParameters w k base bank width depth a →
      bits ≤ w → foot < 2^w → base+foot/w+1 < 2^w →
      HeaderImage a base start (head++List.ofFn (counterAlphaFlags q done spare)) →
      a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
      a.mem 10=BitVec.ofNat w depth → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
      a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
      a.mem 37=packedLabelWord w σ m i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
      let d := run Q tape a 153
      d.pc=a.pc+153 ∧ d.mem 44=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
      HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
      (∀ j,j < foot ∨ foot+5 ≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ (d.mem 46).toNat=bits ∧
      (∀ j ∉ putFieldCells base foot w∪({44,45,46,47}:Finset ℕ),d.mem j=a.mem j) ∧
      ∀ s ≤ 153,(run Q tape a s).written ⊆ a.written∪(putFieldCells base foot w∪{44,45,46,47}) := by
  intro k h bits width depth first second seed hash tr r t slots sz recordHead bank foot head next
    params bitFit cursor cap image ptr word heap atDepth scale root labelWidth arriving alphabet level
  let b := run Q tape a 42
  have firstCode (j : ℕ) (hj : j < 42) : Q[a.pc+j]?=trainedRecordCode[j]? := by
    rw [site j (by omega),alphaPayloadCode,List.getElem?_append_left (show j < trainedRecordCode.length from hj)]
  have secondCode (j : ℕ) (hj : j < 111) : Q[a.pc+42+j]?=alphaRecordCode[j]? := by
    rw [Nat.add_assoc,site (42+j) (by omega),alphaPayloadCode,List.getElem?_append_right
      (show trainedRecordCode.length ≤ 42+j from Nat.le_add_right 42 j)]
    simp only [show trainedRecordCode.length=42 from rfl,Nat.add_sub_cancel_left]
  have prefixSize := counter_record_prefix_length h bits count seed hash
    (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
  change recordHead.length=_ at prefixSize
  have less : start+2*h+bits ≤ foot := by
    have low : 2*h+bits ≤ recordHead.length := by omega
    exact (show start+2*h+bits ≤ bank by dsimp only [bank]; omega).trans (Nat.le_add_right bank _)
  have endCap := (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right less) base) 1).trans_lt cap
  obtain ⟨pcB,uAt,vAt,wAt,inB,outB,coinB,keepB,wrB⟩ := read_trained_record (base:=base) (start:=start)
    tape a u v firstCode uGood vGood (by omega) (by omega) seed hash tr r t
    (counterFields width slots++List.ofFn (counterAlphaFlags q done spare))
    (by simpa only [head,List.append_assoc] using image) bitFit (less.trans_lt cursor) endCap
    ptr word heap atDepth scale root labelWidth
  have atB (j : ℕ) (h : j ∉ (Finset.range 11∪{44,45,46}:Finset ℕ)) :
      (b.mem j).toNat=(a.mem j).toNat := congrArg BitVec.toNat (keepB j h)
  have pb : PadParameters w k base bank width depth b :=
    ⟨(atB 30 (by decide)).trans params.start,(atB 31 (by decide)).trans params.height,
    (atB 23 (by decide)).trans params.radix,(atB 25 (by decide)).trans params.ww,
    (atB 26 (by decide)).trans params.area,(atB 27 (by decide)).trans params.field,
    (atB 28 (by decide)).trans params.precision⟩
  have untouched (j : ℕ) : readBit b.mem base j=readBit a.mem base j := by
    unfold readBit
    rw [keepB]
    have ge := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have endHead : start+head.length=foot := by
    simp only [head,bank,foot,List.length_append,counter_fields_length,sz,Nat.add_assoc]
  obtain ⟨oldHead,oldFlags⟩ := (header_image_append_iff a head _).mp image
  rw [endHead] at oldFlags
  have flagsAt : HeaderImage b base foot (List.ofFn (counterAlphaFlags q done spare)) :=
    fun j hi => (untouched _).trans (oldFlags j hi)
  obtain ⟨pcD,flag,flags,ext,inD,outD,coinD,keepD,wrD⟩ := alpha_record_update tape b x u v q done spare
    (by rw [show b.pc=a.pc+42 from pcB]; exact secondCode) pb safe wide xGood uGood vGood bitFit
    ((keepB 37 (by decide)).trans arriving) uAt vAt ((atB 40 (by decide)).trans level)
    ((atB 39 (by decide)).trans alphabet) wAt cursor cap flagsAt
  let d := run Q tape b 111
  have outer (j : ℕ) (away : j < foot ∨ foot+5 ≤ j) : readBit d.mem base j=readBit a.mem base j :=
    (ext j away).trans (untouched j)
  have newImage : HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) := by
    apply (header_image_append_iff d head _).mpr
    constructor
    · intro j hj
      exact (outer _ (.inl (endHead ▸ Nat.add_lt_add_left hj start))).trans (oldHead j hj)
    · rw [endHead]; exact flags
  let arena := putFieldCells base foot w∪({44,45,46,47}:Finset ℕ)
  have lo : Finset.range 11 ⊆ putFieldCells base foot w :=
    (Finset.range_mono (by decide : 11 ≤ 16)).trans Finset.subset_union_left
  have bCells : (Finset.range 11∪{44,45,46}:Finset ℕ) ⊆ arena :=
    Finset.union_subset (lo.trans Finset.subset_union_left)
      ((by decide : ({44,45,46}:Finset ℕ) ⊆ {44,45,46,47}).trans Finset.subset_union_right)
  have dCells : insert 44 (insert 47 (putFieldCells base foot w)) ⊆ arena :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by decide),Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (by decide),Finset.subset_union_left⟩⟩
  have bCharge := (wrB 42 le_rfl).trans (Finset.union_subset_union_right bCells)
  have dCharge := (wrD 111 le_rfl).trans (Finset.union_subset bCharge (dCells.trans Finset.subset_union_right))
  have widthKept : (d.mem 46).toNat=bits := by
    apply (congrArg BitVec.toNat (keepD 46 ?_)).trans wAt
    change 46 ∉ insert 44 (insert 47 (putFieldCells base foot w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    have high := safe.trans (Nat.le_add_right base (foot/w))
    omega
  dsimp only
  rw [show 153=42+111 by rfl,run_add]
  refine ⟨pcD.trans (congrArg (·+111) pcB),flag,newImage,outer,inD.trans inB,outD.trans outB,coinD.trans coinB,widthKept,
    fun j hj=>(keepD j (fun h=> hj (dCells h))).trans (keepB j (fun h=> hj (bCells h))),?_⟩
  intro s hs
  exact (run_written_mono Q tape a hs).trans (by rw [run_add]; exact dCharge)

end ExactPatternStream.CounterProof
end

/- Stage.AlphaHashGuard -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader ImplementationProof SoundProof

private theorem lemma92AlphaHashGuard_copy_hash_pair {Q : Program} {w : ℕ} (tape : ℕ→BitVec w) (c : Config w)
    (d e x y : ℕ) (separate : e≠d) (readable : y≠d)
    (code : ∀ j<2,Q[c.pc+j]?=(lemma92AlphaHashGuard_hashPairCopy d e x y)[j]?.map Assignment.instr) :
    let a := run Q tape c 2
    a.pc=c.pc+2 ∧ a.mem d=c.mem x ∧ a.mem e=c.mem y ∧ a.input=c.input ∧ a.output=c.output ∧
      a.coinPos=c.coinPos ∧ (∀ r∉({d,e}:Finset ℕ),a.mem r=c.mem r) ∧ a.written=c.written∪{d,e} := by
  obtain ⟨pc,mem,inp,out,coin,charge⟩ := reg_circuit Q tape (lemma92AlphaHashGuard_hashPairCopy d e x y) c code
  let a := run Q tape c 2
  change a.mem=regEval (lemma92AlphaHashGuard_hashPairCopy d e x y) c.mem at mem
  refine ⟨pc,?_,?_,inp,out,coin,?_,?_⟩
  · change a.mem d=_
    rw [mem]
    simp [lemma92AlphaHashGuard_hashPairCopy,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne,separate.symm]
  · change a.mem e=_
    rw [mem]
    simp [lemma92AlphaHashGuard_hashPairCopy,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne,readable]
  · intro r hr
    change a.mem r=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
    simp [lemma92AlphaHashGuard_hashPairCopy,regEval,Assignment.apply,Function.update_of_ne,hr]
  · simpa [lemma92AlphaHashGuard_hashPairCopy,regCells] using charge

theorem hash_guarded_alpha {Q : Program} {w σ m n i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 157,Q[a.pc+j]?=hashGuardedAlphaCode[j]?)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let k := kCnt σ m
    let h := countHashBits σ m i count
    let bits := levelBits σ m i
    let width := slotBits k n
    let depth := Nat.clog 2 (count+2)
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r t : Fin (count+2)) (slots : List ℕ),
      slots.length=depth+1 →
      let recordHead := counterRecordPrefix h bits count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
      let bank := start+recordHead.length
      let foot := bank+(depth+1)*width
      let head := recordHead++counterFields width slots
      let next := alphaRead i u v q x
      PadParameters w k base bank width depth a →
      bits ≤ w → foot < 2^w → base+foot/w+1 < 2^w →
      HeaderImage a base start (head++List.ofFn (counterAlphaFlags q done spare)) →
      a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
      a.mem 10=BitVec.ofNat w depth → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
      a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
      a.mem 37=packedLabelWord w σ m i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
      let d := run Q tape a 157
      d.pc=a.pc+157 ∧ d.mem 44=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
      HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
      (∀ j,j < foot ∨ foot+5 ≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ (d.mem 46).toNat=bits ∧
      d.mem 7=a.mem 7 ∧ d.mem 8=a.mem 8 ∧ d.mem 41=a.mem 41 ∧
      (∀ j ∉ putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ),d.mem j=a.mem j) ∧
      ∀ s ≤ 157,(run Q tape a s).written ⊆ a.written∪(putFieldCells base foot w∪{17,18,44,45,46,47}) := by
  intro k h bits width depth first second seed hash tr r t slots sz recordHead bank foot head next
    params bitFit cursor cap image ptr word heap atDepth scale root labelWidth arriving alphabet level
  let save := (lemma92AlphaHashGuard_hashPairCopy 17 18 7 8).map Assignment.instr
  let restore := (lemma92AlphaHashGuard_hashPairCopy 7 8 17 18).map Assignment.instr
  let steps := alphaPayloadCode
  let b := run Q tape a 2
  let c := run Q tape b 153
  have sl : save.length=2 := rfl
  have pl : steps.length=153 := rfl
  have codeForm : hashGuardedAlphaCode=save++steps++restore := rfl
  have entry (j : ℕ) (hj : j<2) : Q[a.pc+j]?=(lemma92AlphaHashGuard_hashPairCopy 17 18 7 8)[j]?.map Assignment.instr := by
    rw [site j (by omega),codeForm,List.append_assoc,List.getElem?_append_left (sl ▸ hj),List.getElem?_map]
  obtain ⟨locB,left,right,inB,outB,hB,keepB,wrB⟩ :=
    lemma92AlphaHashGuard_copy_hash_pair tape a 17 18 7 8 (by decide) (by decide) entry
  have mid (j : ℕ) (hj : j<153) : Q[b.pc+j]?=alphaPayloadCode[j]? := by
    rw [show b.pc=a.pc+2 from locB,Nat.add_assoc,site (2+j) (by omega),codeForm,List.append_assoc,
      List.getElem?_append_right (show save.length≤2+j by omega),sl,Nat.add_sub_cancel_left,
      List.getElem?_append_left (pl ▸ hj)]
  have sameB (j : ℕ) (hj : j∉({17,18}:Finset ℕ)) : (b.mem j).toNat=(a.mem j).toNat :=
    congrArg BitVec.toNat (keepB j hj)
  have pB : PadParameters w k base bank width depth b :=
    ⟨(sameB 30 (by decide)).trans params.start,(sameB 31 (by decide)).trans params.height,
     (sameB 23 (by decide)).trans params.radix,(sameB 25 (by decide)).trans params.ww,
     (sameB 26 (by decide)).trans params.area,(sameB 27 (by decide)).trans params.field,
     (sameB 28 (by decide)).trans params.precision⟩
  have readB (l : ℕ) : readBit b.mem base l=readBit a.mem base l := by
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD (l%w))
    apply keepB
    have ge := safe.trans (Nat.le_add_right base (l/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  obtain ⟨locC,flag,img,far,inC,outC,hC,bitsC,keepC,wrC⟩ := update_alpha_payload
    (n:=n) tape b x u v q done spare mid xGood uGood vGood safe wide seed hash tr r t slots sz pB bitFit cursor cap
    (fun j hj=>(readB _).trans (image j hj)) ((keepB 1 (by decide)).trans ptr) ((sameB 2 (by decide)).trans word)
    ((sameB 3 (by decide)).trans heap) ((keepB 10 (by decide)).trans atDepth) ((keepB 34 (by decide)).trans scale)
    ((keepB 35 (by decide)).trans root) ((sameB 36 (by decide)).trans labelWidth)
    ((keepB 37 (by decide)).trans arriving) ((sameB 39 (by decide)).trans alphabet) ((sameB 40 (by decide)).trans level)
  have pcC : c.pc=a.pc+155 := (show c.pc=b.pc+153 from locC).trans (congrArg (·+153) locB)
  have last (j : ℕ) (hj : j<2) : Q[c.pc+j]?=(lemma92AlphaHashGuard_hashPairCopy 7 8 17 18)[j]?.map Assignment.instr := by
    rw [pcC,Nat.add_assoc,site (155+j) (by omega),codeForm,
      List.getElem?_append_right (show (save++steps).length≤155+j by simp only [List.length_append,sl,pl]; omega),
      List.length_append,sl,pl,show 2+153=155 by rfl,Nat.add_sub_cancel_left,List.getElem?_map]
  obtain ⟨locD,firstD,secondD,inD,outD,hD,keepD,wrD⟩ :=
    lemma92AlphaHashGuard_copy_hash_pair tape c 7 8 17 18 (by decide) (by decide) last
  let d := run Q tape c 2
  have readD (l : ℕ) : readBit d.mem base l=readBit c.mem base l := by
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD (l%w))
    apply keepD
    have ge := safe.trans (Nat.le_add_right base (l/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  let midCells := putFieldCells base foot w∪({44,45,46,47}:Finset ℕ)
  let cells := putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ)
  have free (idx : ℕ) (lo : 16 ≤ idx) (hi : idx<44) : idx∉midCells := by
    have ge := safe.trans (Nat.le_add_right base (foot/w))
    simp only [midCells,putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have saveInside : ({17,18}:Finset ℕ)⊆cells :=
    (by decide : ({17,18}:Finset ℕ)⊆{17,18,44,45,46,47}).trans Finset.subset_union_right
  have midInside : midCells⊆cells := Finset.union_subset_union_right (by decide)
  have lastInside : ({7,8}:Finset ℕ)⊆cells := (by decide : ({7,8}:Finset ℕ)⊆Finset.range 16).trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  dsimp only
  rw [show 157=2+(153+2) by decide,run_add,run_add]
  refine ⟨locD.trans (congrArg (·+2) pcC),(keepD 44 (by decide)).trans flag,
    fun j hj=>(readD _).trans (img j hj),fun j away=>(readD _).trans ((far _ away).trans (readB _)),
    inD.trans (inC.trans inB),outD.trans (outC.trans outB),hD.trans (hC.trans hB),
    (congrArg BitVec.toNat (keepD 46 (by decide))).trans bitsC,
    firstD.trans ((keepC 17 (free 17 (by decide) (by decide))).trans left),
    secondD.trans ((keepC 18 (free 18 (by decide) (by decide))).trans right),
    (keepD 41 (by decide)).trans ((keepC 41 (free 41 (by decide) (by decide))).trans (keepB 41 (by decide))),
    fun j hj=>(keepD j (fun h=> hj (lastInside h))).trans ((keepC j (fun h=> hj (midInside h))).trans
      (keepB j (fun h=> hj (saveInside h)))),?_⟩
  intro s hs
  apply (run_written_mono Q tape a hs).trans
  rw [run_add,run_add]
  have bCharge := wrB.le.trans (Finset.union_subset_union_right saveInside)
  have cCharge := (wrC 153 le_rfl).trans (Finset.union_subset bCharge (midInside.trans Finset.subset_union_right))
  exact wrD.le.trans (Finset.union_subset cCharge (lastInside.trans Finset.subset_union_right))

end ExactPatternStream.CounterProof
end

/- Stage.ShortArrivalKey -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

theorem arriving_key_step {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    ArrivalKeyStep P T seed j := by
  unfold ArrivalKeyStep
  intro L S A side Z g r hr i G key
  obtain ⟨valid,bound,elt,_⟩ := aligned_child_cut (fun b : Bool×ParseTree=> b.2.label) Z g r
    (by dsimp [g]; omega) hr
  change i< G.length at valid
  change G[i]?=some (Z[r]'hr).2.label at elt
  rw [List.getElem?_eq_getElem valid] at elt
  have legal : ∀ a∈G.take i, Coded σ P.length L.i a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
    have hz : x∈Z := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    obtain ⟨b,hb,eq⟩ := List.mem_iff_getElem.mp hz
    exact eq ▸ arriving_label_coded P T seed hm j hj S A side b hb
  constructor
  · dsimp only [key]
    rw [List.take_succ_eq_append_getElem valid,Option.some.inj elt]
    simp [keyOf]
  · have lengths := key_width (G.take i) legal
    rw [List.length_take_of_le valid.le] at lengths
    change (keyOf σ P.length L.i (G.take i)).length+_≤ _
    rw [lengths,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt r (by dsimp [g]; omega))

theorem short_arrival_key {Q : Program} {w σ m i : ℕ} {x : Label}
    (tape : ℕ→BitVec w) (c : Config w) (pre : List Bool)
    (code : ∀ j<3,Q[c.pc+j]?=shortArrivalHashCode[j]?)
    (legal : Coded σ m i x) (fit : pre.length+levelBits σ m i≤ w)
    (start : (c.mem 41).toNat=(BitVec.ofBoolListBE pre).toNat)
    (width : (c.mem 46).toNat=levelBits σ m i) (child : c.mem 37=packedLabelWord w σ m i x) :
    let d := run Q tape c 3
    d.pc=c.pc+3 ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (pre++codeLabel σ m i x)).toNat ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({4,41}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{4,41} := by
  let a := c.assign 4 (c.mem 46 ||| c.mem 46)
  have first : Q[c.pc]?=some (.bor 4 46 46) := code 0 (by decide)
  have tick : run Q tape c 1=a := by rw [run_succ,run_zero,step,first]
  have sites : ∀ j<2,Q[a.pc+j]?=shortChildHashOps[j]?.map Assignment.instr := by
    intro j hj
    have atJ := code (1+j) (by omega)
    change Q[c.pc+1+j]?=_
    rw [Nat.add_assoc]
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> exact atJ
  have wid : (a.mem 4).toNat=levelBits σ m i := by simpa [a,Config.assign] using width
  obtain ⟨loc,result,inp,out,coin,keep,used⟩ := short_child_hash tape a pre sites legal fit
    (by simpa [a,Config.assign] using start) wid (by simpa [a,Config.assign] using child)
  dsimp only
  rw [show 3=1+2 by decide,run_add,tick]
  refine ⟨loc,result,inp,out,coin,?_,?_⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [keep j hj.2]
    simp [a,Config.assign,Function.update_of_ne,hj.1]
  · rw [used]
    simp [a,Config.assign]

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortPackedArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

theorem push_short_hashed_arrival_framed (framed : Bool) {σ w base off ret : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) (pre post : Program)
    (tape : ℕ→BitVec w) (safe : 47≤ base) :
    ShortArrivalSpec w base off ret P T seed j pre post tape framed := by
  unfold ShortArrivalSpec
  intro L preHash decoder prePush Q g depth n k width last S A side Z r hr i G key xs state whole
    c pc acc field child exp alphabet level fit clock pars slots sign nFit countFit cursorFit heapFit
  let a := run Q tape c 3
  let span := insert 32 (stackSpan w base off last)
  let zone := insert 41 span
  have atHash : ∀ u<3,Q[c.pc+u]?=shortArrivalHashCode[u]? := by
    intro u hu
    have h := inline_append pre shortArrivalHashCode (decoder++stackChildCode prePush.length ret 10 11++post) u
      (show u< shortArrivalHashCode.length from hu)
    simpa only [pc,Q,prePush,preHash,List.append_assoc] using h
  have legal := arriving_label_coded P T seed hm j hj S A side r hr
  obtain ⟨grow,count⟩ := arriving_key_step P T seed hm j hj S A side r hr
  obtain ⟨entryA,value,inp,out,coin,stay,used⟩ :=
    short_arrival_key tape c (key i) atHash legal (count.trans whole) acc field child
  change key (i+1)=key i++codeLabel σ P.length L.i (Z[r]'hr).2.label at grow
  have nextKey : (a.mem 41).toNat=(BitVec.ofBoolListBE (key (i+1))).toNat := by rw [grow]; exact value
  have pcA : a.pc=preHash.length := by simpa only [pc,preHash,List.length_append,show shortArrivalHashCode.length=3 from rfl] using entryA
  have same (x : ℕ) (hx : x∉({4,41}:Finset ℕ)) : (a.mem x).toNat=(c.mem x).toNat :=
    congrArg BitVec.toNat (stay x hx)
  have params : PadParameters w k base off width depth a := by
    exact ⟨(same 30 (by decide)).trans pars.start,(same 31 (by decide)).trans pars.height,
      (same 23 (by decide)).trans pars.radix,(same 25 (by decide)).trans pars.ww,
      (same 26 (by decide)).trans pars.area,(same 27 (by decide)).trans pars.field,
      (same 28 (by decide)).trans pars.precision⟩
  have bitFrame (l : ℕ) : readBit a.mem base l=readBit c.mem base l := by
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (l%w))
    apply stay
    have low := safe.trans (Nat.le_add_right base (l/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have image : SlotsAt a.mem base off width ((state i).1++[(state i).2]) := slots_same _ slots (fun l _=> bitFrame l)
  have safeBase : 33≤ base := (by decide : 33≤47).trans safe
  obtain ⟨t,pcD,imageD,inD,outD,coinD,⟨extra,keep⟩,charge⟩ := push_arriving_label_framed true
    (base:=base) (off:=off) (ret:=ret) P T seed hm hmn hn j hj preHash post tape safeBase S A side r hr a pcA
    ((stay 37 (by decide)).trans child) ((same 38 (by decide)).trans exp) ((same 39 (by decide)).trans alphabet)
    ((same 40 (by decide)).trans level) fit clock params image sign nFit countFit cursorFit heapFit
  have outside : 41∉span := by
    have low := safe.trans (Nat.le_add_right base (off/w))
    simp [span,stackSpan,Finset.mem_Icc]
    omega
  have small : ({4,41}:Finset ℕ)⊆zone := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by decide)))
    · exact Finset.mem_insert_self ..
  have kept (x : ℕ) (hx : x∉zone) : (run Q tape a t).mem x=c.mem x :=
    (keep x (fun h=> hx (Finset.mem_insert_of_mem h))).trans (stay x (fun h=> hx (small h)))
  have more : ArrivalBitFrame c (run Q tape a t) base off last width := by
    refine ⟨fun l hl=>(extra.1 l hl).trans (bitFrame l),fun i hi=>(extra.2 i hi).trans (stay i ?_)⟩
    exact Finset.disjoint_left.mp (by decide : Disjoint ({23,25,26,27,28}:Finset ℕ) ({4,41}:Finset ℕ)) hi
  refine ⟨3+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨pcD,(congrArg BitVec.toNat (keep 41 outside)).trans nextKey,imageD,inD.trans inp,
    outD.trans out,coinD.trans coin,by cases framed <;> first | exact kept | exact ⟨more,kept⟩,?_⟩
  intro s hs
  apply (run_written_mono Q tape c hs).trans
  rw [run_add]
  exact (charge t le_rfl).trans (Finset.union_subset (used.le.trans (Finset.union_subset_union_right small))
    ((Finset.subset_insert ..).trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof
end

/- Stage.StackRootResult -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof PackedRAM

theorem slots_suffix {w base off width : ℕ} {mem : ℕ → BitVec w}
    (xs ys : List ℕ) (image : SlotsAt mem base off width (xs++ys)) :
    SlotsAt mem base (off+xs.length*width) width ys := by
  induction xs generalizing off with
  | nil => simpa using image
  | cons x xs ih =>
    have tail := ih (off:=off+width) image.2
    simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

theorem stack_read_result {Q : Program} {w base off width root origin depth : ℕ}
    (ω : ℕ → BitVec w) (c : Config w) (xs : List ℕ)
    (setup : ∀ j < 5,Q[c.pc+j]?=(stackRootReadOps origin depth)[j]?.map Assignment.instr)
    (load : ∀ j < 16,Q[c.pc+5+j]?=getFieldCode[j]?)
    (src : 30 ≤ origin) (safe : 30 ≤ base) (image : SlotsAt c.mem base off width (xs++[root]))
    (digitFit : root < 2^width) (hw : 0 < w) (field : width ≤ w)
    (hpos : (c.mem origin).toNat=off) (hdep : (c.mem depth).toNat=xs.length)
    (ww : (c.mem 25).toNat=w) (heap : (c.mem 26).toNat=base) (sz : (c.mem 27).toNat=width)
    (offsetFit : off+xs.length*width < 2^w) (cap : base+(off+xs.length*width)/w+1 < 2^w) :
    let d := run Q ω c 21
    d.pc=c.pc+21 ∧ (d.mem 7).toNat=root ∧ d.input=c.input ∧ d.output=c.output ∧
    d.coinPos=c.coinPos ∧ (∀ i, 11 ≤ i → d.mem i=c.mem i) ∧
    d.written ⊆ c.written ∪ Finset.range 11 := by
  let ops := stackRootReadOps origin depth
  obtain ⟨pcA,mem,inp,out,coin,writes⟩ := reg_circuit Q ω ops c setup
  let a := run Q ω c 5
  change a.mem=regEval ops c.mem at mem
  have same (i : ℕ) (lo : 5 ≤ i) : a.mem i=c.mem i := by
    rw [mem]
    simp [ops,stackRootReadOps,regEval,Assignment.apply,Function.update_of_ne,
      show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,show i≠4 by omega]
  have word : (a.mem 2).toNat=w := by rw [mem]; simpa [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval] using ww
  have area : (a.mem 3).toNat=base := by rw [mem]; simpa [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval] using heap
  have size : (a.mem 4).toNat=width := by rw [mem]; simpa [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval] using sz
  have offset : (a.mem 1).toNat=off+xs.length*width := by
    rw [mem]
    simp [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval,show origin≠1 by omega,
      BitVec.toNat_add,BitVec.toNat_mul,hdep,sz,hpos,Nat.mod_eq_of_lt
        (show xs.length*width < 2^w from (Nat.le_add_left _ off).trans_lt offsetFit),
      Nat.add_comm (xs.length*width) off,Nat.mod_eq_of_lt offsetFit]
  have im := slots_suffix xs [root] image
  have imA := slots_same (b:=a.mem) [root] im (by
    intro j _
    unfold readBit
    rw [same _ ((by decide : 5 ≤ 30).trans (safe.trans (Nat.le_add_right _ _)))])
  obtain ⟨pcD,inD,outD,coinD,bits,keepD,wrD⟩ := inline_packed_field_read load ω a pcA hw field
    offset word area size (by omega) cap
  have digit := slot_read_exact [] imA digitFit _ bits
  have fits : root < 2^w := digitFit.trans_le (Nat.pow_le_pow_right (by decide) field)
  dsimp only
  rw [show 21=5+16 by rfl,run_add]
  refine ⟨pcD,by rw [digit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits],inD.trans inp,
    outD.trans out,coinD.trans coin,?_,?_⟩
  · intro i lo
    have below : getFieldCells ⊆ Finset.range 11 := by decide
    exact (keepD i (fun h => (Nat.not_lt_of_ge lo) (Finset.mem_range.mp (below h)))).trans
      (same i (by omega))
  · apply (wrD 16 le_rfl).trans
    rw [show a.written=c.written∪regCells ops from writes]
    apply Finset.union_subset
    · apply Finset.union_subset_union
      · exact Finset.Subset.refl _
      · change ([1,1,2,3,4] : List ℕ).toFinset ⊆ Finset.range 11
        decide
    · exact (by decide : getFieldCells ⊆ Finset.range 11).trans Finset.subset_union_right

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingCount -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_padding_count {Q : Program} {w r : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < 3,Q[c.pc+j]?=stackPadCountOps[j]?.map Assignment.instr)
    (height : (c.mem 31).toNat=Nat.clog 2 r) (count : (c.mem 33).toNat=r)
    (safe : 2*max 1 r < 2^w) :
    let p := 2^Nat.clog 2 r-r
    let d := run Q ω c 3
    d.pc=c.pc+3 ∧ (d.mem 34).toNat=p ∧ 2*p < 2^w ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i, i≠34 → d.mem i=c.mem i) ∧ d.written=insert 34 c.written := by
  have le := Nat.le_pow_clog (by decide : 1<2) r
  have up := padding_count_le r
  have unit := le_max_left 1 r
  have big := le_max_right 1 r
  have fit : 2^Nat.clog 2 r < 2^w := by omega
  have hw : 0 < w := by
    by_contra! small
    simp [Nat.eq_zero_of_le_zero small] at safe
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω stackPadCountOps c site
  let d := run Q ω c 3
  change d.mem=regEval stackPadCountOps c.mem at mem
  let top := (1 : BitVec w) <<< (c.mem 31).toNat
  have power : top.toNat=2^Nat.clog 2 r := by
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    rw [show top=(1 : BitVec w) <<< (c.mem 31).toNat from rfl,BitVec.toNat_shiftLeft,
      one,height,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt fit]
  have after : d.mem 34=top-c.mem 33 := by
    rw [mem]
    simp [stackPadCountOps,regEval,Assignment.apply,RegOp.eval,top]
  refine ⟨pc,?_,by omega,inp,out,coin,?_,?_⟩
  · change (d.mem 34).toNat=_
    rw [after,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,power]; exact le),power,count]
  · intro i hi
    change d.mem i=_
    rw [mem]
    simp [stackPadCountOps,regEval,Assignment.apply,Function.update_of_ne,hi]
  · exact writes.trans (by simp [stackPadCountOps,regCells])

end ExactPatternStream.CounterProof
end

/- Stage.CounterRecordPadding -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem record_padding_append (pre post : Program) :
    RecordPaddingAt (pre++recordPaddingCode pre.length++post) pre.length := by
  let count := stackPadCountOps.map Assignment.instr
  let body := stackPaddingCode (pre.length+3) (pre.length+127)
  have len : count.length=3 := rfl
  constructor
  · intro j hj
    have h := inline_append pre count (body++post) j (len ▸ hj)
    simpa only [recordPaddingCode,count,body,List.append_assoc,List.getElem?_map] using h
  · have h := stack_padding_append (pre++count) post (pre.length+127)
    rw [List.length_append,len] at h
    simpa only [recordPaddingCode,count,List.append_assoc] using h

theorem folded_slots_length (k N depth : ℕ) (xs : List (ℕ×ℕ)) :
    let q := xs.foldl (slotsRead k N) (emptySlotStack k N depth)
    (q.1++[q.2]).length=depth+1 := by
  intro q
  have eqn := slots_fold k N depth xs (pipeInit (pack k N (0,0)) depth)
  rw [slots_init] at eqn
  change q=_ at eqn
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [eqn,(slots_layout _ _).1]

theorem pad_counted_record {Q : Program} {w k N base start entry : ℕ}
    (code : RecordPaddingAt Q entry) (tape : ℕ→BitVec w) (xs : List (ℕ×ℕ))
    (good : ∀ z∈xs,IsCounter k z) (mass : (xs.map val).sum≤ N)
    (safe : 36≤ base) (sign : slotBits k N+1≤ w) (nFit : N<2^w)
    (head flags : List Bool) :
    let depth := Nat.clog 2 xs.length
    let width := slotBits k N
    let bank := start+head.length
    let last := bank+depth*width
    let stack := fun (zs : List (ℕ×ℕ))=> zs.foldl (slotsRead k N) (emptySlotStack k N depth)
    let fields := fun zs=> counterFields width ((stack zs).1++[(stack zs).2])
    let padded := xs++List.replicate (2^depth-xs.length) (0,0)
    let arena := stackSpan w base bank last∪{32,34,35}
    ∀ c : Config w, c.pc=entry → PadParameters w k base bank width depth c → (c.mem 33).toNat=xs.length →
      HeaderImage c base start (head++(fields xs++flags)) →
      2*max 1 xs.length<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
      ∃ t,let d := run Q tape c t
        d.pc=entry+127 ∧ PadParameters w k base bank width depth d ∧
        HeaderImage d base start (head++(fields padded++flags)) ∧
        d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
        (∀ j,j< bank ∨ last+width≤ j → readBit d.mem base j=readBit c.mem base j) ∧
        (∀ j∉arena,d.mem j=c.mem j) ∧ ∀ s≤ t,(run Q tape c s).written⊆c.written∪arena := by
  intro depth width bank last stack fields padded arena c pc params count old arityFit depthFit cursorFit heapFit
  let z : Config w := {c with written:=∅}
  let a := run Q tape z 3
  obtain ⟨locA,num,countFit,inA,outA,hA,frameA,writesA⟩ := stack_padding_count (r:=xs.length) tape z
    (fun j hj=> by rw [show z.pc=entry from pc]; exact code.count j hj) params.height count arityFit
  have site : a.pc=entry+3 := locA.trans (congrArg (·+3) pc)
  have same (i : ℕ) (hi : i≠34) : (a.mem i).toNat=(c.mem i).toNat := congrArg BitVec.toNat (frameA i hi)
  have paramsA : PadParameters w k base bank width depth a :=
    ⟨(same 30 (by decide)).trans params.start,(same 31 (by decide)).trans params.height,
      (same 23 (by decide)).trans params.radix,(same 25 (by decide)).trans params.ww,
      (same 26 (by decide)).trans params.area,(same 27 (by decide)).trans params.field,
      (same 28 (by decide)).trans params.precision⟩
  have oldA : HeaderImage a base start (head++(fields xs++flags)) := by
    intro j hj
    apply Eq.trans _ (old j hj)
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD ((start+j)%w))
    apply frameA
    have ge := safe.trans (Nat.le_add_right base ((start+j)/w))
    omega
  have src : SlotsAt a.mem base bank width ((stack xs).1++[(stack xs).2]) :=
    (counter_fields_image a _).mp ((header_image_append_iff a _ _).mp
      ((header_image_append_iff a head _).mp oldA).2).1
  obtain ⟨t,pcD,next,inD,outD,hD,paramsD,exterior,wrD⟩ := concrete_padding_loop code.loop tape sign safe
    nFit depthFit cursorFit heapFit _ (stack xs) a site paramsA num countFit src
      (pad_domain_after_children k N xs (group_slot_trace k N xs good mass))
  let d := run Q tape a t
  have out : SlotsAt d.mem base bank width ((stack padded).1++[(stack padded).2]) := by
    simpa only [stack,padded,List.foldl_append] using next
  have finalImage : HeaderImage d base start (head++(fields padded++flags)) := by
    apply counter_record_slot_patch a d head flags _ _ ((folded_slots_length k N depth padded).trans
      (folded_slots_length k N depth xs).symm) oldA out
    intro j hj
    apply exterior j
    simpa only [folded_slots_length,Nat.succ_mul,Nat.add_assoc,bank] using hj
  have low : ({34}:Finset ℕ)⊆arena := Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (by decide))
  have initial : a.written⊆arena := writesA.le.trans (show insert 34 z.written⊆arena from low)
  have clean : (run Q tape z (3+t)).written⊆arena := by
    rw [run_add]
    exact (wrD t le_rfl).trans (Finset.union_subset initial (Finset.Subset.refl _))
  have zero : withPriorWrites c.written z=c := by simp [withPriorWrites,z]
  have sameRun (s : ℕ) : run Q tape c s=withPriorWrites c.written (run Q tape z s) := by
    simpa only [zero] using run_prior Q tape c.written z s
  refine ⟨3+t,?_⟩
  dsimp only
  rw [sameRun,run_add]
  obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := paramsD
  refine ⟨pcD,⟨s0,s1,s2,s3,s4,s5,s6⟩,finalImage,inD.trans inA,outD.trans outA,hD.trans hA,?_,?_,?_⟩
  · intro j out
    apply (exterior j out).trans
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (j%w))
    apply frameA
    have ge:=safe.trans (Nat.le_add_right base (j/w));omega
  · intro j hj
    change d.mem j=c.mem j
    have h := run_mem_of_unwritten Q tape z (3+t) j (fun hz=> hj (clean hz))
    rw [run_add] at h
    exact h
  · intro s hs
    rw [sameRun]
    exact Finset.union_subset (((run_written_mono Q tape z hs).trans clean).trans Finset.subset_union_right)
      Finset.subset_union_left

end ExactPatternStream.CounterProof
end

/- Stage.ShortRecordArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

theorem short_record_arrival {σ w base start ret : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) (pre post : Program)
    (tape : ℕ→BitVec w) (safe : 47≤ base) :
    ShortRecordArrival w base start ret P T seed j pre post tape := by
  unfold ShortRecordArrival
  intro L preHash decoder prePush Q g depth n k width front tail off last S A side Z r hr i G key xs state record
    fits c pc acc field child exp alphabet level fit clock params old sign nFit countFit cursorFit heapFit
  have slots : SlotsAt c.mem base off width ((state i).1++[(state i).2]) :=
    (counter_fields_image c _).mp ((header_image_append_iff c _ tail).mp
      ((header_image_append_iff c front _).mp old).2).1
  obtain ⟨t,loc,newKey,image,inD,outD,coinD,⟨extra,keep⟩,used⟩ :=
    push_short_hashed_arrival_framed true (off:=off) (ret:=ret) P T seed hm hmn hn j hj pre post tape
      safe S A side r hr fits c pc acc field child exp alphabet level fit clock params slots sign nFit countFit cursorFit heapFit
  let d := run Q tape c t
  have size (l : ℕ) : ((state l).1++[(state l).2]).length=depth+1 := folded_slots_length k n depth (xs.take l)
  have next : HeaderImage d base start (record (i+1)) := by
    apply counter_record_slot_patch c d front tail _ _ ((size (i+1)).trans (size i).symm) old image
    intro jj hjj
    apply extra.1 jj
    simpa only [size,Nat.succ_mul,Nat.add_assoc,off,last] using hjj
  have high (z : ℕ) (h : z=30 ∨ z=31) : (d.mem z).toNat=(c.mem z).toNat := by
    apply congrArg BitVec.toNat (keep z ?_)
    have low := safe.trans (Nat.le_add_right base (off/w))
    simp only [stackSpan,Finset.mem_insert,Finset.mem_union,Finset.mem_range,Finset.mem_Icc,not_or]
    omega
  have same (z : ℕ) (h : z∈({23,25,26,27,28}:Finset ℕ)) : (d.mem z).toNat=(c.mem z).toNat :=
    congrArg BitVec.toNat (extra.2 z h)
  have paramsD : PadParameters w k base off width depth d :=
    ⟨(high 30 (Or.inl rfl)).trans params.start,(high 31 (Or.inr rfl)).trans params.height,
      (same 23 (by decide)).trans params.radix,(same 25 (by decide)).trans params.ww,
      (same 26 (by decide)).trans params.area,(same 27 (by decide)).trans params.field,
      (same 28 (by decide)).trans params.precision⟩
  exact ⟨t,loc,newKey,next,paramsD,inD,outD,coinD,extra.1,keep,used⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

theorem short_record_code (pre post : Program) :
    let Q := pre++shortRecordCallCode pre.length++post
    let p := pre++[.bor 42 1 1]
    let h := p++shortArrivalHashCode
    let d := h++counterDispatchCode h.length
    Q[pre.length]?=some (.bor 42 1 1) ∧
    Q=d++stackChildCode d.length (pre.length+143) 10 11++(.bor 1 42 42)::post ∧
    Q[pre.length+143]?=some (.bor 1 42 42) := by
  intro Q p h d
  let A : Program := [.bor 42 1 1]
  let B := shortArrivalHashCode
  let C := counterDispatchCode (pre.length+4)
  let D := stackChildCode (pre.length+19) (pre.length+143) 10 11
  let E : Program := [.bor 1 42 42]
  have al : A.length=1 := rfl
  have bl : B.length=3 := rfl
  have cl : C.length=15 := rfl
  have dl : D.length=124 := rfl
  have pLen : p.length=pre.length+1 := by simp only [p,List.length_append,List.length_cons,List.length_nil]
  have hLen : h.length=pre.length+4 := by rw [show h.length=p.length+B.length from List.length_append,pLen,bl]
  have dLen : d.length=pre.length+19 := by
    rw [show d.length=h.length+(counterDispatchCode h.length).length from List.length_append,hLen,cl]
  refine ⟨?_,?_,?_⟩
  · have hit := inline_append pre A (B++C++D++E++post) 0 (by decide)
    simpa only [Q,shortRecordCallCode,A,B,C,D,E,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using hit
  · rw [dLen]
    change Q=(h++counterDispatchCode h.length)++_++_
    rw [hLen]
    simp only [Q,shortRecordCallCode,h,p,List.append_assoc,List.cons_append,List.nil_append]
  · have hit := inline_append (pre++A++B++C++D) E post 0 (by decide)
    rw [List.length_append,List.length_append,List.length_append,List.length_append,al,bl,cl,dl] at hit
    simpa only [Q,shortRecordCallCode,A,B,C,D,E,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using hit

theorem record_move {w : ℕ} {Q : Program} (tape : ℕ→BitVec w) (c : Config w) (dst src : ℕ)
    (site : Q[c.pc]?=some (.bor dst src src)) :
    let d := run Q tape c 1
    d.pc=c.pc+1 ∧ d.mem dst=c.mem src ∧ (∀ x,x≠dst→d.mem x=c.mem x) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written=insert dst c.written := by
  dsimp only
  rw [run_succ,run_zero,step,site]
  simp [Config.assign]
  exact fun x hx=> Function.update_of_ne hx _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortRecordCall -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM HashProof

theorem short_record_call {σ w base start : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) (pre post : Program)
    (tape : ℕ→BitVec w) (safe : 48≤ base) :
    ShortRecordCall w base start P T seed j pre post tape := by
  unfold ShortRecordCall
  intro L Q g depth n k width front tail off last S A side Z r hr i G key xs state record
    fits a pc acc field child exp alphabet level fit clock params old sign nFit countFit cursorFit heapFit
  obtain ⟨save,identity,restore⟩ := short_record_code pre post
  obtain ⟨pcB,pointer,keepB,inB,outB,coinB,usedB⟩ := record_move (Q:=Q) tape a 42 1 (by rw [pc]; exact save)
  let b := run Q tape a 1
  let p := pre++[.bor 42 1 1]
  let h := p++shortArrivalHashCode
  let dCode := h++counterDispatchCode h.length
  have pcStart : b.pc=p.length := by
    simpa only [p,List.length_append,List.length_cons,List.length_nil,pc] using pcB
  have same (z : ℕ) (hz : z≠42) : (b.mem z).toNat=(a.mem z).toNat := congrArg BitVec.toNat (keepB z hz)
  have pB : PadParameters w k base off width depth b :=
    ⟨(same 30 (by decide)).trans params.start,(same 31 (by decide)).trans params.height,(same 23 (by decide)).trans params.radix,
      (same 25 (by decide)).trans params.ww,(same 26 (by decide)).trans params.area,(same 27 (by decide)).trans params.field,
      (same 28 (by decide)).trans params.precision⟩
  have before (ell : ℕ) : readBit b.mem base ell=readBit a.mem base ell := by
    unfold readBit
    apply congrArg (fun val : BitVec w=> val.getLsbD (ell%w))
    exact keepB _ (Nat.ne_of_gt ((by decide : 42<48).trans_le (safe.trans (Nat.le_add_right base (ell/w)))))
  obtain ⟨t,loc,next,recordC,pC,inC,outC,coinC,extC,frame,usedC⟩ :=
    short_record_arrival (start:=start) (ret:=pre.length+143) P T seed hm hmn hn j hj p ((.bor 1 42 42)::post)
      tape ((by decide : 47≤48).trans safe) front tail S A side r hr fits b pcStart
      ((same 41 (by decide)).trans acc) ((same 46 (by decide)).trans field) ((keepB 37 (by decide)).trans child)
      ((same 38 (by decide)).trans exp) ((same 39 (by decide)).trans alphabet) ((same 40 (by decide)).trans level)
      fit clock pB (fun z hz=>(before _).trans (old z hz)) sign nFit countFit cursorFit heapFit
  change Q=dCode++stackChildCode dCode.length (pre.length+143) 10 11++(.bor 1 42 42)::post at identity
  let body := dCode++stackChildCode dCode.length (pre.length+143) 10 11++(.bor 1 42 42)::post
  let c := run Q tape b t
  have prog : body=Q := identity.symm
  have tEq : run body tape b t=c := congrArg (fun prog=> run prog tape b t) prog
  change (run body tape b t).pc=pre.length+143 at loc
  rw [tEq] at loc
  obtain ⟨pcD,oldPtr,keepD,inD,outD,coinD,usedD⟩ := record_move (Q:=Q) tape c 1 42 (by rw [loc]; exact restore)
  let d := run Q tape c 1
  have outside (z : ℕ) (lo : 32< z) (hi : z<48) (away : z≠41) : z∉insert 41 (insert 32 (stackSpan w base off last)) := by
    have ge := safe.trans (Nat.le_add_right base (off/w))
    simp only [Finset.mem_insert,stackSpan,Finset.mem_union,Finset.mem_range,Finset.mem_Icc,not_or]
    omega
  have kept (z : ℕ) (lo : 32< z) (hi : z<48) (away : z≠41) : c.mem z=b.mem z :=
    tEq ▸ frame z (outside z lo hi away)
  have readD (j : ℕ) : readBit d.mem base j=readBit c.mem base j := by
    unfold readBit
    apply congrArg (fun val : BitVec w=> val.getLsbD (j%w))
    exact keepD _ (Nat.ne_of_gt ((by decide : 1<48).trans_le (safe.trans (Nat.le_add_right base (j/w)))))
  have endC : HeaderImage c base start (record (i+1)) := tEq ▸ recordC
  have pars : PadParameters w k base off width depth c := tEq ▸ pC
  have zD (z : ℕ) (hz : z≠1) : (d.mem z).toNat=(c.mem z).toNat := congrArg BitVec.toNat (keepD z hz)
  have paramsD : PadParameters w k base off width depth d :=
    ⟨(zD 30 (by decide)).trans pars.start,(zD 31 (by decide)).trans pars.height,(zD 23 (by decide)).trans pars.radix,
      (zD 25 (by decide)).trans pars.ww,(zD 26 (by decide)).trans pars.area,(zD 27 (by decide)).trans pars.field,
      (zD 28 (by decide)).trans pars.precision⟩
  let span := stackSpan w base off last
  let area := span∪Finset.range 48
  have m : insert 41 (insert 32 span)⊆area := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ (by decide),Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (by decide),Finset.subset_union_left⟩⟩
  refine ⟨1+(t+1),?_⟩
  dsimp only
  rw [run_add,run_add]
  refine ⟨pcD.trans (congrArg (·+1) loc),oldPtr.trans ((kept 42 (by decide) (by decide) (by decide)).trans pointer),
    (zD 41 (by decide)).trans (tEq ▸ next),fun z hz=>(readD _).trans (endC z hz),paramsD,
    inD.trans ((tEq ▸ inC).trans inB),outD.trans ((tEq ▸ outC).trans outB),coinD.trans ((tEq ▸ coinC).trans coinB),
    fun z hz=>(readD z).trans ((tEq ▸ extC z hz).trans (before z)),?_,?_⟩
  · intro z hz
    have props : 32< z ∧ z<48 ∧ z≠41 ∧ z≠42 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      omega
    exact (keepD z (by omega)).trans ((kept z props.1 props.2.1 props.2.2.1).trans (keepB z props.2.2.2))
  · intro s hs
    apply (run_written_mono Q tape a hs).trans
    rw [run_add,run_add]
    have bCharge : b.written⊆a.written∪area := usedB.le.trans (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ (by decide)),Finset.subset_union_left⟩)
    have cCharge : c.written⊆a.written∪area := tEq ▸ (usedC t le_rfl).trans
      (Finset.union_subset bCharge (m.trans Finset.subset_union_right))
    exact usedD.le.trans (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ (by decide)),cCharge⟩)

end ExactPatternStream.ImplementationProof
end

/- Stage.GroupKeyFits -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof MachineProof

theorem reachable_key_length_fits {σ w k : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : 3≤ T.length) (short : T.length≤2*P.length)
    (alphabet : σ≤ T.length^k) (word : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    (L.c+2)*levelBits σ P.length L.i<2^w := by
  intro L
  let n := T.length
  let d := ell n
  have dims := dimensions (seededF seed) (rawStr P) (rawStr T) j hj.le
  have size : L.P.length≤ P.length+1 := by simpa [L,seededBuild,rawStr] using dims.2.2
  have span : L.c+2≤ L.P.length := (adjacent (seededF seed) (rawStr P) (rawStr T) j hj).span
  have arity : L.c+2≤ n+1 := span.trans (size.trans (Nat.succ_le_succ hmn))
  have sigma : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have width := (seeded_label_word_fits k n P.length σ L.i hmn hn short sigma alphabet).trans word
  have four : 4*d≤ w := (Nat.mul_le_mul_right d (show 4≤2*(64*(k+1)+33) by omega)).trans word
  have one : 1≤ d := MainProof.ell_pos n
  have h : 3≤ w-d := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  have p := Nat.lt_two_pow_self (n:=a)
  have wide : w<2^(w-d) := by
    rw [ha,Nat.pow_add]
    omega
  have cap : n+1≤2^d := MainProof.lt_pow_ell n
  calc
    (L.c+2)*levelBits σ P.length L.i ≤ (n+1)*w := Nat.mul_le_mul arity width
    _ ≤ 2^d*w := Nat.mul_le_mul_right _ cap
    _ < 2^d*2^(w-d) := Nat.mul_lt_mul_of_pos_left wide (Nat.two_pow_pos _)
    _ = 2^w := by rw [←Nat.pow_add,show d+(w-d)=w by omega]

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

private theorem lemma92EmittedLastChild_final_aligned_label {α β : Type} [Inhabited β] (Z : List α) (f : α→β) (c idx : ℕ) :
    let g:=c+2
    let G:=(slice Z (idx*g) ((idx+1)*g)).map f
    let last:=idx*g+(g-1)
    G.length=g → G.length=g ∧ last/g=idx ∧ last%g=g-1 ∧
      ∃ h:last< Z.length,f Z[last]=G.getD (c+1) default := by
  intro g G last len
  have measures : G.length=min g (Z.length-idx*g):=by simp [G,slice,Nat.succ_mul]
  have gp : 0< g:=by dsimp [g];omega
  have lo : g-1< g:=by omega
  have good : last< Z.length:=by dsimp [last];omega
  have cast : last=g*idx+(g-1):=by dsimp [last];rw [Nat.mul_comm idx g]
  have div : last/g=idx:=by rw [cast,Nat.mul_add_div gp,Nat.div_eq_of_lt lo,Nat.add_zero]
  have modEq : last%g=g-1:=by rw [cast,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lo]
  have elt:=(aligned_child_cut f Z g last gp good).2.2.1
  change ((slice Z (last/g*g) ((last/g+1)*g)).map f)[last%g]?=some (f Z[last]) at elt
  rw [div,modEq] at elt
  change G[g-1]?=some (f Z[last]) at elt
  have ix : g-1=c+1:=by dsimp [g]
  rw [ix] at elt
  exact ⟨len,div,modEq,good,by simp only [List.getD_eq_getElem?_getD,elt,Option.getD_some]⟩

set_option maxHeartbeats 160000 in

theorem emitted_last_child {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let D := lvl (seededBuild P T seed) (j+1)
    let g := L.c+2
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
      ∀ idx, idx< parents.length →
        let Z := payload S A L.i L.w L.u L.c L.v
        let G := counterChildLabels L S A idx
        let last := idx*g+(g-1)
        G.length=g ∧ last/g=idx ∧ last%g=g-1 ∧
          ∃ h:last< Z.length,streamChildLabel Z last h = G.getD (L.c+1) default := by
  intro L D g S A parents side idx hit Z G last
  have full := (reachable_emitted_counter_domain P T seed hm hmn short j live idx S A parents side hit).1
  have len : G.length=g := by simpa only [G,g,counterChildLabels,payloadCounterInputs,List.length_map] using full
  exact lemma92EmittedLastChild_final_aligned_label Z (fun z=> z.2.label) L.c idx len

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

/- Stage.ShortKeyBankArgs -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem prepare_short_bank {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<12,P[a.pc+j]?=shortBankArgs[j]?.map Assignment.instr)
    (args : ShortBankArgs a σ m i c base start bits) (hw : 0< w)
    (room : start+2*countHashBits σ m i c < 2^w) (len : (c+2)*bits ≤ w) :
    let z:=run P ω a 12
    z.pc=a.pc+12 ∧ (z.mem 1).toNat=start+countHashBits σ m i c ∧ (z.mem 2).toNat=w ∧
      (z.mem 3).toNat=base ∧ (z.mem 4).toNat=(c+2)*bits ∧ z.mem 15=a.mem 41 ∧ z.mem 42=a.mem 1 ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ j,16≤ j→j≠42→z.mem j=a.mem j) ∧ z.written ⊆ a.written∪(Finset.range 16∪{42}) := by
  let z:=run P ω a 12
  obtain ⟨pc,mem,ins,outs,coin,writes⟩:=reg_circuit P ω shortBankArgs a placed
  change z.mem=regEval shortBankArgs a.mem at mem
  have dep : a.mem 31=BitVec.ofNat w (Nat.clog 2 (c+2)) := by rw [←args.depth]; simp
  have factor : (a.mem 34*((a.mem 31+a.mem 31+a.mem 31)+a.mem 35)).toNat=2*countHashBits σ m i c := by
    rw [args.scale,args.root,dep,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_mul,BitVec.toNat_ofNat]
    have eqn : 340*hashB σ m*(Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))=
      2*countHashBits σ m i c := by unfold countHashBits; ring
    rw [eqn,Nat.mod_eq_of_lt (by omega)]
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have half : ((a.mem 34*((a.mem 31+a.mem 31+a.mem 31)+a.mem 35)) >>> (1:BitVec w).toNat).toNat=countHashBits σ m i c := by
    rw [BitVec.toNat_ushiftRight,one,factor,Nat.shiftRight_eq_div_pow]; omega
  have ptr : (a.mem 1).toNat=start := by rw [args.pointer,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have endPtr : (a.mem 1+((a.mem 34*((a.mem 31+a.mem 31+a.mem 31)+a.mem 35)) >>> (1:BitVec w).toNat)).toNat=start+countHashBits σ m i c := by
    rw [BitVec.toNat_add,ptr,half,Nat.mod_eq_of_lt (by omega)]
  have lenFit := len.trans_lt (Nat.lt_two_pow_self)
  have width : (a.mem 33*a.mem 36).toNat=(c+2)*bits := by
    rw [BitVec.toNat_mul,args.arity,args.labelSize,Nat.mod_eq_of_lt lenFit]
  have lim : regCells shortBankArgs ⊆ Finset.range 16∪{42} := by decide
  dsimp only
  refine ⟨pc,?_,?_,?_,?_,?_,?_,ins,outs,coin,?_,?_⟩
  · change (z.mem 1).toNat=_
    rw [mem]
    simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using endPtr
  · change (z.mem 2).toNat=_
    rw [mem]; simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using args.word
  · change (z.mem 3).toNat=_
    rw [mem]; simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using args.heap
  · change (z.mem 4).toNat=_
    rw [mem]; simpa [shortBankArgs,regEval,Assignment.apply,RegOp.eval] using width
  · change z.mem 15=_
    rw [mem]; simp [shortBankArgs,regEval,Assignment.apply,RegOp.eval]
  · change z.mem 42=_
    rw [mem]; simp [shortBankArgs,regEval,Assignment.apply,RegOp.eval]
  · intro j hj h42
    change z.mem j=_
    rw [mem]
    exact regEval_preserves _ _ _ (fun h=> by simpa [Finset.mem_range,Nat.not_lt.mpr hj,h42] using lim h)
  · change (run P ω a shortBankArgs.length).written⊆_
    rw [writes]
    exact Finset.union_subset_union_right lim

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBank -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

private theorem lemma92ShortKeyBank_short_register_bits {w base : ℕ} {c d : Config w} (safe : 48≤ base)
    (keep : ∀ j,48≤ j→d.mem j=c.mem j) (j : ℕ) :
    readBit d.mem base j=readBit c.mem base j := by
  unfold readBit
  rw [keep _ (safe.trans (Nat.le_add_right ..))]

theorem read_short_bank {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<30,P[a.pc+j]?=readShortBank[j]?)
    (args : ShortBankArgs a σ m i c base start bits) (safe : 48≤ base) (hw : 0< w)
    (room : start+2*countHashBits σ m i c < 2^w) (len : (c+2)*bits ≤ w) :
    let pos := start+countHashBits σ m i c
    let width := (c+2)*bits
    let cells := Finset.range 16∪({41,42}:Finset ℕ)
    base+pos/w+1<2^w → ∀ digit<2^width,
    (∀ j< width,readBit a.mem base (pos+j)=digit.testBit j) →
    let d:=run P ω a 30
    d.pc=a.pc+30 ∧ d.mem 1=a.mem 1 ∧ (d.mem 41).toNat=digit ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j∉cells→d.mem j=a.mem j) ∧ ∀ t≤30,(run P ω a t).written⊆a.written∪cells := by
  intro pos width cells cap digit fit stored
  let b:=run P ω a 12
  have prepareSite (j : ℕ) (hj : j<12) : P[a.pc+j]?=shortBankArgs[j]?.map Assignment.instr := by
    rw [placed _ (by omega),readShortBank,List.append_assoc,List.getElem?_append_left (by simpa [shortBankArgs] using hj),List.getElem?_map]
  obtain ⟨pcB,ptr,word,heap,widthAt,_,remember,inB,outB,coinB,frameB,writesB⟩ :=
    prepare_short_bank ω a prepareSite args hw room len
  have middle (j : ℕ) (hj : j<16) : P[a.pc+12+j]?=getFieldCode[j]? := by
    rw [Nat.add_assoc,placed (12+j) (by omega)]
    change (shortBankArgs.map Assignment.instr++(getFieldCode++[Instr.bor 1 42 42,.bor 41 7 7]))[12+j]?=_
    rw [List.getElem?_append_right (by change 12≤12+j; omega)]
    change (getFieldCode++[Instr.bor 1 42 42,.bor 41 7 7])[12+j-12]?=_
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left (by exact hj)]
  obtain ⟨pcE,inE,outE,coinE,read,frameE,writesE⟩ :=
    inline_packed_field_read middle ω b pcB hw len ptr word heap widthAt (by omega) cap
  let e:=run P ω b 16
  have vals : SlotsAt b.mem base pos width [digit] := by
    refine ⟨fun j hj=>?_,trivial⟩
    exact (lemma92ShortKeyBank_short_register_bits safe (fun t ht=> frameB t (by omega) (by omega)) (pos+j)).trans (stored j hj)
  have decoded : e.mem 7=BitVec.ofNat w digit := slot_read_exact [] vals fit _ read
  have move : P[e.pc]?=some (.bor 1 42 42) := by rw [show e.pc=a.pc+28 from pcE,placed 28 (by decide)]; rfl
  obtain ⟨pcF,origin,frameF,inF,outF,coinF,writesF⟩:=record_move ω e 1 42 move
  let f:=run P ω e 1
  have send : P[f.pc]?=some (.bor 41 7 7) := by
    rw [show f.pc=a.pc+29 from pcF.trans (congrArg (·+1) pcE),placed 29 (by decide)]; rfl
  obtain ⟨pcD,published,frameD,inD,outD,coinD,writesD⟩:=record_move ω f 41 7 send
  let d:=run P ω f 1
  have cB : Finset.range 16∪{42}⊆cells := by decide
  have cE : getFieldCells⊆cells := by decide
  have boundE : e.written⊆a.written∪cells := (writesE 16 le_rfl).trans (Finset.union_subset
    (writesB.trans (Finset.union_subset_union_right cB)) (cE.trans Finset.subset_union_right))
  have boundD : d.written⊆a.written∪cells := by
    change d.written=insert 41 f.written at writesD
    change f.written=insert 1 e.written at writesF
    rw [writesD,writesF,Finset.insert_subset_iff,Finset.insert_subset_iff]
    exact ⟨Finset.mem_union_right _ (by decide),Finset.mem_union_right _ (by decide),boundE⟩
  have total : run P ω a 30=d := by change run P ω a (12+(16+(1+1)))=_; rw [run_add,run_add,run_add]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+1) (pcF.trans (congrArg (·+1) pcE))),
    (frameD 1 (by decide)).trans (origin.trans ((frameE _ (by decide)).trans remember)),?_,
    inD.trans (inF.trans (inE.trans inB)),outD.trans (outF.trans (outE.trans outB)),coinD.trans (coinF.trans (coinE.trans coinB)),?_,
    fun j hj=>(run_written_mono P ω a hj).trans (total ▸ boundD)⟩
  · change (d.mem 41).toNat=_
    rw [published,frameF 7 (by decide),decoded,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fit.trans_le (Nat.pow_le_pow_right (by decide) len))]
  · intro j hj
    have ge : 16≤ j := by by_contra! l; exact hj (Finset.mem_union_left _ (Finset.mem_range.mpr l))
    have ne41 : j≠41 := fun h=> hj (h ▸ (by decide : 41∈cells))
    have ne42 : j≠42 := fun h=> hj (h ▸ (by decide : 42∈cells))
    exact (frameD _ ne41).trans ((frameF _ (by omega)).trans ((frameE _ (fun h=> hj (cE h))).trans (frameB _ ge ne42)))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBankImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem short_bank_record_read {w h width base start digit : ℕ} (c : Config w)
    (seed old : Fin h→Bool) (tail : List Bool) (fits : width≤ h)
    (image : HeaderImage c base start
      (List.ofFn seed++(List.ofFn (shortBankImage old width digit)++tail))) :
    ∀ j< width,readBit c.mem base (start+h+j)=digit.testBit j := by
  obtain ⟨_,right⟩:=(header_image_append_iff ..).mp image
  obtain ⟨hash,_⟩:=(header_image_append_iff ..).mp right
  simp only [List.length_ofFn] at hash
  intro j hj
  have valid : j< h := hj.trans_le fits
  simpa [List.getElem?_ofFn,shortBankImage,valid,hj] using hash j (by simpa only [List.length_ofFn] using valid)

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortKeyBankRecord -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem short_bank_capacity {σ m i c bits : ℕ}
    (short : (c+2)*bits ≤ hashB σ m) :
    (c+2)*bits ≤ countHashBits σ m i c := by
  have large := Nat.clog_pos (b:=2) (n:=c+2) (by decide) (by omega)
  have factor : 1≤3*Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0) := by omega
  apply short.trans
  unfold countHashBits
  calc
    hashB σ m ≤ 170*hashB σ m := by omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ factor

theorem reload_short_record {P : Program} {w σ m i c base start bits : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<30,P[a.pc+j]?=readShortBank[j]?)
    (args : ShortBankArgs a σ m i c base start bits) (safe : 48≤ base) (hw : 0< w)
    (room : start+2*countHashBits σ m i c < 2^w) (short : (c+2)*bits ≤ hashB σ m) (fit : hashB σ m ≤ w) :
    let h:=countHashBits σ m i c
    let width:=(c+2)*bits
    let pos:=start+h
    ∀ (seed baseline : Fin h→Bool) (tail : List Bool) (key : List Bool),
    key.length≤ width →
    let digit:=(BitVec.ofBoolListBE key).toNat
    let image:=List.ofFn seed++(List.ofFn (shortBankImage baseline width digit)++tail)
    HeaderImage a base start image →
    base+pos/w+1<2^w →
    let d:=run P ω a 30
    d.pc=a.pc+30 ∧ d.mem 1=a.mem 1 ∧ (d.mem 41).toNat=digit ∧ HeaderImage d base start image ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j∉Finset.range 16∪({41,42}:Finset ℕ) → d.mem j=a.mem j) ∧
      ∀ j≤30,(run P ω a j).written⊆a.written∪(Finset.range 16∪({41,42}:Finset ℕ)) := by
  intro h width pos seed baseline tail key len digit image img cap
  have bound : digit<2^width := (BitVec.isLt (BitVec.ofBoolListBE key)).trans_le (Nat.pow_le_pow_right (by decide) len)
  obtain ⟨pc,ptr,loaded,ins,outs,coin,ext,wrote⟩:=read_short_bank ω a placed args safe hw room (short.trans fit)
    cap digit bound (short_bank_record_read a seed baseline tail (short_bank_capacity short) img)
  refine ⟨pc,ptr,loaded,?_,ins,outs,coin,ext,wrote⟩
  intro j hj
  have ge := safe.trans (Nat.le_add_right base ((start+j)/w))
  change ((run P ω a 30).mem (base+(start+j)/w)).getLsbD ((start+j)%w)=_
  rw [ext _ (by simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range,not_or]; omega)]
  exact img j hj

end ExactPatternStream.ImplementationProof
end

/- Stage.HashReturnPrepare -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem hash_width_from_precision {σ m : ℕ} (positive : 0< bigL σ m) :
    2≤ kCnt σ m ∧ hashB σ m=16*(kCnt σ m-2) := by
  let n := bigL σ m
  have twice (a : ℕ) (ha : 0< a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*a)]
    rw [show (2*a+2-1)/2=a by omega]
  have k : kCnt σ m=Nat.clog 2 n+2 := by
    change Nat.clog 2 (4*n)=_
    rw [show 4*n=2*(2*n) by omega,twice _ (by omega),twice _ positive]
  rw [k]
  exact ⟨by omega,by simp [hashB,n]⟩

theorem prepare_hash_return {Q : Program} {w σ m i g : ℕ}
    (tape : ℕ→BitVec w) (c : Config w) (flagReg : ℕ)
    (site : ∀ j<7,Q[c.pc+j]?= (hashReturnPrepareOps flagReg)[j]?.map Assignment.instr)
    (positive : 0< bigL σ m) (hw : 4≤ w) (bfit : hashB σ m≤ w)
    (size : (c.mem 46).toNat=levelBits σ m i) (arity : (c.mem 33).toNat=g)
    (precision : (c.mem 28).toNat=kCnt σ m) (keyFit : g*levelBits σ m i<2^w) :
    let d := run Q tape c 7
    d.pc=c.pc+7 ∧ d.mem 44=c.mem flagReg ∧ (d.mem 45).toNat=hashB σ m ∧
    (d.mem 46).toNat=g*levelBits σ m i ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({14,15,44,45,46}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{14,15,44,45,46} := by
  obtain ⟨k2,compute⟩ := hash_width_from_precision positive
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have limit := Nat.lt_two_pow_self (n:=w)
  have two : ((1:BitVec w)+1).toNat=2 := by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have four : (((1:BitVec w)+1)+(1+1)).toNat=4 := by
    rw [show ((1:BitVec w)+1+(1+1))=(1+1)+(1+1) by rfl,BitVec.toNat_add,two,Nat.mod_eq_of_lt (by omega)]
  have sub : (c.mem 28-((1:BitVec w)+1)).toNat=kCnt σ m-2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,two,precision]; exact k2),precision,two]
  have bBound : (kCnt σ m-2)*16<2^w := by rw [Nat.mul_comm,←compute]; omega
  have hash : ((c.mem 28-((1:BitVec w)+1)) <<< (((1:BitVec w)+1)+(1+1)).toNat).toNat=hashB σ m := by
    rw [BitVec.toNat_shiftLeft,sub,four,Nat.shiftLeft_eq,show (2:ℕ)^4=16 by decide,Nat.mod_eq_of_lt bBound,
      Nat.mul_comm,←compute]
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q tape (hashReturnPrepareOps flagReg) c site
  let d := run Q tape c 7
  change d.mem=regEval (hashReturnPrepareOps flagReg) c.mem at mem
  refine ⟨pc,?_,?_,?_,inp,out,coin,?_,?_⟩
  · change d.mem 44=_
    rw [mem]; simp [hashReturnPrepareOps,regEval,Assignment.apply,RegOp.eval]
  · change (d.mem 45).toNat=_
    rw [mem]
    simpa [hashReturnPrepareOps,regEval,Assignment.apply,RegOp.eval] using hash
  · change (d.mem 46).toNat=_
    rw [mem]
    simp [hashReturnPrepareOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_mul,arity,size,Nat.mod_eq_of_lt keyFit]
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [hashReturnPrepareOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    change ([44,46,14,15,45,15,45]:List ℕ).toFinset={14,15,44,45,46}
    decide

end ExactPatternStream.HashProof
end

/- Stage.CounterFixedDepth -/
section
namespace ExactPatternStream.CounterProof

theorem round_counter_val (k : ℕ) (z : ℕ × ℕ) (good : IsCounter k z) :
    roundK k (val z) = z := by
  obtain ⟨m,s⟩ := z
  obtain ⟨bound,low⟩ := good
  change m < 2^(k+1) at bound
  change (m < 2^k → s=0) at low
  by_cases zero : m=0
  · subst m
    rw [low (Nat.two_pow_pos k)]
    simp [roundK,val]
  by_cases sexp : s=0
  · subst s
    have logsmall := Nat.log_lt_of_lt_pow zero bound
    simp [roundK,val,zero,show Nat.log 2 m-k=0 by omega]
  have bottom : 2^k ≤ m := Nat.le_of_not_gt (fun h=> sexp (low h))
  have hp := Nat.two_pow_pos s
  have logeq : Nat.log 2 (m*2^s) = k+s := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      exact Nat.mul_le_mul_right _ bottom
    · rw [show k+s+1=k+1+s by omega,pow_add]
      exact Nat.mul_lt_mul_of_pos_right bound hp
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero zero) hp
  simp [roundK,val,pos.ne',logeq,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hp]

private theorem lemma92CounterFixedDepth_merge_append_even (k : ℕ) (xs ys : List (ℕ×ℕ)) (even : xs.length % 2=0) :
    mergePairs k (xs++ys) = mergePairs k xs ++ mergePairs k ys := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp at even
  | cons_cons x y xs ih =>
    simp only [List.length_cons] at even
    simp [mergePairs,ih (by omega)]

private theorem lemma92CounterFixedDepth_merge_zero_pairs (k n : ℕ) :
    mergePairs k (List.replicate (n*2) (0,0)) = List.replicate n (0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [Nat.succ_mul,List.replicate_succ,mergePairs,val,roundK,ih]

private theorem lemma92CounterFixedDepth_collapse_trailing_zero_blocks (k t : ℕ) (xs : List (ℕ×ℕ)) (n : ℕ)
    (len : xs.length = 2^t) :
    (mergePairs k)^[t] (xs++List.replicate ((2^t)*n) (0,0)) =
      (mergePairs k)^[t] xs ++ List.replicate n (0,0) := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    have two : xs.length = 2^t*2 := len.trans (pow_succ ..)
    have half : (mergePairs k xs).length = 2^t := by rw [merge_len,two]; omega
    simp only [Function.iterate_succ_apply]
    rw [lemma92CounterFixedDepth_merge_append_even _ _ _ (by omega),show 2^(t+1)*n=(2^t*n)*2 by rw [pow_succ]; ring,
      lemma92CounterFixedDepth_merge_zero_pairs,ih _ half]

private theorem lemma92CounterFixedDepth_collapse_to_one (k t : ℕ) (xs : List (ℕ×ℕ)) (len : xs.length=2^t) :
    ((mergePairs k)^[t] xs).length = 1 := by
  induction t generalizing xs with
  | zero => simpa using len
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [merge_len,len,pow_succ]
    omega

theorem fixed_depth_sum (k : ℕ) (xs : List (ℕ×ℕ)) (good : ∀ z∈xs, IsCounter k z)
    (t : ℕ) (deep : Nat.clog 2 xs.length ≤ t) :
    (mergePairs k)^[t] (xs ++ List.replicate (2^t-xs.length) (0,0)) = [sumK k xs] := by
  have legal := (sum_spec k xs good).1
  induction t, deep using Nat.le_induction with
  | base =>
    let d := Nat.clog 2 xs.length
    let ys := xs ++ List.replicate (2^d-xs.length) ((0,0) : ℕ×ℕ)
    have cap : xs.length ≤ 2^d := Nat.le_pow_clog (by decide) _
    have len : ys.length=2^d := by simp [ys]; omega
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (lemma92CounterFixedDepth_collapse_to_one k d ys len)
    change (mergePairs k)^[d] ys = [((mergePairs k)^[d] ys).headD (0,0)]
    rw [hz]; rfl
  | succ t deep ih =>
    let ys := xs ++ List.replicate (2^t-xs.length) ((0,0) : ℕ×ℕ)
    have cap := (Nat.le_pow_clog (by decide : 1<2) xs.length).trans
      (Nat.pow_le_pow_right (by decide) deep)
    have len : ys.length=2^t := by simp [ys]; omega
    have pad : xs ++ List.replicate (2^(t+1)-xs.length) (0,0) =
        ys ++ List.replicate (2^t) (0,0) := by
      dsimp only [ys]
      rw [show 2^(t+1)-xs.length=(2^t-xs.length)+2^t by rw [pow_succ]; omega,
        List.replicate_add,List.append_assoc]
    have zeros := lemma92CounterFixedDepth_collapse_trailing_zero_blocks k t ys 1 len
    simp only [Nat.mul_one] at zeros
    rw [pad,Function.iterate_succ_apply',zeros]
    change (mergePairs k)^[t] ys = [sumK k xs] at ih
    rw [ih]
    change [roundK k (val (sumK k xs) + 0)] = [sumK k xs]
    rw [Nat.add_zero,round_counter_val k _ legal]

theorem fixed_depth_slots_sumK (k N t : ℕ) (xs : List (ℕ×ℕ))
    (good : ∀ z∈xs,IsCounter k z) (cap : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length ≤ t) :
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    let q:=padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    decodeDigit k q.2=sumK k xs := by
  let padded:=xs++List.replicate (2^t-xs.length) ((0,0) : ℕ×ℕ)
  have bound := (Nat.le_pow_clog (by decide : 1<2) xs.length).trans
      (Nat.pow_le_pow_right (by decide) deep)
  have len : padded.length=2^t := by simp [padded]; omega
  have valid : ∀ z∈padded,IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact good z h
    · rw [(List.mem_replicate.mp h).2]; simp [IsCounter]
  have total : (padded.map val).sum≤ N := by simpa [padded,val] using cap
  dsimp only
  change decodeDigit k (padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))).2=_
  rw [←slots_init,slots_fold,slots_output,decode_cell,pipeline_reads k N t padded len valid total,
    fixed_depth_sum k xs good t deep]
  rfl

end ExactPatternStream.CounterProof
end

/- Stage.CounterRootDigit -/
section
namespace ExactPatternStream.CounterProof

private theorem lemma92CounterRootDigit_pack_unpack_cell {k N : ℕ} (x : Cell k N) : pack k N (unpack x)=x := by
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_eq_of_lt x.1.isLt
  · exact Nat.mod_eq_of_lt x.2.isLt

theorem fixed_depth_root_digit (k N t : ℕ) (xs : List (ℕ×ℕ))
    (valid : ∀ z∈xs, IsCounter k z) (mass : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length≤ t) :
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    let q:=padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    q.2=cellDigit (pack k N (sumK k xs)) := by
  intro padded q
  let s:=(padded.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
    (pipeInit (pack k N (0,0)) t)
  have layout := slots_fold k N t padded (pipeInit (pack k N (0,0)) t)
  rw [slots_init] at layout
  change q=slotsOf t s at layout
  have out : q.2=cellDigit (pipeOut t s) := (congrArg Prod.snd layout).trans (slots_output t s)
  have h := fixed_depth_slots_sumK k N t xs valid mass deep
  change decodeDigit k q.2=sumK k xs at h
  rw [out,decode_cell] at h
  rw [out,←h,lemma92CounterRootDigit_pack_unpack_cell]

end ExactPatternStream.CounterProof
end

/- Stage.CounterRootHandoff -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof PackedRAM

theorem read_group_root_digit {Q : Program} {w k N off base origin depthReg : ℕ}
    (ω : ℕ → BitVec w) (xs : List (ℕ×ℕ)) (t : ℕ)
    (good : ∀ z∈xs, IsCounter k z) (mass : (xs.map val).sum≤ N) (deep : Nat.clog 2 xs.length≤ t) :
    let padded := xs++List.replicate (2^t-xs.length) (0,0)
    let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
    let width := slotBits k N
    let pos := off+t*width
    ∀ c : Config w,
      (∀ j<5, Q[c.pc+j]?=(stackRootReadOps origin depthReg)[j]?.map Assignment.instr) →
      (∀ j<16, Q[c.pc+5+j]?=getFieldCode[j]?) →
      30≤ origin → 30≤ base → SlotsAt c.mem base off width (q.1++[q.2]) →
      0< w → width≤ w → (c.mem origin).toNat=off → (c.mem depthReg).toNat=t →
      (c.mem 25).toNat=w → (c.mem 26).toNat=base → (c.mem 27).toNat=width →
      pos<2^w → base+pos/w+1<2^w →
      let d := run Q ω c 21
      d.pc=c.pc+21 ∧ (d.mem 7).toNat=cellDigit (pack k N (sumK k xs)) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 11 ≤ i → d.mem i=c.mem i) ∧
      ∀ s≤21,(run Q ω c s).written ⊆ c.written ∪ Finset.range 11 := by
  intro padded q width pos c setup fetch src safe image hw field offAt depthAt wordAt areaAt fieldAt fit cap
  let s := (padded.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
    (pipeInit (pack k N (0,0)) t)
  have layout := slots_fold k N t padded (pipeInit (pack k N (0,0)) t)
  rw [slots_init] at layout
  change q=slotsOf t s at layout
  have len := (slots_layout t s).1
  rw [←layout] at len
  have root := fixed_depth_root_digit k N t xs good mass deep
  change q.2=cellDigit (pack k N (sumK k xs)) at root
  have bound : q.2<2^width := root ▸ digit_bounded _
  obtain ⟨pc,read,inp,out,coin,frame,writes⟩ := stack_read_result ω c q.1 setup fetch src safe image
    bound hw field offAt (depthAt.trans len.symm) wordAt areaAt fieldAt (by rwa [len]) (by rwa [len])
  exact ⟨pc,read.trans root,inp,out,coin,frame,fun _ h => (run_written_mono Q ω c h).trans writes⟩

end ExactPatternStream.CounterProof
end

/- Stage.StackPublishRoot -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof SoundProof PackedRAM HashProof

theorem read_publish_root {Q : Program} {w σ m i N base off origin depthReg : ℕ}
    (ω : ℕ→BitVec w) (xs : List (ℕ×ℕ)) (t : ℕ) (y : List Bool) (flag : Bool)
    (good : ∀ z∈xs,IsCounter (kCnt σ m) z) (mass : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length≤ t)
    (legal : Coded σ m (i+1) (.node y (sumK (kCnt σ m) xs) flag))
    (room : levelBits σ m (i+1)≤ w) :
    let k := kCnt σ m
    let padded := xs++List.replicate (2^t-xs.length) (0,0)
    let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
    let width := slotBits k N
    let pos := off+t*width
    ∀ c : Config w,
      (∀ j<5,Q[c.pc+j]?=(stackRootReadOps origin depthReg)[j]?.map Assignment.instr) →
      (∀ j<16,Q[c.pc+5+j]?=getFieldCode[j]?) →
      (∀ j<10,Q[c.pc+21+j]?=parentPublishOps[j]?.map Assignment.instr) →
      30≤ origin → 30≤ base → SlotsAt c.mem base off width (q.1++[q.2]) → 0< w → width≤ w →
      (c.mem origin).toNat=off → (c.mem depthReg).toNat=t → (c.mem 25).toNat=w →
      (c.mem 26).toNat=base → (c.mem 27).toNat=width → pos<2^w → base+pos/w+1<2^w →
      (c.mem 23).toNat=2^(k+1) → (c.mem 38).toNat=expBits σ m →
      (c.mem 41).toNat=(BitVec.ofBoolListBE y).toNat → (c.mem 44).toNat=flag.toNat →
      let d := run Q ω c 31
      d.pc=c.pc+31 ∧ d.mem 37=packedLabelWord w σ m (i+1) (.node y (sumK k xs) flag) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j∉insert 37 (Finset.range 17),d.mem j=c.mem j) ∧
      ∀ s≤31,(run Q ω c s).written⊆c.written∪insert 37 (Finset.range 17) := by
  intro k padded q width pos c setup fetch emit src safe image hw field start height word area wid fit cap
    radix exponent hash bit
  let a := run Q ω c 21
  obtain ⟨pc,digit,inp,out,coin,keep,used⟩ := read_group_root_digit ω xs t good mass deep c setup fetch
    src safe image hw field start height word area wid fit cap
  have spec := sum_spec k xs good
  have decoded : decodeDigit k (a.mem 7).toNat=sumK k xs := by
    rw [show (a.mem 7).toNat=cellDigit (pack k N (sumK k xs)) from digit,decode_cell]
    exact unpack_pack spec.1 (spec.2.1.trans mass)
  have occupied : 0<(a.mem 7).toNat := by
    rw [show (a.mem 7).toNat=cellDigit (pack k N (sumK k xs)) from digit]
    simp [cellDigit]
  obtain ⟨after,emitted,inpA,outA,coinA,keepA,wrote⟩ := publish_parent_word ω a y (sumK k xs) flag
    (by rwa [show a.pc=c.pc+21 from pc]) legal room occupied decoded
    ((congrArg BitVec.toNat (keep 23 (by decide))).trans radix)
    ((congrArg BitVec.toNat (keep 38 (by decide))).trans exponent)
    ((congrArg BitVec.toNat (keep 41 (by decide))).trans hash)
    ((congrArg BitVec.toNat (keep 44 (by decide))).trans bit)
  have first : Finset.range 11 ⊆ insert 37 (Finset.range 17) := by decide
  have second : ({10,11,14,16,37}:Finset ℕ) ⊆ insert 37 (Finset.range 17) := by decide
  dsimp only
  have clocks : 31=21+10 := by decide
  rw [clocks,run_add]
  refine ⟨after.trans (congrArg (·+10) pc),emitted,inpA.trans inp,outA.trans out,coinA.trans coin,?_,?_⟩
  · intro j hj
    apply (keepA j (fun h=> hj (second h))).trans
    apply keep
    by_contra! h
    exact hj (first (Finset.mem_range.mpr h))
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [run_add,wrote]
    exact Finset.union_subset ((used 21 le_rfl).trans (Finset.union_subset_union_right first))
      (second.trans Finset.subset_union_right)

end ExactPatternStream.CounterProof
end

/- Stage.GroupLabelFinish -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM HashProof

theorem finish_hash_block {Q : Program} {w L b : ℕ} (s : HSeed L b) (xs : List Bool)
    (len : xs.length=L) (ordinary : 4≤ b) (fit : b≤ w) (tape : ℕ→BitVec w) (c : Config w)
    (site : ∀ j<(hashFinishOps L b).length,Q[c.pc+j]?=(hashFinishOps L b)[j]?.map Assignment.instr)
    (ready : HashEndRegisters s xs c) :
    let clocks := (hashFinishOps L b).length
    let d := run Q tape c clocks
    d.pc=c.pc+clocks ∧ (d.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b s xs)).toNat ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14,16,41}:Finset ℕ),d.mem j=c.mem j) ∧
    d.written ⊆ c.written∪{10,11,14,16,41} := by
  by_cases short : L≤ b
  · simp only [hashFinishOps,if_pos short] at site ⊢
    simp only [HashEndRegisters,if_pos short] at ready
    obtain ⟨pc,num,i,o,h,frame,writes⟩ := short_hash_word s xs len short fit tape c site ready.1 ready.2
    have small : ({41}:Finset ℕ)⊆{10,11,14,16,41} := by decide
    exact ⟨pc,num,i,o,h,fun j away=> frame j (fun eq=> away (eq ▸ small (Finset.mem_singleton_self 41))),
      writes.le.trans (Finset.union_subset_union_right small)⟩
  · simp only [hashFinishOps,if_neg short] at site ⊢
    simp only [HashEndRegisters,if_neg short] at ready
    obtain ⟨pc,num,i,o,h,frame,writes⟩ := reader_flushed_hash_word s xs len (by omega)
      ordinary fit tape c site ready.1 ready.2.1 ready.2.2.1 ready.2.2.2
    exact ⟨pc,num,i,o,h,frame,writes.le⟩

theorem finish_and_publish {Q : Program} {σ m w i N base off L : ℕ}
    (ω : ℕ→BitVec w) (key : List Bool) (values : List (ℕ×ℕ)) (flag : Bool) (t : ℕ)
    (seed : HSeed L (hashB σ m)) (inputSize : key.length=L) (ordinary : 4≤ hashB σ m)
    (good : ∀ z∈values,IsCounter (kCnt σ m) z) (mass : (values.map val).sum≤ N)
    (deep : Nat.clog 2 values.length≤ t) :
    let y := hashEval L (hashB σ m) seed key
    let z := sumK (kCnt σ m) values
    let node := Label.node y z flag
    Coded σ m (i+1) node → levelBits σ m (i+1)≤ w →
    GroupReturn Q ω i N base off key values flag t seed node := by
  intro y z node legal room
  unfold GroupReturn
  intro b k clocks padded q width pos c ready finish setup load publish safe image field
    start depth word area widthAt cursorFit heapFit radix exponent alpha
  have bFit : b≤ w := by simp [levelBits,bCnt] at room; dsimp [b]; omega
  let a := run Q ω c clocks
  obtain ⟨loc,num,inp,out,coin,keep,used⟩ := finish_hash_block seed key inputSize ordinary bFit ω c finish ready
  have pcA : a.pc=c.pc+clocks := loc
  let first : Finset ℕ := {10,11,14,16,41}
  let total := ({37,41}:Finset ℕ)∪Finset.range 17
  have small : first ⊆ total := by decide
  have tail : insert 37 (Finset.range 17) ⊆ total := by decide
  have same (j : ℕ) (away : j∉first) : (a.mem j).toNat=(c.mem j).toNat := congrArg BitVec.toNat (keep j away)
  have imageA : SlotsAt a.mem base off width (q.1++[q.2]) := by
    apply slots_same _ image
    intro l _
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (l%w))
    apply keep
    intro isReg
    have cells : first ⊆ Finset.range 42 := by decide
    have lt : base+l/w<42 := Finset.mem_range.mp (cells isReg)
    exact (Nat.not_lt_of_ge (safe.trans (Nat.le_add_right base (l/w)))) lt
  obtain ⟨endPC,packed,iA,oA,hA,high,writes⟩ := read_publish_root
    (Q:=Q) (origin:=30) (depthReg:=31) ω values t y flag good mass deep legal room a
    (by rwa [pcA]) (by rwa [pcA]) (by rwa [pcA]) (by decide) (by omega) imageA (by omega) field
    ((same 30 (by decide)).trans start) ((same 31 (by decide)).trans depth)
    ((same 25 (by decide)).trans word) ((same 26 (by decide)).trans area)
    ((same 27 (by decide)).trans widthAt) cursorFit heapFit
    ((same 23 (by decide)).trans radix) ((same 38 (by decide)).trans exponent) num
    ((same 44 (by decide)).trans alpha)
  dsimp only
  rw [run_add]
  refine ⟨endPC.trans (congrArg (·+31) pcA),packed,iA.trans inp,oA.trans out,hA.trans coin,?_,?_⟩
  · intro j hj
    exact (high j (fun h=> hj (tail h))).trans (keep j (fun h=> hj (small h)))
  · intro u hu
    apply (run_written_mono Q ω c hu).trans
    rw [run_add]
    exact (writes 31 le_rfl).trans (Finset.union_subset (used.trans (Finset.union_subset_union_right small))
      (tail.trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof
end

/- Stage.UniformGroupReturnCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

theorem return_block_append (pre post : Program) (ops : List Assignment) (ret : ℕ) :
    ReturnBlockAt (pre++publishedReturnBlock ops ret++post) pre.length ret ops := by
  let h := ops.map Assignment.instr
  let a := (stackRootReadOps 30 31).map Assignment.instr
  let p := parentPublishOps.map Assignment.instr
  have hL : h.length=ops.length := by simp [h]
  have aL : a.length=5 := rfl
  have lL : getFieldCode.length=16 := rfl
  have pL : p.length=10 := rfl
  constructor
  · intro j hj
    have eqn := inline_append pre h (a++getFieldCode++p++[.jmp ret]++post) j (hL ▸ hj)
    simpa only [publishedReturnBlock,h,a,p,List.append_assoc,List.getElem?_map] using eqn
  · intro j hj
    have eqn := inline_append (pre++h) a (getFieldCode++p++[.jmp ret]++post) j (aL ▸ hj)
    rw [List.length_append,hL] at eqn
    simpa only [publishedReturnBlock,h,a,p,List.append_assoc,List.getElem?_map] using eqn
  · intro j hj
    have eqn := inline_append (pre++h++a) getFieldCode (p++[.jmp ret]++post) j (lL ▸ hj)
    rw [List.length_append,List.length_append,hL,aL] at eqn
    simpa only [publishedReturnBlock,h,a,p,List.append_assoc] using eqn
  · intro j hj
    have eqn := inline_append (pre++h++a++getFieldCode) p ([.jmp ret]++post) j (pL ▸ hj)
    rw [List.length_append,List.length_append,List.length_append,hL,aL,lL] at eqn
    rw [show pre.length+ops.length+5+16+j=pre.length+ops.length+21+j by omega] at eqn
    simpa only [publishedReturnBlock,h,a,p,List.append_assoc,List.getElem?_map] using eqn
  · have eqn := inline_append (pre++h++a++getFieldCode++p) [.jmp ret] post 0 (by simp)
    rw [List.length_append,List.length_append,List.length_append,List.length_append,hL,aL,lL,pL] at eqn
    rw [show pre.length+ops.length+5+16+10+0=pre.length+ops.length+31 by omega] at eqn
    simpa only [publishedReturnBlock,h,a,p,List.append_assoc,List.getElem?_cons_zero] using eqn

theorem uniform_return_append (pre post : Program) (ret : ℕ) :
    UniformReturnAt (pre++uniformGroupReturnCode pre.length ret++post) pre.length ret := by
  let select := hashReturnSelectCode pre.length (pre.length+50) (pre.length+11)
  let pair := publishedReturnBlock pairHashEndOps ret
  let raw := publishedReturnBlock shortHashEndOps ret
  have sl : select.length=11 := rfl
  have ll : pair.length=39 := rfl
  constructor
  · intro j hj
    have eqn := inline_append pre select (pair++raw++post) j (sl ▸ hj)
    simpa only [uniformGroupReturnCode,select,pair,raw,List.append_assoc] using eqn
  · have eqn := return_block_append (pre++select) (raw++post) pairHashEndOps ret
    rw [List.length_append,sl] at eqn
    simpa only [uniformGroupReturnCode,select,pair,raw,List.append_assoc] using eqn
  · have eqn := return_block_append (pre++select++pair) post shortHashEndOps ret
    rw [List.length_append,List.length_append,sl,ll] at eqn
    simpa only [uniformGroupReturnCode,select,pair,raw,List.append_assoc,Nat.add_assoc] using eqn

end ExactPatternStream.ImplementationProof
end

/- Stage.UniformGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM HashProof

theorem execute_uniform_return {Q : Program} {σ m w L i N base off t entry ret : ℕ}
    (tape : ℕ→BitVec w) (key : List Bool) (values : List (ℕ×ℕ)) (flag : Bool)
    (seed : HSeed L (hashB σ m)) (answer : Label)
    (code : UniformReturnAt Q entry ret) (ordinary : 4≤ hashB σ m) (fits : hashB σ m≤ w)
    (runEnd : GroupReturn Q tape i N base off key values flag t seed answer) :
    UniformGroupReturn Q tape entry ret i N base off key values flag t seed answer := by
  unfold UniformGroupReturn
  intro b k padded q width pos clocks c pc data bits len safe image field origin height word area wid
    cursorFit heapFit radix exponent alpha
  let sel := if L≤ b then 7 else 9
  let ops := hashFinishOps L b
  let a := run Q tape c sel
  let d := run Q tape a (ops.length+31)
  obtain ⟨loc,shortSetup,longSetup,inp,out,coin,keep,used⟩ :=
    select_hash_return tape c pc code.select len bits ordinary fits
  have block : ReturnBlockAt Q a.pc ret ops := by
    change ReturnBlockAt Q (run Q tape c sel).pc ret (hashFinishOps L b)
    rw [show (run Q tape c sel).pc=(if L≤ b then entry+50 else entry+11) from loc]
    by_cases small : L≤ b
    · simpa [small,hashFinishOps] using code.raw
    · simpa [small,hashFinishOps] using code.pair
  have same (j : ℕ) (hj : j∉hashSelectCells) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (keep j hj)
  have args : HashEndRegisters seed key a := by
    by_cases small : L≤ hashB σ m
    · simp only [HashTerminalData,if_pos small] at data
      simp only [HashEndRegisters,if_pos small]
      exact ⟨(same 41 (by decide)).trans data,shortSetup small⟩
    · simp only [HashTerminalData,if_neg small] at data
      simp only [HashEndRegisters,if_neg small]
      exact ⟨(same 7 (by decide)).trans data.1,(same 8 (by decide)).trans data.2,
        longSetup (Nat.lt_of_not_ge small)⟩
  have first : hashSelectCells ⊆ Finset.range 17 := by decide
  have imageA : SlotsAt a.mem base off width (q.1++[q.2]) := by
    apply slots_same _ image
    intro l _
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (l%w))
    apply keep
    intro h
    have lt : base+l/w<17 := Finset.mem_range.mp (first h)
    exact (Nat.not_lt_of_ge ((by omega : 17≤ base).trans (Nat.le_add_right base (l/w)))) lt
  obtain ⟨posD,packed,iA,oA,hA,rest,charge⟩ := runEnd a args block.hash block.addr block.load block.publish
    safe imageA field ((same 30 (by decide)).trans origin) ((same 31 (by decide)).trans height)
    ((same 25 (by decide)).trans word) ((same 26 (by decide)).trans area) ((same 27 (by decide)).trans wid)
    cursorFit heapFit ((same 23 (by decide)).trans radix) ((same 38 (by decide)).trans exponent)
    ((same 44 (by decide)).trans alpha)
  have endPC : d.pc=a.pc+ops.length+31 := posD
  have done : step Q tape d={d with pc:=ret} := by rw [step,endPC,block.leave]
  have count : clocks=(sel+(ops.length+31))+1 := by
    by_cases small : L≤ b <;> simp [clocks,sel,ops,hashFinishOps,small,pairHashEndOps,shortHashEndOps]
  have total : run Q tape c clocks={d with pc:=ret} := by
    rw [count,run_succ,run_add]
    exact done
  let arena := ({37,41}:Finset ℕ)∪Finset.range 17
  have small : hashSelectCells ⊆ arena := first.trans Finset.subset_union_right
  have writes : d.written ⊆ c.written∪arena :=
    (charge (ops.length+31) le_rfl).trans
      (Finset.union_subset ((used sel le_rfl).trans (Finset.union_subset_union_right small)) Finset.subset_union_right)
  dsimp only
  rw [total]
  refine ⟨rfl,packed,iA.trans inp,oA.trans out,hA.trans coin,
    fun j hj=>(rest j hj).trans (keep j (fun h=> hj (small h))),?_⟩
  intro u hu
  apply (run_written_mono Q tape c hu).trans
  rw [total]
  exact writes

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM HashProof

theorem trained_return_append (pre post : Program) (ret flagReg : ℕ) :
    let Q := pre++trainedGroupReturnCode pre.length ret flagReg++post
    (∀ j<7,Q[pre.length+j]?=(hashReturnPrepareOps flagReg)[j]?.map Assignment.instr) ∧
    UniformReturnAt Q (pre.length+7) ret := by
  intro Q
  let head := (hashReturnPrepareOps flagReg).map Assignment.instr
  let body := uniformGroupReturnCode (pre.length+7) ret
  have length : head.length=7 := rfl
  constructor
  · intro j hj
    have h := inline_append pre head (body++post) j (length ▸ hj)
    simpa only [Q,trainedGroupReturnCode,head,body,List.getElem?_map,List.append_assoc] using h
  · have h := uniform_return_append (pre++head) post ret
    rw [List.length_append,length] at h
    simpa only [Q,trainedGroupReturnCode,head,List.append_assoc] using h

theorem execute_trained_return {Q : Program} {σ m w L i N base off g t entry ret flagReg : ℕ}
    (tape : ℕ→BitVec w) (key : List Bool) (values : List (ℕ×ℕ)) (flag : Bool)
    (seed : HSeed L (hashB σ m)) (answer : Label)
    (code : ∀ j<7,Q[entry+j]?=(hashReturnPrepareOps flagReg)[j]?.map Assignment.instr)
    (size : L=g*levelBits σ m i) (positive : 0< bigL σ m) (hw : 4≤ w)
    (bfit : hashB σ m≤ w) (keyFit : L<2^w)
    (next : UniformGroupReturn Q tape (entry+7) ret i N base off key values flag t seed answer) :
    TrainedGroupReturn Q tape entry ret flagReg i N base off g key values flag t seed answer := by
  unfold TrainedGroupReturn
  intro b k padded q width pos clocks c pc data wid arity prec safe image field origin height word area widthAt
    cursorFit heapFit radix exponent alpha
  let a := run Q tape c 7
  let tail := if L≤ b then 40 else 48
  obtain ⟨loc,flagE,hashE,keyE,inp,out,coin,keep,used⟩ :=
    prepare_hash_return tape c flagReg (by simpa [pc] using code) positive hw bfit wid arity prec (size ▸ keyFit)
  have pcA : a.pc=entry+7 := loc.trans (congrArg (·+7) pc)
  let first : Finset ℕ := {14,15,44,45,46}
  let endCells := ({37,41}:Finset ℕ)∪Finset.range 17
  let allCells := ({37,41,44,45,46}:Finset ℕ)∪Finset.range 17
  have small : first ⊆ allCells := by decide
  have rest : endCells ⊆ allCells := by decide
  have same (j : ℕ) (hj : j∉first) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (keep j hj)
  have args : HashTerminalData seed key a := by
    by_cases mode : L≤ hashB σ m
    · simp only [HashTerminalData,if_pos mode] at data ⊢
      exact (same 41 (by decide)).trans data
    · simp only [HashTerminalData,if_neg mode] at data ⊢
      exact ⟨(same 7 (by decide)).trans data.1,(same 8 (by decide)).trans data.2⟩
  have imageA : SlotsAt a.mem base off width (q.1++[q.2]) := by
    apply slots_same _ image
    intro l _
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (l%w))
    apply keep
    intro h
    have low : first ⊆ Finset.range 47 := by decide
    have lt : base+l/w<47 := Finset.mem_range.mp (low h)
    exact (Nat.not_lt_of_ge (safe.trans (Nat.le_add_right base (l/w)))) lt
  obtain ⟨pcD,packed,iA,oA,hA,frame,charge⟩ := next a pcA args hashE (keyE.trans size.symm)
    (by omega) imageA field ((same 30 (by decide)).trans origin) ((same 31 (by decide)).trans height)
    ((same 25 (by decide)).trans word) ((same 26 (by decide)).trans area) ((same 27 (by decide)).trans widthAt)
    cursorFit heapFit ((same 23 (by decide)).trans radix) ((same 38 (by decide)).trans exponent)
    ((congrArg BitVec.toNat flagE).trans alpha)
  have cl : clocks=7+tail := by by_cases mode : L≤ b <;> simp [clocks,tail,mode]
  dsimp only
  rw [cl,run_add]
  refine ⟨pcD,packed,iA.trans inp,oA.trans out,hA.trans coin,
    fun j hj=>(frame j (fun h=> hj (rest h))).trans (keep j (fun h=> hj (small h))),?_⟩
  intro u hu
  apply (run_written_mono Q tape c hu).trans
  rw [run_add]
  exact (charge tail le_rfl).trans
    (Finset.union_subset (used.le.trans (Finset.union_subset_union_right small))
      (rest.trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof
end

/- Stage.ReachableGroupReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof CompletenessProof HashProof

theorem reachable_group_return {σ w base off exponent : ℕ} (Q : Program) (tape : ℕ→BitVec w)
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent)
    (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let D := lvl (seededBuild P T seed) (j+1)
    let g := L.c+2
    let keyLen := g*levelBits σ P.length L.i
    let depth := Nat.clog 2 g
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
      ∀ q,(hit : q< parents.length) →
        let Z := payload S A L.i L.w L.u L.c L.v
        let group := (slice Z (q*g) ((q+1)*g)).map (fun a=> a.2.label)
        let key := keyOf σ P.length L.i group
        let vals := payloadCounterInputs σ P.length L S A q
        let flag := alphaGroup L.i L.u L.v L.c group
        GroupReturn Q tape j T.length base off key vals flag depth (levelSeed seed L.i keyLen) (parents[q]).label := by
  intro L D g keyLen depth S A parents side q hit Z group key vals flag
  have source := side.imp (fun h=> And.intro h.1 h.2.1) (fun h=> And.intro h.1 h.2.1)
  obtain ⟨len,good,mass⟩ := reachable_emitted_counter_domain P T seed hm hmn short j hj q S A parents side hit
  change vals.length=g at len
  have gVal : group.map (cntOf σ P.length)=vals := by
    simp [group,Z,g,vals,payloadCounterInputs,List.map_map,Function.comp_def]
  have count : group.length=g := by simpa only [←gVal,List.length_map] using len
  have coded : ∀ x∈group, Coded σ P.length L.i x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have member : a∈Z := List.mem_of_mem_drop (List.mem_of_mem_take ha)
    obtain ⟨r,hr,item⟩ := List.mem_iff_getElem.mp member
    exact item ▸ arriving_label_coded P T seed hm j hj S A source r hr
  have lengthKey : key.length=keyLen := (key_width group coded).trans (by rw [count])
  have adj : Adjacent (seededF seed) L D := adjacent (seededF seed) (rawStr P) (rawStr T) j hj
  have eqn := emitted_label_fields seed adj S A parents side q hit
  let y := hashEval keyLen (hashB σ P.length) (levelSeed seed L.i keyLen) key
  let z := sumK (kCnt σ P.length) vals
  have label : (parents[q]).label=.node y z flag := by
    change (parents[q]).label=.node y (sumK (kCnt σ P.length) (group.map (cntOf σ P.length))) flag at eqn
    rw [gVal] at eqn
    exact eqn
  have allLegal := levels_coded P T seed hm (j+1) hj
  have legal : Coded σ P.length (j+1) (parents[q]).label := by
    rcases side with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact allLegal.1 _ (List.getElem_mem _)
    · exact allLegal.2 _ (List.getElem_mem _)
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have logs : 0< Nat.clog 2 (P.length+σ) := Nat.clog_pos (by decide) (by omega)
  have pos : 0< Nat.clog 2 (bigL σ P.length) := Nat.clog_pos (by decide) (by unfold bigL; omega)
  have ordinary : 4≤ hashB σ P.length := by unfold hashB; omega
  have room := (seeded_label_word_fits exponent T.length P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  rw [label] at legal ⊢
  exact finish_and_publish tape key vals flag depth (levelSeed seed L.i keyLen) lengthKey ordinary
    good mass (by rw [len]) legal room

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedEmittedGroup -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof CompletenessProof HashProof

theorem trained_emitted_group {σ w base off exponent : ℕ} (pre post : Program) (ret flagReg : ℕ) (tape : ℕ→BitVec w)
    (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent)
    (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let Q := pre++trainedGroupReturnCode pre.length ret flagReg++post
    let L := lvl (seededBuild P T seed) j
    let D := lvl (seededBuild P T seed) (j+1)
    let g := L.c+2
    let keyLen := g*levelBits σ P.length L.i
    let depth := Nat.clog 2 g
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
      ∀ q,(hit : q< parents.length) →
        let Z := payload S A L.i L.w L.u L.c L.v
        let group := (slice Z (q*g) ((q+1)*g)).map (fun a=> a.2.label)
        let key := keyOf σ P.length L.i group
        let vals := payloadCounterInputs σ P.length L S A q
        let flag := alphaGroup L.i L.u L.v L.c group
        TrainedGroupReturn Q tape pre.length ret flagReg j T.length base off g key vals flag depth
          (levelSeed seed L.i keyLen) (parents[q]).label := by
  intro Q L D g keyLen depth S A parents side q hit Z group key vals flag
  have source := reachable_group_return (base:=base) (off:=off) Q tape P T seed hm hmn short hn
    alphabet word j hj S A parents side q hit
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have logs : 0< Nat.clog 2 (P.length+σ) := Nat.clog_pos (by decide) (by omega)
  have pos : 0< Nat.clog 2 (bigL σ P.length) := Nat.clog_pos (by decide) (by unfold bigL; omega)
  have ordinary : 4≤ hashB σ P.length := by unfold hashB; omega
  have room := (seeded_label_word_fits exponent T.length P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  have bFit : hashB σ P.length ≤ w := by simp [levelBits] at room; omega
  obtain ⟨prepare,dispatch⟩ := trained_return_append pre post ret flagReg
  have next := execute_uniform_return tape key vals flag (levelSeed seed L.i keyLen) _
    dispatch ordinary bFit source
  have level : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j hj.le).1
  have size : keyLen=g*levelBits σ P.length j := by dsimp only [keyLen]; rw [level]
  have positive : 0< bigL σ P.length := by unfold bigL; omega
  have cap := reachable_key_length_fits P T seed hm hmn hn short alphabet word j hj
  exact execute_trained_return tape key vals flag (levelSeed seed L.i keyLen) _ prepare size
    positive (ordinary.trans bFit) bFit cap next

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedRecordReturn -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

private theorem lemma92EmittedRecordReturn_finished_slots_length (k n d : ℕ) (xs : List (ℕ×ℕ)) :
    let stack := xs.foldl (slotsRead k n) (emptySlotStack k n d)
    (stack.1++[stack.2]).length=d+1 := by
  intro stack
  have eqn := slots_fold k n d xs (pipeInit (pack k n (0,0)) d)
  rw [slots_init] at eqn
  change stack=_ at eqn
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [eqn,(slots_layout _ _).1]

theorem emitted_record_return {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent)
    (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed))
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) (safe : 48≤ base) :
    EmittedRecordReturn P T seed j pre post ret tape base start := by
  unfold EmittedRecordReturn
  intro preReturn Q L D n m k bits h g dt width u v S A parents side idx hit G key x q vals padded stack slots
    rs rh tr r t done spare recordHead bank foot head next clock a pc data params wfit cursor cap
    image ptr wordAt heap height scale root labelWidth child size level arity expo
  have five : 5≤ w := by
    have ellP := MainProof.ell_pos T.length
    have min : 5*ell T.length≤2*(64*(exponent+1)+33)*ell T.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have fit := (seeded_label_word_fits exponent n m σ L.i hmn hn short
    ((Nat.zero_le _).trans_lt (P[0]'hm).isLt) alphabet).trans word
  have whereAt (t : ℕ) (ht : t<157) : Q[a.pc+t]?=hashGuardedAlphaCode[t]? := by
    have h0 := inline_append pre hashGuardedAlphaCode (trainedGroupReturnCode preReturn.length ret 44++post) t
      (show t< hashGuardedAlphaCode.length from ht)
    simpa only [pc,Q,preReturn,List.append_assoc] using h0
  obtain ⟨xGood,uGood,vGood,flag⟩ := closing_alpha_state P T seed hm j live S A parents side idx hit done spare
  change counterAlphaFlags next done spare 2=alphaOf parents[idx].label at flag
  let flagValue := alphaGroup L.i L.u L.v L.c G
  have flagEq : alphaOf parents[idx].label=flagValue := by
    rw [emitted_label_fields seed (adjacent (seededF seed) (rawStr P) (rawStr T) j live) S A parents side idx hit]
    rfl
  have len : slots.length=dt+1 := lemma92EmittedRecordReturn_finished_slots_length k n dt padded
  let b := run Q tape a 157
  obtain ⟨location,wordFlag,img,exterior,inp,out,coin,field,saved7,saved8,saved41,keep,used⟩ :=
    hash_guarded_alpha (start:=start) (n:=n) tape a x L.u L.v q done spare whereAt xGood uGood vGood
      safe five rs rh tr r t slots len params fit cursor cap image ptr wordAt heap height scale root
      labelWidth child size level
  have pcB : b.pc=preReturn.length := by
    simpa only [pc,preReturn,List.length_append,show hashGuardedAlphaCode.length=157 from rfl] using location
  have value : (b.mem 44).toNat=flagValue.toNat := by
    change b.mem 44=MachineProof.bitWord w (counterAlphaFlags next done spare 2) at wordFlag
    rw [wordFlag,flag,flagEq]
    cases flagValue <;> simp [MachineProof.bitWord,BitVec.toNat_one (show 0< w by omega)]
  have hash : HashTerminalData (levelSeed seed L.i (g*bits)) key b := by
    by_cases quick : g*bits≤ hashB σ P.length
    · simp only [HashTerminalData,if_pos quick] at data ⊢
      exact (congrArg BitVec.toNat saved41).trans data
    · simp only [HashTerminalData,if_neg quick] at data ⊢
      exact ⟨(congrArg BitVec.toNat saved7).trans data.1,(congrArg BitVec.toNat saved8).trans data.2⟩
  have stackAt : SlotsAt b.mem base bank width slots := by
    apply (counter_fields_image b slots).mp
    exact ((header_image_append_iff b recordHead _).mp ((header_image_append_iff b head _).mp img).1).2
  have durable (z : ℕ) (lo : 18< z) (hi : z<44) : (b.mem z).toNat=(a.mem z).toNat := by
    apply congrArg BitVec.toNat (keep z ?_)
    have ge := safe.trans (Nat.le_add_right base (foot/w))
    change z∉putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ)
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have smaller : bank+dt*width≤ foot := by dsimp only [foot]; rw [Nat.succ_mul]; omega
  have heapEnd := (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right smaller) base)).trans_lt cap
  let tail := if g*bits≤ hashB σ m then 47 else 55
  have levelEq : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).1
  have tailProgram := trained_emitted_group (base:=base) (off:=bank) preReturn post ret 44 tape P T seed
    hm hmn short hn alphabet word j live S A parents side idx hit
  obtain ⟨back,answer,inD,outD,coinD,frame,charges⟩ := tailProgram b pcB hash
    (levelEq ▸ field) ((durable 33 (by decide) (by decide)).trans arity)
    ((durable 28 (by decide) (by decide)).trans params.precision)
    ((by decide : 47≤48).trans safe) stackAt wfit
    ((durable 30 (by decide) (by decide)).trans params.start)
    ((durable 31 (by decide) (by decide)).trans params.height)
    ((durable 25 (by decide) (by decide)).trans params.ww)
    ((durable 26 (by decide) (by decide)).trans params.area)
    ((durable 27 (by decide) (by decide)).trans params.field)
    (smaller.trans_lt cursor) heapEnd ((durable 23 (by decide) (by decide)).trans params.radix)
    ((durable 38 (by decide) (by decide)).trans expo) value
  let d := run Q tape b tail
  let allCells := putFieldCells base foot w∪Finset.range 48
  let highCells := ({37,41,44,45,46}:Finset ℕ)∪Finset.range 17
  have high : highCells⊆Finset.range 48 := by decide
  have alphaCells : putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ)⊆allCells :=
    Finset.union_subset_union_right (by decide)
  have sameBit (ell : ℕ) : readBit d.mem base ell=readBit b.mem base ell := by
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD (ell%w))
    apply frame
    exact fun h=> Nat.not_lt_of_ge (safe.trans (Nat.le_add_right base (ell/w))) (Finset.mem_range.mp (high h))
  dsimp only
  rw [show clock=157+tail from rfl,run_add]
  refine ⟨back,answer,fun z hz=>(sameBit _).trans (img z hz),fun z hz=>(sameBit _).trans (exterior z hz),inD.trans inp,outD.trans out,coinD.trans coin,?_⟩
  intro z hz
  apply (run_written_mono Q tape a hz).trans
  rw [run_add]
  exact (charges tail le_rfl).trans (Finset.union_subset ((used 157 le_rfl).trans
    (Finset.union_subset_union_right alphaCells)) ((high.trans Finset.subset_union_right).trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof
end

/- Stage.RecordPaddingHandoff -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem save_padding {Q : Program} {w : ℕ} (tape : ℕ→BitVec w) (c : Config w)
    (code : ∀ j<5,Q[c.pc+j]?=savePaddingOps[j]?.map Assignment.instr) :
    let d := run Q tape c 5
    d.pc=c.pc+5 ∧ d.mem 42=c.mem 34 ∧ d.mem 43=c.mem 35 ∧ d.mem 44=c.mem 7 ∧
    d.mem 45=c.mem 8 ∧ d.mem 47=c.mem 1 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ x∉({42,43,44,45,47}:Finset ℕ),d.mem x=c.mem x) ∧ d.written=c.written∪{42,43,44,45,47} := by
  obtain ⟨pc,mem,inp,out,coin,charge⟩ := reg_circuit Q tape savePaddingOps c code
  let d := run Q tape c 5
  change d.mem=regEval savePaddingOps c.mem at mem
  refine ⟨pc,?_,?_,?_,?_,?_,inp,out,coin,?_,?_⟩
  all_goals first | (change d.mem _=_; rw [mem]; simp [savePaddingOps,regEval,Assignment.apply,RegOp.eval]; done) | skip
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [savePaddingOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · exact charge.trans (congrArg (c.written∪·) (by decide))

theorem restore_padding {Q : Program} {w : ℕ} (tape : ℕ→BitVec w) (c : Config w)
    (code : ∀ j<8,Q[c.pc+j]?=restorePaddingOps[j]?.map Assignment.instr) :
    let d := run Q tape c 8
    d.pc=c.pc+8 ∧ d.mem 7=c.mem 44 ∧ d.mem 8=c.mem 45 ∧ d.mem 1=c.mem 47 ∧
    d.mem 2=c.mem 25 ∧ d.mem 3=c.mem 26 ∧ d.mem 10=c.mem 31 ∧ d.mem 34=c.mem 42 ∧ d.mem 35=c.mem 43 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ x∉({7,8,1,2,3,10,34,35}:Finset ℕ),d.mem x=c.mem x) ∧ d.written=c.written∪{7,8,1,2,3,10,34,35} := by
  obtain ⟨pc,mem,inp,out,coin,charge⟩ := reg_circuit Q tape restorePaddingOps c code
  let d := run Q tape c 8
  change d.mem=regEval restorePaddingOps c.mem at mem
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,inp,out,coin,?_,?_⟩
  all_goals first | (change d.mem _=_; rw [mem]; simp [restorePaddingOps,regEval,Assignment.apply,RegOp.eval]; done) | skip
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [restorePaddingOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · exact charge.trans (congrArg (c.written∪·) (by decide))

theorem guarded_padding_append (pre post : Program) :
    GuardedPaddingAt (pre++guardedPaddingCode pre.length++post) pre.length := by
  let a := savePaddingOps.map Assignment.instr
  let b := recordPaddingCode (pre.length+5)
  let c := restorePaddingOps.map Assignment.instr
  have al : a.length=5 := rfl
  have bl : b.length=127 := rfl
  have cl : c.length=8 := rfl
  constructor
  · intro j hj
    have h := inline_append pre a (b++c++post) j (al ▸ hj)
    simpa only [a,b,c,guardedPaddingCode,List.append_assoc,List.getElem?_map] using h
  · have h := record_padding_append (pre++a) (c++post)
    rw [List.length_append,al] at h
    simpa only [a,c,guardedPaddingCode,List.append_assoc] using h
  · intro j hj
    have h := inline_append (pre++a++b) c post j (cl ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [a,b,c,guardedPaddingCode,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.CounterProof
end

/- Stage.GuardedRecordPadding -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem guarded_record_padding {Q : Program} {w k N base start entry : ℕ}
    (code : GuardedPaddingAt Q entry) (tape : ℕ→BitVec w) (xs : List (ℕ×ℕ))
    (good : ∀ z∈xs,IsCounter k z) (mass : (xs.map val).sum≤ N)
    (safe : 48≤ base) (sign : slotBits k N+1≤ w) (nFit : N<2^w)
    (head flags : List Bool) :
    let depth := Nat.clog 2 xs.length
    let width := slotBits k N
    let bank := start+head.length
    let last := bank+depth*width
    let stack := fun (zs : List (ℕ×ℕ))=> zs.foldl (slotsRead k N) (emptySlotStack k N depth)
    let fields := fun zs=> counterFields width ((stack zs).1++[(stack zs).2])
    let padded := xs++List.replicate (2^depth-xs.length) (0,0)
    let arena := stackSpan w base bank last∪Finset.range 48
    ∀ a : Config w, a.pc=entry → PadParameters w k base bank width depth a → (a.mem 33).toNat=xs.length →
      HeaderImage a base start (head++(fields xs++flags)) →
      2*max 1 xs.length<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
      ∃ t, PaddingRecordExit a (run Q tape a t) entry k base start bank width depth (head++(fields padded++flags)) ∧
        ∀ s≤ t,(run Q tape a s).written⊆a.written∪arena := by
  intro depth width bank last stack fields padded arena a pc params arity old arityFit depthFit cursorFit heapFit
  let b := run Q tape a 5
  obtain ⟨pcB,saveScale,saveRoot,saveLeft,saveRight,savePtr,inB,outB,coinB,keepB,usedB⟩ :=
    save_padding tape a (pc.symm ▸ code.save)
  have siteB : b.pc=entry+5 := pcB.trans (congrArg (·+5) pc)
  let bReg := ({42,43,44,45,47}:Finset ℕ)
  let dReg := ({7,8,1,2,3,10,34,35}:Finset ℕ)
  let mid := stackSpan w base bank last∪({32,34,35}:Finset ℕ)
  have initial (z : ℕ) (hz : z∉bReg) : (b.mem z).toNat=(a.mem z).toNat := congrArg BitVec.toNat (keepB z hz)
  have parsB : PadParameters w k base bank width depth b :=
    ⟨(initial 30 (by decide)).trans params.start,(initial 31 (by decide)).trans params.height,
      (initial 23 (by decide)).trans params.radix,(initial 25 (by decide)).trans params.ww,
      (initial 26 (by decide)).trans params.area,(initial 27 (by decide)).trans params.field,
      (initial 28 (by decide)).trans params.precision⟩
  have oldB : HeaderImage b base start (head++(fields xs++flags)) := by
    intro j hj
    apply Eq.trans _ (old j hj)
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD ((start+j)%w))
    apply keepB
    have ge := safe.trans (Nat.le_add_right base ((start+j)/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  obtain ⟨t,pcC,parsC,img,inC,outC,coinC,outsideC,frame,usedC⟩ :=
    pad_counted_record (start:=start) code.pad tape xs good mass ((by decide : 36≤48).trans safe) sign nFit
      head flags b siteB parsB ((initial 33 (by decide)).trans arity) oldB arityFit depthFit cursorFit heapFit
  let c := run Q tape b t
  have siteC : c.pc=entry+132 := pcC
  obtain ⟨pcD,lft,rgt,ptr,word,heap,ht,scale,root,inD,outD,coinD,keepD,usedD⟩ :=
    restore_padding tape c (siteC.symm ▸ code.restore)
  let d := run Q tape c 8
  have carried (i : ℕ) (low : 30 ≤ i) (hi : i<48) (sep : i∉({32,34,35}:Finset ℕ)) : c.mem i=b.mem i := by
    apply frame
    change i∉stackSpan w base bank last∪({32,34,35}:Finset ℕ)
    simp only [stackSpan,Finset.mem_union,Finset.mem_range,Finset.mem_Icc,not_or]
    exact ⟨⟨Nat.not_lt.mpr low,fun m=> Nat.not_lt_of_ge (safe.trans ((Nat.le_add_right base (bank/w)).trans m.1)) hi⟩,sep⟩
  have delivered (i : ℕ) (hi : i∉dReg) : (d.mem i).toNat=(c.mem i).toNat := congrArg BitVec.toNat (keepD i hi)
  have parsD : PadParameters w k base bank width depth d :=
    ⟨(delivered 30 (by decide)).trans parsC.start,(delivered 31 (by decide)).trans parsC.height,
      (delivered 23 (by decide)).trans parsC.radix,(delivered 25 (by decide)).trans parsC.ww,
      (delivered 26 (by decide)).trans parsC.area,(delivered 27 (by decide)).trans parsC.field,
      (delivered 28 (by decide)).trans parsC.precision⟩
  have finalImage : HeaderImage d base start (head++(fields padded++flags)) := by
    intro j hj
    apply Eq.trans _ (img j hj)
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD ((start+j)%w))
    apply keepD
    have ge := safe.trans (Nat.le_add_right base ((start+j)/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have bits (j : ℕ) (out : j< bank ∨ last+width≤ j) : readBit d.mem base j=readBit a.mem base j:=by
    have ge:=safe.trans (Nat.le_add_right base (j/w))
    calc
      readBit d.mem base j=readBit c.mem base j := by
        unfold readBit;rw [keepD _ (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
      _=readBit b.mem base j:=outsideC j out
      _=readBit a.mem base j:=by
        unfold readBit;rw [keepB _ (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
  let preserved := ({33,36,37,38,39,40,41}:Finset ℕ)
  have hs (i : ℕ) (hi : i∈preserved) : d.mem i=a.mem i := by
    have properties : 30 ≤ i ∧ i<48 ∧ i∉({32,34,35}:Finset ℕ) ∧ i∉dReg ∧ i∉bReg := by
      simp only [preserved,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with h|h|h|h|h|h|h <;> subst i <;> decide
    exact (keepD i properties.2.2.2.1).trans ((carried i properties.1 properties.2.1 properties.2.2.1).trans
      (keepB i properties.2.2.2.2))
  have insideB : bReg⊆arena := (by decide : bReg⊆Finset.range 48).trans Finset.subset_union_right
  have insideC : mid⊆arena := Finset.union_subset_union_right (by decide)
  have insideD : dReg⊆arena := (by decide : dReg⊆Finset.range 48).trans Finset.subset_union_right
  refine ⟨5+(t+8),?_,?_⟩
  · rw [run_add,run_add]
    exact ⟨pcD.trans (congrArg (·+8) siteC),finalImage,bits,parsD,inD.trans (inC.trans inB),
      outD.trans (outC.trans outB),coinD.trans (coinC.trans coinB),
      lft.trans ((carried 44 (by decide) (by decide) (by decide)).trans saveLeft),
      rgt.trans ((carried 45 (by decide) (by decide) (by decide)).trans saveRight),
      ptr.trans ((carried 47 (by decide) (by decide) (by decide)).trans savePtr),
      (congrArg BitVec.toNat word).trans parsC.ww,(congrArg BitVec.toNat heap).trans parsC.area,
      (congrArg BitVec.toNat ht).trans parsC.height,
      scale.trans ((carried 42 (by decide) (by decide) (by decide)).trans saveScale),
      root.trans ((carried 43 (by decide) (by decide) (by decide)).trans saveRoot),hs⟩
  · intro s hs
    apply (run_written_mono Q tape a hs).trans
    rw [run_add,run_add]
    have chargeB := usedB.le.trans (Finset.union_subset_union_right insideB)
    have chargeC := (usedC t le_rfl).trans (Finset.union_subset chargeB (insideC.trans Finset.subset_union_right))
    exact usedD.le.trans (Finset.union_subset chargeC (insideD.trans Finset.subset_union_right))

end ExactPatternStream.CounterProof
end

/- Stage.EmittedRecordClose -/
section
namespace ExactPatternStream.ImplementationProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem emitted_record_close {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent)
    (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed))
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) (safe : 48≤ base) :
    EmittedRecordClose P T seed j pre post ret tape base start := by
  unfold EmittedRecordClose
  intro prePad preReturn Q L D n m k bits h g dt width u v S A parents side idx hit G key x q vals
    realStack oldSlots padded stack slots rs rh tr r t done spare recordHead bank foot oldHead head next
    a pc data params cursor cap image ptr scale root labelWidth child size level arity expo
  obtain ⟨full,good,mass⟩ := reachable_emitted_counter_domain P T seed hm hmn short j live idx S A parents side hit
  change vals.length=g at full
  let hashes := trainedGroupReturnCode preReturn.length ret 44++post
  have layout : GuardedPaddingAt Q pre.length := by
    have h0 := guarded_padding_append pre (hashGuardedAlphaCode++hashes)
    simpa only [Q,preReturn,prePad,hashes,List.append_assoc] using h0
  have geo := counter_slot_width_fit exponent n m σ hmn alphabet
  have sign : width+1≤ w := geo.1.trans word
  have dim := (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have sizeP : L.P.length≤ m+1 := by simpa [L,m,seededBuild,rawStr] using dim
  have span := (adjacent (seededF seed) (rawStr P) (rawStr T) j live).span
  have ar : g≤ n+1 := span.trans (sizeP.trans (Nat.succ_le_succ hmn))
  have e := MainProof.ell_pos n
  have four : 4*ell n≤ w := (Nat.mul_le_mul_right (ell n) (show 4≤2*(64*(exponent+1)+33) by omega)).trans word
  have capN : n+1≤2^ell n := MainProof.lt_pow_ell n
  have room : 2*(n+1)<2^w := by
    calc
      2*(n+1) ≤ 2*2^ell n := Nat.mul_le_mul_left _ capN
      _ = 2^(ell n+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have nFit : n<2^w := by omega
  have maxG : max 1 g=g := max_eq_right (by dsimp [g]; omega)
  have countFit : 2*max 1 g<2^w := by rw [maxG]; omega
  have small : dt≤ g := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have depthFit : 2*dt<2^w := by omega
  have cover : bank+dt*width≤ foot := by dsimp only [foot]; rw [Nat.succ_mul]; omega
  have heapFit := (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right cover) base)).trans_lt cap
  have runPad := guarded_record_padding (start:=start) layout tape vals good mass safe sign nFit recordHead
    (List.ofFn (counterAlphaFlags q done spare))
  dsimp only at runPad
  rw [full] at runPad
  obtain ⟨pad,exitP,usedP⟩ := runPad a pc params arity (by simpa only [oldHead,List.append_assoc] using image)
    countFit depthFit (cover.trans_lt cursor) heapFit
  let b := run Q tape a pad
  have atB : b.pc=prePad.length := by
    simpa only [prePad,List.length_append,show (guardedPaddingCode pre.length).length=140 from rfl] using exitP.pc
  have newImage : HeaderImage b base start (head++List.ofFn (counterAlphaFlags q done spare)) := by
    simpa only [head,slots,stack,padded,full,List.append_assoc] using exitP.record
  have hash : HashTerminalData (levelSeed seed L.i (g*bits)) key b := by
    by_cases quick : g*bits≤ hashB σ P.length
    · simp only [HashTerminalData,if_pos quick] at data ⊢
      exact (congrArg BitVec.toNat (exitP.saved 41 (by decide))).trans data
    · simp only [HashTerminalData,if_neg quick] at data ⊢
      exact ⟨(congrArg BitVec.toNat exitP.hashLeft).trans data.1,(congrArg BitVec.toNat exitP.hashRight).trans data.2⟩
  have height : b.mem 10=BitVec.ofNat w dt := by
    apply BitVec.eq_of_toNat_eq
    rw [exitP.height,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show dt<2^w by omega)]
  have same (z : ℕ) (hz : z∈({33,36,37,38,39,40,41}:Finset ℕ)) : (b.mem z).toNat=(a.mem z).toNat :=
    congrArg BitVec.toNat (exitP.saved z hz)
  let ticks := 157+(if g*bits≤ hashB σ m then 47 else 55)
  obtain ⟨back,answer,record,exterior,inD,outD,coinD,usedD⟩ :=
    emitted_record_return P T seed hm hmn short hn alphabet word j live prePad post ret tape base start safe
      S A parents side idx hit rs rh tr r t done spare b atB hash exitP.params ((Nat.le_succ width).trans sign) cursor cap newImage
      (exitP.pointer.trans ptr) exitP.word exitP.heap height (exitP.scale.trans scale) (exitP.root.trans root)
      ((same 36 (by decide)).trans labelWidth) ((exitP.saved 37 (by decide)).trans child)
      ((same 39 (by decide)).trans size) ((same 40 (by decide)).trans level)
      ((same 33 (by decide)).trans arity) ((same 38 (by decide)).trans expo)
  let span := stackSpan w base bank (bank+dt*width)
  let area := putFieldCells base foot w∪Finset.range 48
  have left : span∪Finset.range 48⊆span∪area := Finset.union_subset_union_right Finset.subset_union_right
  refine ⟨pad+ticks,?_⟩
  dsimp only
  rw [run_add]
  have footEq : bank+dt*width+width=foot := by dsimp only [foot];rw [Nat.succ_mul];omega
  have bits (z : ℕ) (outside : z< bank ∨ foot+5≤ z) : readBit (run Q tape b ticks).mem base z=readBit a.mem base z := by
    have bf : bank≤ foot:=Nat.le_add_right ..
    have e1 : z< foot ∨ foot+5≤ z := by omega
    have e2 : z< bank ∨ bank+dt*width+width≤ z := by rw [footEq];omega
    apply (exterior z e1).trans
    apply exitP.outside
    simpa only [full] using e2
  refine ⟨back,answer,record,bits,inD.trans exitP.input,outD.trans exitP.output,coinD.trans exitP.coin,?_⟩
  intro s hs
  apply (run_written_mono Q tape a hs).trans
  rw [run_add]
  exact (usedD ticks le_rfl).trans (Finset.union_subset ((usedP pad le_rfl).trans
    (Finset.union_subset_union_right left)) (Finset.subset_union_right.trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortEmittedClose -/
section
namespace ExactPatternStream.ImplementationProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem short_emitted_close {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent)
    (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed))
    (pre post : Program) (ret : ℕ) (tape : ℕ→BitVec w) (base start : ℕ) (safe : 48≤ base) :
    ShortEmittedClose P T seed j pre post ret tape base start := by
  unfold ShortEmittedClose
  intro preClose prePad preReturn Q L D n m k bits h g dt width u v S A parents side idx hit G key x q vals
    realStack oldSlots padded stack slots rs rh tr r t done spare recordHead bank foot oldHead head next
    mode a pc acc widthAt params cursor cap image ptr scale root labelWidth child size level arity expo
  let Z := payload S A L.i L.w L.u L.c L.v
  let last := idx*g+(g-1)
  obtain ⟨full,div,modEq,valid,elt⟩ := emitted_last_child P T seed hm hmn short j live S A parents side idx hit
  change G.length=g at full
  change last/g=idx at div
  change last%g=g-1 at modEq
  change last< Z.length at valid
  change streamChildLabel Z last valid=x at elt
  have len := (reachable_emitted_counter_domain P T seed hm hmn short j live idx S A parents side hit).1
  change vals.length=g at len
  obtain ⟨bitFit,hashFit,sign,nFit,clock,depFit⟩ :=
    emitted_child_word_bounds P T seed hm hmn short hn alphabet word j live
  have gFit : g*bits≤ w := mode.trans hashFit
  have cover : bank+dt*width≤ foot := by dsimp only [foot]; rw [Nat.succ_mul]; omega
  have cap0 := (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right cover) base)).trans_lt cap
  let suffix := guardedPaddingCode preClose.length++hashGuardedAlphaCode++
    trainedGroupReturnCode preReturn.length ret 44++post
  let childProgram := pre++shortRecordCallCode pre.length++suffix
  have eqQ : childProgram=Q := by simp only [childProgram,suffix,Q,preReturn,prePad,preClose,List.append_assoc]
  have source := side.imp (fun h=> And.intro h.1 h.2.1) (fun h=> And.intro h.1 h.2.1)
  have call := short_record_call (base:=base) (start:=start) P T seed hm hmn short j live pre suffix tape
    safe recordHead (List.ofFn (counterAlphaFlags q done spare)) S A source last valid
  dsimp only at call
  rw [div,modEq] at call
  have zero : g-1+1=g := rfl
  have takeGrp : G.take (g-1+1)=G := List.take_of_length_le (full.trans zero.symm).le
  have takeVals : vals.take (g-1+1)=vals := List.take_of_length_le (len.trans zero.symm).le
  obtain ⟨s,loc,savedPtr,hashed,patched,pars,inB,outB,coinB,exterior,saved,usedB⟩ :=
    call gFit a pc acc widthAt (child.trans (congrArg (packedLabelWord w σ m L.i) elt.symm)) expo size level bitFit clock params
      (by simpa only [oldHead,List.append_assoc] using image) sign nFit depFit (cover.trans_lt cursor) cap0
  let b := run Q tape a s
  have sameRun : run childProgram tape a s=b := congrArg (fun f=> run f tape a s) eqQ
  have ready : b.pc=preClose.length := by
    simpa only [preClose,List.length_append,show (shortRecordCallCode pre.length).length=144 from rfl]
      using (show b.pc=pre.length+144 from sameRun ▸ loc)
  have hashBdone : (b.mem 41).toNat=(BitVec.ofBoolListBE key).toNat := by
    have e : (b.mem 41).toNat=(BitVec.ofBoolListBE (keyOf σ m L.i (G.take (g-1+1)))).toNat := sameRun ▸ hashed
    exact e.trans (congrArg (fun labels=>(BitVec.ofBoolListBE (keyOf σ m L.i labels)).toNat) takeGrp)
  have data : HashTerminalData (levelSeed seed L.i (g*bits)) key b := by
    change g*bits≤ hashB σ P.length at mode
    simp only [HashTerminalData,if_pos mode]
    exact hashBdone
  let realEnd := vals.foldl (slotsRead k n) (emptySlotStack k n dt)
  let now := recordHead++counterFields width (realEnd.1++[realEnd.2])
  have recordB : HeaderImage b base start (now++List.ofFn (counterAlphaFlags q done spare)) := by
    have p : HeaderImage b base start (recordHead++(counterFields width
        (((vals.take (g-1+1)).foldl (slotsRead k n) (emptySlotStack k n dt)).1++
          [((vals.take (g-1+1)).foldl (slotsRead k n) (emptySlotStack k n dt)).2])++
        List.ofFn (counterAlphaFlags q done spare))) := sameRun ▸ patched
    simpa only [takeVals,now,realEnd,List.append_assoc] using p
  let kept := ({33,34,35,36,37,38,39,40,44,45,46}:Finset ℕ)
  have pers (z : ℕ) (hz : z∈kept) : b.mem z=a.mem z := sameRun ▸ saved z hz
  have words (z : ℕ) (hz : z∈kept) : (b.mem z).toNat=(a.mem z).toNat := congrArg BitVec.toNat (pers z hz)
  obtain ⟨finish,donePC,answer,recordD,mask,inD,outD,coinD,usedD⟩ :=
    emitted_record_close P T seed hm hmn short hn alphabet word j live preClose post ret tape base start safe
      S A parents side idx hit rs rh tr r t done spare b ready data (sameRun ▸ pars) cursor cap recordB
      ((sameRun ▸ savedPtr).trans ptr) ((pers 34 (by decide)).trans scale) ((pers 35 (by decide)).trans root)
      ((words 36 (by decide)).trans labelWidth) ((pers 37 (by decide)).trans child) ((words 39 (by decide)).trans size)
      ((words 40 (by decide)).trans level) ((words 33 (by decide)).trans arity) ((words 38 (by decide)).trans expo)
  let span := stackSpan w base bank (bank+dt*width)
  let area := span∪(putFieldCells base foot w∪Finset.range 48)
  have left : span∪Finset.range 48⊆area := Finset.union_subset_union_right Finset.subset_union_right
  have chargeB : b.written⊆a.written∪area := sameRun ▸ (usedB s le_rfl).trans
    (Finset.union_subset_union_right left)
  refine ⟨s+finish,?_⟩
  dsimp only
  rw [run_add]
  have footEq : bank+dt*width+width=foot:=by dsimp only [foot];rw [Nat.succ_mul];omega
  have bits (z : ℕ) (out : z< bank ∨ foot+5≤ z) : readBit (run Q tape b finish).mem base z=readBit a.mem base z:=by
    apply (mask z out).trans
    have hj : z< bank ∨ bank+dt*width+width≤ z:=by rw [footEq];omega
    have hb : readBit (run childProgram tape a s).mem base z=readBit a.mem base z:=exterior z hj
    exact sameRun ▸ hb
  refine ⟨donePC,answer,recordD,bits,inD.trans (sameRun ▸ inB),outD.trans (sameRun ▸ outB),coinD.trans (sameRun ▸ coinB),?_⟩
  intro h hh
  apply (run_written_mono Q tape a hh).trans
  rw [run_add]
  exact (usedD finish le_rfl).trans (Finset.union_subset chargeB Finset.subset_union_right)

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortPersistentClose -/
section
namespace ExactPatternStream.ImplementationProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem persistent_short_close {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed))
    (pre post : Program) (ret : ℕ) (ω : ℕ→BitVec w) (base start : ℕ) (safe : 48≤ base) :
    PersistentShortClose P T seed j pre post ret ω base start := by
  unfold PersistentShortClose
  intro preChild preClose prePad preReturn Q L D n m k bits h g dt width u v S A parents side idx hit G key x q vals
    realStack oldSlots padded stack slots rs rh tr r t done spare oldKey stored recordHead bank foot oldHead head next
    mode a pc pars cursor cap image ptr scale root wid child size level arity expo
  let tail:=List.ofFn (fun z : Fin bits=> u.toNat.testBit z.val)++(List.ofFn (fun z : Fin bits=> v.toNat.testBit z.val)++
    (counterField (Nat.clog 2 (2*g)) (2*tr.1.val+tr.2.toNat)++(counterField dt r.val++(counterField dt t.val++
    (counterFields width oldSlots++List.ofFn (counterAlphaFlags q done spare))))))
  have splitR : oldHead++List.ofFn (counterAlphaFlags q done spare)=List.ofFn rs++(List.ofFn stored++tail) := by
    simp only [oldHead,recordHead,counterRecordPrefix,tail,dt,g,List.append_assoc]
  have hw : 0< w := (show 0< ell n from MainProof.ell_pos _).trans_le ((Nat.le_mul_of_pos_left _ (show 0<2*(64*(exponent+1)+33) by omega)).trans word)
  have hashFit := (emitted_child_word_bounds P T seed hm hmn short hn alphabet word j live).2.1
  have firstEnd : start+2*h≤ bank := by
    change start+2*h≤ start+(counterRecordPrefix ..).length
    rw [counter_record_prefix_length]; omega
  have room : start+2*h<2^w := by dsimp only [foot] at cursor; omega
  have nextRoom : base+(start+h)/w+1<2^w := by
    have low : start+h≤ foot := by dsimp only [foot]; omega
    exact (Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right low) base)).trans_lt cap
  obtain ⟨_,div,modEq,valid,_⟩ := emitted_last_child P T seed hm hmn short j live S A parents side idx hit
  have src := side.imp (fun z=> And.intro z.1 z.2.1) (fun z=> And.intro z.1 z.2.1)
  have keyLen := (arriving_key_step P T seed hm j live S A src (idx*g+(g-1)) valid).2
  dsimp only at div modEq keyLen
  change ((keyOf σ m L.i ((counterChildLabels L S A ((idx*g+(g-1))/g)).take ((idx*g+(g-1))%g)))).length+bits≤ g*bits at keyLen
  rw [div,modEq] at keyLen
  have prep : ShortBankArgs a σ m L.i L.c base start bits :=
    ⟨ptr,pars.ww,pars.area,pars.height,arity,scale,root,wid⟩
  let suffix:=shortRecordCallCode preChild.length++guardedPaddingCode preClose.length++hashGuardedAlphaCode++
    trainedGroupReturnCode preReturn.length ret 44++post
  have readSite (z : ℕ) (hz : z<30) : Q[a.pc+z]?=readShortBank[z]? := by
    have hit:=inline_append pre readShortBank ([.bor 46 36 36]++suffix) z hz
    simpa only [pc,Q,preReturn,prePad,preClose,preChild,suffix,List.append_assoc] using hit
  let b:=run Q ω a 30
  obtain ⟨pcB,ptrB,keyB,imgB,inB,outB,coinB,frameB,writesB⟩:=reload_short_record ω a readSite prep safe hw room mode hashFit
    rs rh tail oldKey ((Nat.le_add_right _ bits).trans keyLen) (splitR ▸ image) nextRoom
  have lenPre : (pre++readShortBank).length=pre.length+30 := by rw [List.length_append]; rfl
  have getB : Q[b.pc]?=some (.bor 46 36 36) := by
    have atB : b.pc=(pre++readShortBank).length := by rw [lenPre,show b.pc=a.pc+30 from pcB,pc]
    have atSite:=inline_append (pre++readShortBank) [.bor 46 36 36] suffix 0 (by decide)
    simpa only [atB,Q,preReturn,prePad,preClose,preChild,suffix,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using atSite
  obtain ⟨loc,widthAt,frameE,inE,outE,coinE,written⟩:=record_move ω b 46 36 getB
  let e:=run Q ω b 1
  have aux (z : ℕ) (lo : 16≤ z) (hi : z≤40) : b.mem z=a.mem z := by
    apply frameB; simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have save (z : ℕ) (lo : 16≤ z) (hi : z≤40) : e.mem z=a.mem z := (frameE z (by omega)).trans (aux z lo hi)
  have nat (z : ℕ) (lo : 16≤ z) (hi : z≤40) := congrArg BitVec.toNat (save z lo hi)
  have oldImg : HeaderImage e base start (oldHead++List.ofFn (counterAlphaFlags q done spare)) := by
    rw [splitR]
    intro z hz
    have ge:=safe.trans (Nat.le_add_right base ((start+z)/w))
    unfold readBit
    rw [frameE _ (by omega)]
    exact imgB z hz
  have parsE : PadParameters w k base bank width dt e := by
    constructor <;> first
      | rw [save _ (by decide) (by decide)]; first | exact pars.start | exact pars.height | exact pars.radix | exact pars.ww | exact pars.area | exact pars.field | exact pars.precision
  have locE : e.pc=preChild.length := by
    change e.pc=(pre++readShortBank++([.bor 46 36 36] : Program)).length
    rw [List.length_append,lenPre,show e.pc=b.pc+1 from loc,show b.pc=a.pc+30 from pcB,pc]
    rfl
  obtain ⟨tm,returned,parent,finalImage,outside,inD,outD,coinD,charge⟩:=
    short_emitted_close P T seed hm hmn short hn alphabet word j live preChild post ret ω base start safe
      S A parents side idx hit rs stored tr r t done spare mode e locE
      ((congrArg BitVec.toNat (frameE 41 (by decide))).trans keyB)
      ((congrArg BitVec.toNat (widthAt.trans (aux 36 (by decide) (by decide)))).trans wid)
      parsE cursor cap oldImg ((frameE 1 (by decide)).trans (ptrB.trans ptr))
      ((save 34 (by decide) (by decide)).trans scale) ((save 35 (by decide) (by decide)).trans root)
      ((nat 36 (by decide) (by decide)).trans wid) ((save 37 (by decide) (by decide)).trans child)
      ((nat 39 (by decide) (by decide)).trans size) ((nat 40 (by decide) (by decide)).trans level)
      ((nat 33 (by decide) (by decide)).trans arity) ((nat 38 (by decide) (by decide)).trans expo)
  let area:=stackSpan w base bank (bank+dt*width)∪(putFieldCells base foot w∪Finset.range 48)
  have low : Finset.range 48⊆area := Finset.subset_union_right.trans Finset.subset_union_right
  have bBound : b.written⊆a.written∪area := (writesB 30 le_rfl).trans (Finset.union_subset_union_right
    ((by decide : Finset.range 16∪({41,42}:Finset ℕ)⊆Finset.range 48).trans low))
  have eBound : e.written⊆a.written∪area := by
    change e.written=insert 46 b.written at written
    rw [written,Finset.insert_subset_iff]
    exact ⟨Finset.mem_union_right _ (low (by decide)),bBound⟩
  have sum : run Q ω a (30+(1+tm))=run Q ω e tm := by rw [run_add,run_add]
  refine ⟨30+(1+tm),?_⟩
  dsimp only
  rw [sum]
  have bits (z : ℕ) (out : z< bank ∨ foot+5≤ z) : readBit (run Q ω e tm).mem base z=readBit a.mem base z:=by
    apply (outside z out).trans
    have ge:=safe.trans (Nat.le_add_right base (z/w))
    unfold readBit
    rw [frameE _ (by omega),frameB _ (by simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega)]
  refine ⟨returned,parent,finalImage,bits,inD.trans (inE.trans inB),outD.trans (outE.trans outB),coinD.trans (coinE.trans coinB),?_⟩
  intro z hz
  apply (run_written_mono Q ω a hz).trans
  rw [sum]
  exact (charge tm le_rfl).trans (Finset.union_subset eBound Finset.subset_union_right)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem solution {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed))
    (pre post : Program) (ret : ℕ) (ω : ℕ→BitVec w) (base start : ℕ) (safe : 48≤ base) :
    PersistentShortClose P T seed j pre post ret ω base start :=
  @ExactPatternStream.ImplementationProof.persistent_short_close σ w exponent P T seed hm hmn short hn alphabet word j live pre post ret ω base start safe
