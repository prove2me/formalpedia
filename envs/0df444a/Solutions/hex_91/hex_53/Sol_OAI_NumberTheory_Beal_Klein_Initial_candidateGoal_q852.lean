-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Initial.candidateGoal_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:37:55.942495+00:00
-- url     : https://prove2.me/submissions/dbd4807c-3be2-4320-ab8b-6cc246a7b1a1

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Theorems.hex_e4.hex_fd.Thm_OAI_NumberTheory_Beal_Klein_Initial_checked_q852
import Theorems.hex_47.hex_0a.Thm_OAI_NumberTheory_Beal_Klein_IsMap_M_q852
import Theorems.hex_b0.hex_4a.Thm_OAI_NumberTheory_Beal_Klein_IsMap_adj_q852
import Theorems.hex_a5.hex_b6.Thm_OAI_NumberTheory_Beal_Klein_IsMap_cross_q852
import Theorems.hex_4c.hex_fb.Thm_OAI_NumberTheory_Beal_Klein_IsMap_g3_q852
import Theorems.hex_d7.hex_7f.Thm_OAI_NumberTheory_Beal_Klein_IsMap_h_q852
import Theorems.hex_c1.hex_60.Thm_OAI_NumberTheory_Beal_Klein_IsMap_mulVec_q852
import Theorems.hex_ae.hex_91.Thm_OAI_NumberTheory_Beal_Klein_IsMap_q_q852
import Theorems.hex_d0.hex_ca.Thm_OAI_NumberTheory_Beal_Klein_IsMap_vec_scale_q852
import Theorems.hex_f9.hex_ec.Thm_OAI_NumberTheory_Beal_Klein_Vec_dot_scale_q852
import Theorems.hex_d2.hex_a3.Thm_OAI_NumberTheory_Beal_Klein_Vec_scale_dot_q852

section
-- module Solutions.OAIQ852BL.Beal_Klein_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Elementary identities in 3-space

Part of the finite exclusion of (3,4,7).

Scalar and cross product identities are also in Mathlib, for its
own data types (see `Mathlib.LinearAlgebra.CrossProduct`).
We prove them directly for our raw formulas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

variable {R S : Type}

namespace Vec

variable [CommRing R]

lemma neg_scale (r : R) (v : Vec R) : v.scale (-r) = -(v.scale r) := by ext <;> simp

lemma dot_comm (u v : Vec R) : u.dot v = v.dot u := by unfold dot; ring

lemma neg_dot (u w : Vec R) : (-u).dot w = -(u.dot w) := by
  simp [dot]
  ring

lemma dot_neg (u w : Vec R) : w.dot (-u) = -(w.dot u) := by
  simp [dot]
  ring

lemma cross_anticomm (u v : Vec R) : -(u.cross v) = v.cross u := by
  ext <;> simp [cross] <;> ring

lemma dot_cross_rotate (u v w : Vec R) : u.dot (v.cross w) = v.dot (w.cross u) := by
  simp only [dot, cross]
  ring

@[simp] lemma dot_self_cross (u v : Vec R) : u.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, dot_cross_rotate, cross_self, dot_zero]

@[simp] lemma dot_cross_self (u v : Vec R) : v.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, cross_self, dot_zero]

lemma sq_scale (r : R) (v : Vec R) : (v.scale r).sq = r^2 * v.sq := by
  unfold sq
  rw [scale_dot_q852, dot_scale_q852]
  ring

end Vec

namespace Mat

variable [CommRing R]

lemma mulVec_neg (A : Mat R) (v : Vec R) : A.mulVec (-v) = -A.mulVec v := by
  ext <;> simp [mulVec] <;> ring

end Mat

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Map
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ring operation preservation for shared Klein formulas

Since formulas work at the raw operation level, we can use these results also with
representations (not quotiented), for efficiency in checkers.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

namespace IsMap

variable {f : R → S} (H : IsMap f)
include H

lemma dot (x y : Vec R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Vec.dot, Vec.map, H.add, H.mul]

lemma t9 (A : Form R) (v : Vec R) : f (A.t9 v) = (A.map f).t9 (v.map f) := by
  simp only [Form.t9, H.dot, H.mulVec_q852, H.g3_q852, H.adj_q852, H.M_q852]

lemma rhs (q h t : R) : f (InvData.rhs q h t) = InvData.rhs (f q) (f h) (f t) := by
  simp only [InvData.rhs, H.add, H.sub, H.mul, H.pow, H.ofNat]

open InvData

end IsMap

end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finding a candidate in the initial (3,4,7) lattice

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial
open Phys

theorem setup [PhysicalTheory] [GeometryTheory] (loc : LocalGoal) (s : Solution) :
    ∃ L A, Setup L A ∧ Lifted s L.a := by
  obtain ⟨v, lv⟩ := GeometryTheory.lift s
  obtain ⟨a,b,bez,legal⟩ := loc s
  refine ⟨mainBasis v a b, _, ⟨?_, ?_, legal⟩, lv⟩
  · rw [PhysicalTheory.mainVol]
    change _ + _ * (invs v).j = _
    rw [lv.1]
    simp only [InvData.m, mul_zero, zero_mul, add_zero]
    exact_mod_cast bez
  · have h : (initial s).map (↑) = invs v := by
      simp [lv.1, initial, InvData.map]
    rw [Form.cast, (IsMap.intCast ℝ).mainForm, h]
    exact PhysicalTheory.mainModel ..

lemma t9 {A : Form ℤ} (hA : Integral A) (v : Vec ℤ) : A.t9 v = 9 * t A v := by
  rw [Form.t9, hA, Mat.mulVec_scale, Vec.scale_dot_q852, Vec.dot_scale_q852, ← mul_assoc]
  rfl

lemma sift [PhysicalTheory] (sieve : SiftGoal)
    (x : Vec ℝ) (d : InvData ℤ) (hx : x.sq ≤ 7.72)
    (realize : invs x = d.cast) (sign : 0 ≤ d.j) (ok : allowed d.q d.h d.t) :
    d ∈ candidates ∨ d ∈ exceptions := by
  obtain ⟨rq,rh,rt,rj⟩ : q x = d.q ∧ h x = d.h ∧ Phys.t x = d.t ∧ j x = d.j :=
    InvData.mk.inj realize
  obtain ⟨bq,bh,bl,bu⟩ := PhysicalTheory.upper x
  rw [rq] at bq
  rw [rh] at bh
  rw [rt] at bl bu
  have nn : 0 ≤ x.sq := by simp only [Vec.sq, Vec.dot, ← pow_two] <;> positivity
  have bd (c : ℝ) (n : ℕ) (hc : 0 ≤ c) : c * x.sq^n ≤ c * 7.72^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn hx n) hc
  refine sieve d ?_ ?_ ?_ ?_ sign ?_ ok
  · have hr : |(d.q:ℝ)| < 7 := (bq.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    have : |d.q| < 7 := by exact_mod_cast hr
    rw [abs_lt] at this
    omega
  · have hr : |(d.h:ℝ)| < 125 := (bh.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    have : |d.h| < 125 := by exact_mod_cast hr
    rw [abs_lt] at this
    omega
  · have hr : (-163840:ℝ) ≤ d.t :=
      le_trans (by norm_num) ((neg_le_neg (bd _ _ (by norm_num))).trans bl)
    exact_mod_cast hr
  · have hr : (d.t:ℝ) < 98304 :=
      (bu.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    exact_mod_cast hr
  · apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow, (IsMap.intCast ℝ).rhs, ← rj, ← rq, ← rh, ← rt]
    exact PhysicalTheory.syzygy x

namespace Setup
variable [PhysicalTheory] {L : Mat ℝ} {A : Form ℤ}
variable (s : Setup L A)
include s

lemma eval_real (v : Vec ℤ) :
    q (L.mulVec v.cast) = A.q v ∧
    h (L.mulVec v.cast) = A.h v ∧
    Phys.t (L.mulVec v.cast) = t A v := by
  have map := IsMap.intCast ℝ
  have h := PhysicalTheory.eval (s.vol ▸ by norm_num) s.model v.cast
  rw [Form.cast, Vec.cast, ← map.q_q852, ← map.h_q852, ← map.t9, t9 s.legal.integral] at h
  simp [s.vol] at h
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma ready : Ready L := by
  refine ⟨s.vol, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨rq,rh,rt⟩ := s.eval_real v
  unfold q at rq
  unfold Phys.t at rt
  refine ⟨⟨-3 * A.q v, ?_⟩, ⟨_,rh⟩, ⟨12 * t A v, ?_⟩⟩
  · push_cast
    linear_combination -3*rq
  · push_cast
    linear_combination 12*rt

/-- Realization with nonnegative j by possibly flipping the vector. -/
lemma realize (v : Vec ℤ) :
    ∃ x k, InL L x ∧ 0 ≤ k ∧ invs x = (row A v k).cast ∧
      x.sq = (L.mulVec v.cast).sq := by
  obtain ⟨rq,rh,rt⟩ := s.eval_real v
  obtain ⟨k,rj⟩ := PhysicalTheory.integral_j s.vol s.model ⟨v,rfl⟩ ⟨_,rq⟩ ⟨_,rh⟩ ⟨_,rt⟩
  rcases le_total 0 k with hk|hk
  · exact ⟨_, k, ⟨v,rfl⟩, hk, InvData.ext rq rh rt rj, rfl⟩
  · refine ⟨(L.mulVec v.cast).scale (-1), -k, ⟨-v, ?_⟩, neg_nonneg.mpr hk, ?_, ?_⟩
    · have eq : ((-v).cast : Vec ℝ) = -v.cast := by ext <;> simp
      rw [eq, Mat.mulVec_neg, Vec.neg_scale, Vec.one_scale]
    · rw [PhysicalTheory.hom, rq,rh,rt,rj]
      norm_num [InvData.cast, InvData.map, row]
    · rw [Vec.sq_scale]; norm_num

lemma candidate [GeometryTheory] (sieve : SiftGoal) :
    ∃ x d, InL L x ∧ d ∈ candidates ∧ invs x = d.cast := by
  by_contra no
  have bad (v : Vec ℤ) (prim : Primitive v) (small : (L.mulVec v.cast).sq ≤ 7.72) :
      ∃ k, row A v k ∈ exceptions := by
    obtain ⟨x,k,mem,sign,inv,sq⟩ := s.realize v
    rcases sift sieve x _ (sq.trans_le small) inv sign (s.legal.ok v prim) with hit|exc
    · exact (no ⟨_,_,mem,hit,inv⟩).elim
    · exact ⟨_,exc⟩
  obtain ⟨U,det,short1,short2⟩ := GeometryTheory.short L s.vol
  obtain ⟨i,exc1⟩ := bad U.a ⟨_, det⟩ short1
  have exc_q (d : InvData ℤ) (e : d ∈ exceptions) : 1 ≤ |d.q| := by
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have q1 : 1 ≤ |q (L.mulVec U.a.cast)| := by
    rw [(s.eval_real U.a).1]
    exact_mod_cast exc_q _ exc1
  rw [Mat.det, Vec.dot_cross_rotate] at det
  obtain ⟨k,exc2⟩ := bad U.b ⟨_, det⟩ (short2 q1)
  rw [Vec.dot_cross_rotate, Vec.dot_comm] at det
  exact s.legal.incompatible ⟨_,det⟩ exc1 exc2

end Setup

theorem candidate_of_local [PhysicalTheory] [GeometryTheory]
    (loc : LocalGoal) (sieve : SiftGoal) : CandidateGoal := by
  intro s
  obtain ⟨L,A,h,lift⟩ := setup loc s
  obtain ⟨x,d,hx⟩ := h.candidate sieve
  exact ⟨L,A,x,d,h.ready,lift,h.model,hx⟩

end OAI.NumberTheory.Beal.Klein.Initial
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From local checker to local goal

-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

section Loops
variable {α : Type}

lemma keep_filter (xs : List α) (f : α → Bool) : keep xs f = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (bif f x then x :: keep xs f else keep xs f) = _
    rw [ih, List.filter_cons]
    cases f x <;> simp

lemma bits_mem {n k : ℕ} {xs : List (InvData ℤ)} {d} (mem : d ∈ xs) :
    maskTest n k (bits n k xs) d.q d.h d.t = true := by
  change (bits n k xs).testBit (index n k d.q d.h d.t) = true
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    change (_ ||| bits n k xs).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | tl
    · left; simp [Nat.testBit_shiftLeft]
    · right; exact ih tl

end Loops

/-! ## Raw arithmetic -/

section
variable {n m : ℕ}

lemma res_int (hm : 0 < m) {a : R n} {x : ℤ}
    (h : (a.val : ZMod m) = x) :
    a.res m = residue m x := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [R.res, ← ZMod.val_natCast, h, residue, ← ZMod.val_intCast, Int.toNat_natCast]

lemma Primitive.not_zero {v : Vec ℤ} (hp : Primitive v) (hm : 1 < m) (dm : m ∣ n)
    {a : Vec (R n)} (h : a.map ρ = v.map (↑)) :
    ¬ zeroVec m a = true := by
  intro hz
  simp only [zeroVec, Bool.and_eq_true] at hz
  have zero : v.map (↑) = (0 : Vec (ZMod m)) := Vec.ext
    (zero_imp dm (congrArg Vec.x h) hz.1.1)
    (zero_imp dm (congrArg Vec.y h) hz.1.2)
    (zero_imp dm (congrArg Vec.z h) hz.2)
  have : Fact (1 < m) := ⟨hm⟩
  obtain ⟨w,hw⟩ := hp
  apply one_ne_zero (α := ZMod m)
  rw [← Int.cast_one, ← hw, (IsMap.intCast _).dot, zero, Vec.zero_dot]

lemma eq_vec (hn : 0 < n) {a b : Vec (R n)} (hz : zeroVec n (a-b) = true) :
    a.map ρ = b.map ρ := by
  simp only [zeroVec, Bool.and_eq_true, Vec.sub_x, Vec.sub_y, Vec.sub_z, zero_iff_ρ,
    (map_raw hn).sub, sub_eq_zero] at hz
  exact Vec.ext hz.1.1 hz.1.2 hz.2

lemma reps_map (hn : 0 < n) (v : Vec ℤ) : (reps n v).map ρ = v.map (↑) :=
  Vec.ext (ρ_rep hn _) (ρ_rep hn _) (ρ_rep hn _)

end

/-! ## Configuration and consequences for the scanned model -/

variable {C : Config} {A : Form ℤ}

lemma Valid.third_res (h : Valid C) {a : R C.n} {x : ℤ}
    (he : 3 * ρ a = 3 * (x:ZMod C.n)) :
    a.res C.k = residue C.k x := by
  apply res_int h.hk
  rw [← Int.cast_natCast a.val, ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply h.cancel
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [mul_sub, sub_eq_zero]
  exact he.symm

namespace Scanned
variable (h : Scanned C A)

lemma each (v : Vec ℤ) :
    (A.g3 v).map (↑) = ((ghat h.B (reps C.n v)).map ρ).scale 3 ∧
    (Primitive v → C.mask.testBit (C.idx h.B (reps C.n v)) = true) := by
  have chk := h.scan
  rw [Config.scan, Config.survey, Bool.and_eq_true, every_spec] at chk
  have good := chk.1 _ (reps_mem h.hn v)
  simp only [Config.flags, Bool.and_eq_true, Bool.or_eq_true] at good
  constructor
  · have map := map_raw h.hn
    have eq := eq_vec h.hn good.1
    rw [map.g3_q852, reps_map h.hn, h.reduction, ← (IsMap.intCast _).g3_q852, map.vec_scale_q852,
      map.ofNat] at eq
    exact eq
  · intro prim
    exact good.2.resolve_left (prim.not_zero h.hp h.dp (reps_map h.hn v))

include h in
lemma integral (d : 3 ∣ C.n) : Integral A := by
  intro v
  have aux (x : ℤ) (y : ZMod C.n) (he : (x : ZMod C.n) = 3*y) : x = 3 * (x/3) := by
    symm
    apply Int.mul_ediv_cancel'
    have z : (3:ZMod 3) = 0 := by decide
    have q := congrArg (ZMod.castHom d (ZMod 3)) he
    rw [map_intCast, map_mul, map_ofNat, z, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at q
    exact q
  have e := (h.each v).1
  exact Vec.ext (aux _ _ (congrArg Vec.x e))
    (aux _ _ (congrArg Vec.y e))
    (aux _ _ (congrArg Vec.z e))

/-- If 3x = 3y, then three times a bilinear form evaluated at (x,x) and at
(y,y) agree. So computing t with an approximate g mod n only loses one
factor of 3. -/
lemma three_bilinear (M : Mat (ZMod C.n)) (x y : Vec (ZMod C.n))
    (he : x.scale 3 = y.scale 3) :
    3 * x.dot (M.mulVec x) = 3 * y.dot (M.mulVec y) := by
  rw [← Vec.scale_dot_q852, he, Vec.scale_dot_q852, ← Vec.dot_scale_q852, ← Mat.mulVec_scale,
    he, Mat.mulVec_scale, Vec.dot_scale_q852]

lemma idx_eq (int : Integral A) (v : Vec ℤ) :
    C.idx h.B (reps C.n v) = index C.n C.k (A.q v) (A.h v) (t A v) := by
  have m := map_raw h.hn
  have i := IsMap.intCast (ZMod C.n)
  have qeq : ρ (h.B.q (reps C.n v)) = A.q v := by
    rw [m.q_q852, h.reduction, reps_map h.hn, i.q_q852]
  have heq : ρ (h.B.h (reps C.n v)) = A.h v := by
    rw [m.h_q852, h.reduction, reps_map h.hn, i.h_q852]
  have teq : 3 * ρ (that h.B (reps C.n v)) = 3 * ↑(t A v) := by
    rw [that, m.dot, m.mulVec_q852, m.adj_q852, m.M_q852, h.reduction, reps_map h.hn,
      t, i.dot, i.mulVec_q852, i.adj_q852, i.M_q852]
    apply three_bilinear
    rw [← (h.each v).1, int v, i.vec_scale_q852, i.ofNat]
  rw [Config.idx, index, res_int h.hn qeq, res_int h.hn heq, h.third_res teq]

include h

lemma ok (int : Integral A) (v : Vec ℤ) (prim : Primitive v) :
    maskTest C.n C.k C.mask (A.q v) (A.h v) (t A v) = true := by
  have m := (h.each v).2 prim
  rw [h.idx_eq int] at m
  exact m

lemma obstruction (int : Integral A) {v w : Vec ℤ} (prim : Primitive (v.cross w))
    (l : maskTest C.n C.k C.left (A.q v) (A.h v) (t A v) = true)
    (r : maskTest C.n C.k C.right (A.q w) (A.h w) (t A w) = true) :
    False := by
  have map : ((reps C.n v).cross (reps C.n w)).map ρ = (v.cross w).map (↑) := by
    rw [(map_raw h.hn).cross_q852, reps_map h.hn, reps_map h.hn, (IsMap.intCast _).cross_q852]
  apply prim.not_zero h.hp h.dp map
  have chk := h.scan
  simp only [Config.scan, Config.survey, Bool.and_eq_true, every_spec, keep_filter,
    List.mem_filter, Config.flags] at chk
  refine chk.2 _ ⟨reps_mem h.hn v, ?_⟩ _ ⟨reps_mem h.hn w, ?_⟩
  · rw [h.idx_eq int]; exact l
  · rw [h.idx_eq int]; exact r

end Scanned

lemma swap {v w : Vec ℤ} (p : Primitive (v.cross w)) : Primitive (w.cross v) := by
  obtain ⟨u,hu⟩ := p
  exact ⟨-u, by rw [← Vec.cross_anticomm v, Vec.neg_dot, Vec.dot_neg, hu, neg_neg]⟩

lemma legal (h4 : Scanned c4 A) (h5 : Scanned c5 A) (h9 : Scanned c9 A) : Legal A := by
  have int := h9.integral (by decide)
  refine ⟨int, fun v p => ⟨h4.ok int v p, h5.ok int v p, h9.ok int v p⟩, ?_⟩
  -- First mod 5 rules out one of the exceptions having q = 3.
  have ne {v w : Vec ℤ} {i j : ℤ} (p : Primitive (v.cross w))
      (hv : row A v i ∈ exceptions) (hw : row A w j ∈ exceptions) :
      (row A v i).q ≠ 3 := by
    intro q3
    refine h5.obstruction int p ?_ ?_ <;> simp only [c5]
    · exact bits_mem (d := row A v i) (List.mem_filter.mpr ⟨hv, beq_iff_eq.mpr q3⟩)
    · exact bits_mem (d := row A w j) hw
  -- Now mod 9 rules out the remaining pairs.
  intro v w i j p hv hw
  refine h9.obstruction int p ?_ ?_ <;> simp only [c9]
  · exact bits_mem (d := row A v i) (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr (ne p hv hw)⟩)
  · exact bits_mem (d := row A w j) (List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr (ne (swap p) hw hv)⟩)

/-! ## Initial label, and Bezout correction -/

lemma bezout (s : Solution) : IsCoprime (s.z^3) (s.u^2) := by
  have h : IsCoprime (s.z^7) (s.u^2) := by
    rw [← s.eqn, show s.u^4 = s.u^2 * s.u^2 from pow_add s.u 2 2]
    exact (cop s).symm.pow_left.mul_add_left_left _
  exact h.of_isCoprime_of_dvd_left (pow_dvd_pow _ (by decide))

lemma correct {d : Vec ℤ} {r s : ℤ} (h : r*d.x^3 + s*d.z = 1) :
    a1 d r * d.x^3 + b1 d s * d.z = 1 := by
  unfold a1 b1
  have he : error d = 1 - (a0 d * d.x^3 + b0 d * d.z) := rfl
  linear_combination error d * h + he

theorem local_of_checked (chk : Checked) : LocalGoal := by
  intro s
  obtain ⟨a,b,bez⟩ := bezout s
  refine ⟨_, _, correct (d := label s) (r := a) (s := b) bez,
    legal (scanned _ _ _ chk.1 ?_) (scanned _ _ _ chk.2.1 ?_) (scanned _ _ _ chk.2.2 ?_)⟩
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro x
    dsimp only [c4,c5,c9]
    omega

end OAI.NumberTheory.Beal.Klein.Initial
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Initial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# (3,4,7): from a solution to a lattice and candidate

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

theorem candidateGoal_q852_oai [PhysicalTheory] [GeometryTheory] : SiftGoal → CandidateGoal :=
  candidate_of_local (local_of_checked checked_q852)

end OAI.NumberTheory.Beal.Klein.Initial
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Initial.candidateGoal_q852_oai := @OAI.NumberTheory.Beal.Klein.Initial.candidateGoal_q852_oai
