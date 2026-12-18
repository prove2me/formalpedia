-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Edwards.Search.zero_impossible_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:40.344482+00:00
-- url     : https://prove2.me/submissions/0aa2103c-c6d7-4e0d-a46d-93efdc708b9b

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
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
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Form
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

variable {R S : Type}

namespace Form

lemma get_ofFn (f : Slot → R) (i : Slot) : (ofFn f).get i = f i := by
  cases i <;> rfl

lemma ext {v w : Form R} (h : ∀ i, v.get i = w.get i) : v = w :=
  congrArg ofFn (funext h)

lemma get_map (f : R → S) (v : Form R) (i : Slot) :
    (v.map f).get i = f (v.get i) := by
  cases i <;> rfl

lemma get_scale [Mul R] [Pow R ℕ] (v : Form R) (a : R) (i : Slot) :
    (v.scale a).get i = a^i.deg * v.get i := by
  cases i <;> rfl

end Form

variable [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [SMul ℕ R]

/- Universal charts: the form in the frame (P, rotated normalized gradient at P)
where we take the gradient of either the form Z or its normalized Hessian Y.
These are formulas in the invariants (x,y,z) at P. -/

variable [Zero S] [Add S] [Sub S] [Neg S] [Mul S] [Pow S ℕ] [SMul ℕ S]

namespace Preserves

variable {f : R → S} (h : Preserves f)
include h

lemma scale (v : Form R) (a : R) :
    (v.scale a).map f = (v.map f).scale (f a) := by
  refine Form.ext fun i => ?_
  rw [Form.get_map, Form.get_scale, h.mul, h.pow, Form.get_scale, Form.get_map]

lemma shear (v : Form R) (a : R) :
    (v.shear a).map f = (v.map f).shear (f a) := by
  simp only [Form.map, Form.shear, h.add, h.mul, h.smul]

lemma eval (v : Form R) (m : R) (n : ℕ) :
    (f (v.eval m n).1, f (v.eval m n).2) = (v.map f).eval (f m) n := by
  simp only [Form.map, Form.eval, Form.hor10, h.add, h.mul, h.sub, h.pow, h.smul]

lemma map_chartY (x y z : R) :
    (chartY x y z).map f = chartY (f x) (f y) (f z) := by
  simp only [Form.map, chartY, h.add, h.neg, h.sub, h.mul, h.pow, h.smul]

end Preserves

lemma intCast_preserves (A : Type) [CommRing A] : Preserves (Int.cast : ℤ → A) := by
  constructor <;> simp [nsmul_eq_mul]

end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_IntegerDifference
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Raw signed integers for kernel checkers

Represent an integer as a pair of naturals, denoting the difference. Arithmetic
is expressed as circuits of primitive operations (see also `OAI.NumberTheory.Beal.Tactic.InlineNat`).

Shared by the Edwards and Klein arguments.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

namespace Diff

lemma val_mk (p n : ℕ) : val ⟨p,n⟩ = (p:ℤ) - n := rfl

lemma val_nat (n : ℕ) : (nat n).val = n := by simp [nat, val]

lemma pos_eq (a : Diff) : a.pos = a.val.toNat := by unfold pos val; omega

lemma neg_eq (a : Diff) : a.neg = (-a.val).toNat := by unfold neg val; omega

lemma mag_eq (a : Diff) : a.mag = a.val.natAbs := by rw [mag,pos_eq,neg_eq]; omega

lemma val_pow (a : Diff) (k : ℕ) : (a^k).val = a.val ^ k := by
  change ((a.mag^k : ℕ):ℤ) - ((2*(k%2) * a.neg^k : ℕ):ℤ) = _
  rw [mag_eq, neg_eq, Nat.cast_pow, Int.natCast_natAbs]
  rcases Nat.even_or_odd k with h | h
  · simp [Nat.even_iff.mp h, h.pow_abs]
  · rw [Nat.odd_iff.mp h, mul_one, Nat.cast_mul, Nat.cast_pow]
    rcases le_total 0 a.val with ha | ha
    · simp [abs_of_nonneg ha, Int.toNat_of_nonpos (neg_nonpos.mpr ha), show k ≠ 0 by have := Nat.odd_iff.mp h; omega]
    · rw [abs_of_nonpos ha, Int.toNat_of_nonneg (neg_nonneg.mpr ha), h.neg_pow]
      push_cast
      ring

lemma val_zero : val 0 = 0 := rfl

lemma val_neg (x : Diff) : (-x).val = -x.val := by
  change val ⟨x.n,x.p⟩ = _
  simp [val]

lemma val_add (x y : Diff) : (x+y).val = x.val + y.val := by
  change val ⟨x.p+y.p,x.n+y.n⟩ = _
  simp only [val,Nat.cast_add]
  omega

lemma val_sub (x y : Diff) : (x-y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add,val_neg,sub_eq_add_neg]

lemma val_mul (x y : Diff) : (x*y).val = x.val * y.val := by
  change val ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩ = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  ring

lemma val_smul (k : ℕ) (x : Diff) : (k • x).val = k • x.val := by
  change val ⟨k*x.p,k*x.n⟩ = _
  simp [val,mul_sub]

lemma part_div (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x*d).toNat / d = x.toNat := by
  have dn : 0 ≤ (d:ℤ) := by omega
  rcases le_total 0 x with hx | hx
  · rw [Int.toNat_mul hx dn, Int.toNat_natCast, Nat.mul_div_cancel _ hd]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx dn),
      Nat.zero_div, Int.toNat_of_nonpos hx]

lemma val_quot {a b : Diff} {x : ℤ} (hb : b.val ≠ 0) (h : a.val = b.val * x) :
    (a.quot b).val = x := by
  have he : (a*b).val = x * ((b.mag^2 : ℕ):ℤ) := by
    rw [val_mul,h,mag_eq,Nat.cast_pow,Int.natAbs_sq]
    ring
  have hd : 0 < b.mag^2 := pow_pos (by rwa [mag_eq, Int.natAbs_pos]) _
  simp only [quot, val_mk, pos_eq, neg_eq, he, ← neg_mul, part_div _ hd]
  omega

end Diff

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Search
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checker for nonexistence of obstructions

See Form for context/credits, Spec for the obstruction specification we target,
and Pair.Sieve for a kernel-friendly bit sieve.

Here just the algorithm. Soundness proof and concrete kernel computation separately,
so this can import little.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards.Search

/-! ## Infrastructure -/

/-! ## Final tests on recovered forms -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma eval_eq : eval = Form.eval := by delta Add.add HAdd.hAdd HMod.hMod HMul.hMul HPow.hPow HSMul.hSMul HSub.hSub Mod.mod Mul.mul NPow.npow NPow.ofPow NPow.toPow Nat.instMod NatPow.pow Neg.neg OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.instNeg OAI.NumberTheory.Beal.Diff.instPowNat OAI.NumberTheory.Beal.Diff.instSMulNat OAI.NumberTheory.Beal.Diff.instSub OAI.NumberTheory.Beal.Diff.mag OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.neg OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Diff.pos OAI.NumberTheory.Beal.Edwards.Form.a0 OAI.NumberTheory.Beal.Edwards.Form.a1 OAI.NumberTheory.Beal.Edwards.Form.a10 OAI.NumberTheory.Beal.Edwards.Form.a11 OAI.NumberTheory.Beal.Edwards.Form.a12 OAI.NumberTheory.Beal.Edwards.Form.a2 OAI.NumberTheory.Beal.Edwards.Form.a3 OAI.NumberTheory.Beal.Edwards.Form.a4 OAI.NumberTheory.Beal.Edwards.Form.a5 OAI.NumberTheory.Beal.Edwards.Form.a6 OAI.NumberTheory.Beal.Edwards.Form.a7 OAI.NumberTheory.Beal.Edwards.Form.a8 OAI.NumberTheory.Beal.Edwards.Form.a9 OAI.NumberTheory.Beal.Edwards.Form.eval OAI.NumberTheory.Beal.Edwards.Form.hor10 OAI.NumberTheory.Beal.Edwards.Search.eval OfNat.ofNat Pow.pow SMul.smul Sub.sub instAddNat instHAdd instHMod instHMul instHPow instHSMul instHSub instMulNat instNatPowNat instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma reject_eq : reject = rejectBody := by delta Add.add BEq.beq Bool.casesOn Decidable.casesOn Decidable.decide HAdd.hAdd HMod.hMod HMul.hMul HPow.hPow HSub.hSub Mod.mod Mul.mul NPow.npow NPow.ofPow NPow.toPow Nat.decEq Nat.decEq.match_1 Nat.instMod NatPow.pow Neg.neg Not OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instNeg OAI.NumberTheory.Beal.Diff.instPowNat OAI.NumberTheory.Beal.Diff.mag OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.neg OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Diff.pos OAI.NumberTheory.Beal.Edwards.Search.reject OAI.NumberTheory.Beal.Edwards.Search.rejectBody OfNat.ofNat Pow.pow Prod.fst Prod.snd Sub.sub bne instAddNat instBEqOfDecidableEq instDecidableEqNat instHAdd instHMod instHMul instHPow instHSub instMulNat instNatPowNat instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

/-! ## Reconstructing from chart data -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma shear_eq : shear = Form.shear := by delta Add.add HAdd.hAdd HMul.hMul HSMul.hSMul Mul.mul OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.instSMulNat OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Edwards.Form.a0 OAI.NumberTheory.Beal.Edwards.Form.a1 OAI.NumberTheory.Beal.Edwards.Form.a10 OAI.NumberTheory.Beal.Edwards.Form.a11 OAI.NumberTheory.Beal.Edwards.Form.a12 OAI.NumberTheory.Beal.Edwards.Form.a2 OAI.NumberTheory.Beal.Edwards.Form.a3 OAI.NumberTheory.Beal.Edwards.Form.a4 OAI.NumberTheory.Beal.Edwards.Form.a5 OAI.NumberTheory.Beal.Edwards.Form.a6 OAI.NumberTheory.Beal.Edwards.Form.a7 OAI.NumberTheory.Beal.Edwards.Form.a8 OAI.NumberTheory.Beal.Edwards.Form.a9 OAI.NumberTheory.Beal.Edwards.Form.shear OAI.NumberTheory.Beal.Edwards.Search.shear OfNat.ofNat SMul.smul instAddNat instHAdd instHMul instHSMul instMulNat instOfNatNat; (try dsimp only); try rfl

/-! ## z = 0

Write b,c for slots 1 and 2. In this case we must have
1 ≤ b ≤ 300, y = -b², x = b³, |c| ≤ b and 4b ∣ 3c².
Use chart Y to recover the form.
-/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma frameY_eq : frameY = frameYBody := by delta Add.add HAdd.hAdd HMod.hMod HMul.hMul HPow.hPow HSMul.hSMul HSub.hSub Mod.mod Mul.mul NPow.npow NPow.ofPow NPow.toPow Nat.instMod NatPow.pow Neg.neg OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.instNeg OAI.NumberTheory.Beal.Diff.instPowNat OAI.NumberTheory.Beal.Diff.instSMulNat OAI.NumberTheory.Beal.Diff.instSub OAI.NumberTheory.Beal.Diff.instZero OAI.NumberTheory.Beal.Diff.mag OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.nat OAI.NumberTheory.Beal.Diff.neg OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Diff.pos OAI.NumberTheory.Beal.Edwards.Form.a0 OAI.NumberTheory.Beal.Edwards.Form.a1 OAI.NumberTheory.Beal.Edwards.Form.a10 OAI.NumberTheory.Beal.Edwards.Form.a11 OAI.NumberTheory.Beal.Edwards.Form.a12 OAI.NumberTheory.Beal.Edwards.Form.a2 OAI.NumberTheory.Beal.Edwards.Form.a3 OAI.NumberTheory.Beal.Edwards.Form.a4 OAI.NumberTheory.Beal.Edwards.Form.a5 OAI.NumberTheory.Beal.Edwards.Form.a6 OAI.NumberTheory.Beal.Edwards.Form.a7 OAI.NumberTheory.Beal.Edwards.Form.a8 OAI.NumberTheory.Beal.Edwards.Form.a9 OAI.NumberTheory.Beal.Edwards.Form.scale OAI.NumberTheory.Beal.Edwards.Search.frameY OAI.NumberTheory.Beal.Edwards.Search.frameYBody OAI.NumberTheory.Beal.Edwards.chartY OfNat.ofNat Pow.pow SMul.smul Sub.sub Zero.toOfNat0 Zero.zero instAddNat instHAdd instHMod instHMul instHPow instHSMul instHSub instMulNat instNatPowNat instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

/-! ## z ≠ 0

For each Z₀ = |z|, sieve y' (equal to y if z < 0; -y otherwise) using
Z₀⁵ - y'³ = ±x². Since z ≠ 0, we can recover the form from chart Z and
b (slot 1) alone. Prune b using z*c = y+b² and the bound on |c|.
-/

end OAI.NumberTheory.Beal.Edwards.Search
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Verify
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

section

namespace OAI.NumberTheory.Beal.Edwards.Search

set_option Elab.async false
set_option maxHeartbeats 3000000

theorem zero_verified : loop 300 (fun i => zeroCase (i+1)) = true := by decide +kernel

end OAI.NumberTheory.Beal.Edwards.Search
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Sound
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exclusion of obstructions by the checker

See Form for context/credits.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards.Search

/-! ## Infrastructure -/

lemma preserves : Preserves Diff.val :=
  ⟨Diff.val_zero, Diff.val_add, Diff.val_neg, Diff.val_sub,
    Diff.val_mul, Diff.val_pow, Diff.val_smul⟩

lemma loop_ok {n i : ℕ} {p : ℕ → Bool} (h : loop n p) (hi : i < n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Bool.rec (motive := fun _ => Bool) false (loop n p) (p n) = true at h
    cases e : p n
    · rw [e] at h
      contradiction
    rw [e] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih h lt
    · exact e

lemma both_ok {x : ℤ} {p : Diff → Bool} (h : both x.natAbs p) :
    ∃ a : Diff, a.val = x ∧ p a := by
  simp only [both, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  by_cases hx : 0 ≤ x
  · exact ⟨_, by rw [Diff.val_nat, Int.natAbs_of_nonneg hx], h.1⟩
  · exact ⟨-Diff.nat x.natAbs, by rw [preserves.neg, Diff.val_nat]; omega, h.2.resolve_left (by omega)⟩

lemma no_gap {x e r : ℕ} (h : r^e < x^e) (h' : x^e < (r+1)^e) : False := by
  rcases le_or_gt x r with le | lt
  · exact (Nat.pow_le_pow_left le _).not_gt h
  · exact (Nat.pow_le_pow_left lt _).not_gt h'

/-! ## Final tests -/

lemma content_dvd (v : Form Diff) (i : Slot) :
    (content v : ℤ) ∣ (decode v).get i := by
  rw [decode, Form.get_map]
  suffices hd : content v ∣ (v.get i).mag by
    rw [Diff.mag_eq] at hd
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd
  have mem : i ∈ slots := by cases i <;> simp [slots]
  unfold content
  generalize slots = xs at mem ⊢
  induction xs with
  | nil => simp at mem
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl|hm
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hm)

lemma eval_empty {R : Type} [CommRing R] (m : R) (n : ℕ) :
    (Form.ofFn (fun _ => 0)).eval m n = (0,0) := by
  simp [Form.eval, Form.ofFn, Form.hor10]

lemma content_one (v : Form Diff) (l : Last (decode v)) : content v = 1 := by
  obtain ⟨m,n,_,_,_,b⟩ := l.represents
  let d := content v
  have empty : (decode v).map (Int.cast (R := ZMod d)) = Form.ofFn (fun _ => 0) := by
    refine Form.ext fun i => ?_
    rw [Form.get_map, Form.get_ofFn, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact content_dvd v i
  have ee := (intCast_preserves (ZMod d)).eval (decode v) m n
  rw [empty, eval_empty, Prod.mk.injEq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at ee
  have hd := Int.dvd_gcd ee.1 ee.2
  rw [b.primitive] at hd
  exact Nat.eq_one_of_dvd_one hd

lemma val_eval (v : Form Diff) (m : Diff) (n : ℕ) :
    ((eval v m n).1.val, (eval v m n).2.val) = (decode v).eval m.val n := by
  rw [eval_eq, decode, preserves.eval]

lemma ht_eval (v : Form Diff) (m : Diff) (n : ℕ) :
    ht (eval v m n) = height ((decode v).eval m.val n) := by
  rw [← val_eval]
  simp only [ht, Diff.mag_eq, height]

lemma reject_ok (zy : Diff × Diff) (h : reject zy) (b : Bad zy.1.val zy.2.val) : False := by
  obtain ⟨u,hu,eqn⟩ := b.equation
  have hd : (-(zy.1^5 + zy.2^3)).pos = u^4 := by
    rw [Diff.pos_eq, preserves.neg, preserves.add, Diff.val_pow, Diff.val_pow,
      neg_eq_of_add_eq_zero_right eqn, ← Nat.cast_pow, Int.toNat_natCast]
  have hp : zy.1.val.natAbs.gcd zy.2.val.natAbs = 1 := b.primitive
  rw [reject_eq] at h
  simp only [rejectBody, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.ble_eq, not_le, Diff.mag_eq, hd] at h
  rcases h with (((g | e) | e) | e) | gap
  · exact g hp
  · exact b.nonzeroZ (by omega)
  · exact b.nonzeroY (by omega)
  · exact (pow_pos hu _).ne' e
  · exact no_gap gap.1 gap.2

lemma finish_ok (v : Form Diff) (h : finish v) (l : Last (decode v)) : False := by
  simp only [finish, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ht_eval,
    preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_one] at h
  rcases h with (((ne | lt) | lt) | lt) | scan
  · exact ne (content_one v l)
  · exact l.small1.not_gt lt
  · exact l.small2.not_gt lt
  · exact l.small3.not_gt lt
  obtain ⟨m,n,bm,bn,cp,b⟩ := l.represents
  let k := (m+25).toNat
  let t : Diff := ⟨k,25⟩
  have hk : k < 51 := by dsimp [k]; omega
  have et : t.val = m := by dsimp only [t,k,Diff.val]; omega
  have row := loop_ok scan hk
  change loop 16 _ = true at row
  have hh := loop_ok row (show n < 16 by omega)
  change ((t.mag.gcd n != 1) || reject (eval v t n)) = true at hh
  rw [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | r
  · apply ne
    rw [Diff.mag_eq, et]
    exact cp
  · apply reject_ok _ r
    have ee := val_eval v t n
    rw [et] at ee
    rw [← ee] at b
    exact b

/-! ## Recovery -/

lemma recover_ok {w : Form Diff} {d k : Diff} {v : Form ℤ}
    (h : recover w d k) (hd : d.val ≠ 0)
    (eqn : v.scale d.val = (decode w).shear k.val) (l : Last v) : False := by
  let u := shear w k
  have ee : u.map Diff.val = v.scale d.val := by
    simp only [u, shear_eq, preserves.shear, eqn, decode]
  have ev (i : Slot) : (u.get i).val = d.val^i.deg * v.get i := by
    rw [← Form.get_map Diff.val, ee, Form.get_scale]
  have ex (i : Slot) : (u.get i).mag % d.mag^i.deg = 0 := by
    rw [Diff.mag_eq, ev, Int.natAbs_mul, Int.natAbs_pow, Diff.mag_eq, Nat.mul_mod_right]
  simp only [recover, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with (ne | ne) | f
  · exact ne (ex .i11)
  · exact ne (ex .i12)

  have eu : decode (unscale u d) = v := by
    refine Form.ext fun i => ?_
    rw [decode, Form.get_map, unscale, Form.get_ofFn]
    refine Diff.val_quot (by rw [Diff.val_pow]; exact pow_ne_zero _ hd) ?_
    rw [Diff.val_pow, ev]
  apply finish_ok _ f
  show Last (decode (unscale u d))
  rwa [eu]

lemma loop_positive {n : ℕ} {p : ℕ → Bool}
    (h : loop n (fun i => p (i+1))) {i : ℕ} (hi : 0 < i) (bi : i ≤ n) : p i := by
  cases i with
  | zero => omega
  | succ k =>
    have hh := loop_ok h (show k < n from bi)
    exact hh

/-! ## z = 0 -/

lemma zero_impossible_q852_oai {v : Form ℤ} {x y : ℤ} (o : Obstruction v x y 0) : False := by
  have hy := o.nonzero.resolve_left (by simp)
  have ey : y = -v.a1^2 := by simpa using o.hessian
  have ex : x = v.a1^3 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [o.jacobian, ey]
    ring
  have hb : 0 < v.a1 := by
    have nx := o.nonneg
    rw [ex] at nx
    have nn : 0 ≤ v.a1 := (show Odd 3 from ⟨1,rfl⟩).pow_nonneg_iff.mp nx
    exact lt_of_le_of_ne nn fun e => hy (by simp [ey, ← e])

  let b := v.a1.natAbs
  have eb : (b:ℤ) = v.a1 := Int.natAbs_of_nonneg hb.le
  have hz : zeroCase b :=
    loop_positive (p := zeroCase) zero_verified (by omega)
      (by have := o.boundB; dsimp [b]; omega)

  have ed : (-Diff.nat (2*b^2)).val = 2*y := by
    rw [preserves.neg, Diff.val_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, eb, ey, mul_neg]
  have cw : decode (frameY b) = (chartY x y 0).scale 2 := by
    rw [decode, frameY_eq, frameYBody, preserves.scale, preserves.map_chartY]
    simp only [preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_pow, Nat.cast_ofNat,
      eb, ex, ey]

  have bc : v.a2.natAbs < b+1 := by have := o.boundC; dsimp [b]; omega
  simp only [zeroCase] at hz
  have hh := loop_ok hz bc
  simp only [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | s
  · apply ne
    rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast]
    refine ⟨v.a3, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, eb]
    norm_num
    have rel := o.transvectant
    rw [zero_mul] at rel
    omega
  obtain ⟨k,ek,hk⟩ := both_ok s
  refine recover_ok hk (by rw [ed]; omega) ?_ o.last
  rw [ed, cw, o.recoverY, preserves.neg, preserves.smul, ek, nsmul_eq_mul,
    eb, zero_mul, zero_sub]

/-! ## z ≠ 0 -/

end OAI.NumberTheory.Beal.Edwards.Search
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Edwards.Search.zero_impossible_q852_oai := @OAI.NumberTheory.Beal.Edwards.Search.zero_impossible_q852_oai
