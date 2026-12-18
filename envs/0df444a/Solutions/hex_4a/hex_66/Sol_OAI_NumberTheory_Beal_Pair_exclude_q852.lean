-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Pair.exclude_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:05.541484+00:00
-- url     : https://prove2.me/submissions/bf23bae5-e360-4a2e-b81b-510e789ddc0e

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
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
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Theorems.hex_5d.hex_4c.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_q852
import Theorems.hex_be.hex_37.Thm_OAI_NumberTheory_Beal_PrimitiveSum_bac_q852

section
-- module Solutions.OAIQ852BL.Beal_PrimitiveSum
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared interface for estimates on primitive sums -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {a b c k m : ℕ}

lemma Full.mono (h : Full k a) (le : m ≤ k) : Full m a :=
  fun p hp hd => le.trans (h p hp hd)

lemma Full.pow (h : 0 < a) (k : ℕ) : Full k (a^k) := by
  intro p hp hd
  have ha := hp.dvd_of_dvd_pow hd
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right k (hp.factorization_pos_of_dvd h.ne' ha)

namespace PrimitiveSum

lemma acb (h : PrimitiveSum a b c) : PrimitiveSum a c b :=
  ⟨h.a_pos, h.c_pos, h.b_pos, h.ac, h.bc.symm, h.ab, by have := h.eqn; omega⟩

lemma bca (h : PrimitiveSum a b c) : PrimitiveSum b c a := h.bac_q852.acb

lemma a_le (h : PrimitiveSum a b c) : a ≤ b+c := by have := h.eqn; omega
lemma b_le (h : PrimitiveSum a b c) : b ≤ a+c := h.bac_q852.a_le

lemma logb_le (h : PrimitiveSum a b c) : log b ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.b_pos)
    (by exact_mod_cast (le_max_left b c).trans (le_max_right a _))

lemma logc_le (h : PrimitiveSum a b c) : log c ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.c_pos)
    (by exact_mod_cast (le_max_right b c).trans (le_max_right a _))

end PrimitiveSum

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Divisibility
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local obstruction at other primes

Over `R = ℤ/qℤ`, let `τ^2 = 1-τ` and `r^2 = τ*r-1`. Thus `Φ₅(r)=0`.
Apply `twist`, then take the relative norm to the quadratic algebra
generated by `τ`. This gives the condition

`x² + τ*x*y + y² = (2-τ)^d * (2+τ)^u * a³`.

We apply this with `u=1` and `q=2,9,19`. See `FifthBase.lean` for background.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth
open QuadraticAlgebra

private theorem root {R : Type} [CommRing R] {τ : R}
    (ht : τ^2 + τ - 1 = 0) :
    phi (ω : QuadraticAlgebra R (-1) τ) = 0 := by
  -- r²=(-1,τ), r³=(-τ,τ²-1), r⁴=(1-τ²,τ³-2τ).
  ext <;> simp [phi, pow_succ]
  · linear_combination -ht
  · linear_combination τ * ht

private theorem norm_condition {R : Type} [CommRing R] {τ : R}
    {x y b : ℤ} {d : ℕ} (ht : τ^2 + τ - 1 = 0)
    (h : Conditions x y b d 1) :
    ∃ a : R, (2-τ)^d * (2+τ) * a^3 =
      (x : R)^2 + τ * (x : R) * (y : R) + (y : R)^2 := by
  let r : QuadraticAlgebra R (-1) τ := ω
  obtain ⟨a, ha⟩ := h.twist r (root ht)
  have hm : norm (r-1) = 2-τ := by simp [norm_def, r] <;> ring
  have hp : norm (1+r) = 2+τ := by simp [norm_def, r] <;> ring
  refine ⟨norm a, ?_⟩
  rw [pow_one] at ha
  rw [← hm, ← hp, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← ha]
  simp [norm_def, r, re_intCast, im_intCast]
  ring

variable {x y b : ℤ}

private theorem coeff {d : ℕ} (h : Conditions x y b d 1) (q : ℕ) :
    ∃ a c : ZMod q,
      (val d a c).re + 2*(val d a c).im = ((x : ZMod q)+(y : ZMod q))^2 ∧
      (val d a c).im = (x : ZMod q) * (y : ZMod q) := by
  have ht : (ω : Quad q)^2 + ω - 1 = 0 := by ext <;> simp [pow_two]
  obtain ⟨⟨a,c⟩, he⟩ := norm_condition ht h
  change val d a c = _ at he
  exact ⟨a,c, by rw [he]; simp [pow_two, re_intCast, im_intCast] <;> ring⟩

theorem other11 (h : Conditions x y b 1 1) : False := by
  obtain ⟨a,c,hre,him⟩ := coeff h 2
  have small : ∀ a c x y : ZMod 2,
      (val 1 a c).re + 2*(val 1 a c).im = (x+y)^2 →
      (val 1 a c).im = x*y →
      x=0 ∧ y=0 := by decide +kernel
  obtain ⟨hx,hy⟩ := small a c _ _ hre him
  have hp := h.primitive.intCast (R := ZMod 2)
  rw [hx, hy] at hp
  exact not_isCoprime_zero_zero hp

private theorem apply_checked (h : Conditions x y b 0 1)
    {p : ℤ} (q : ℕ) (hp : Prime p) (hpq : p ∣ (q : ℤ)) (ck : Checked q) :
    p ∣ b := by
  suffices h0 : (b : ZMod q)^3 = 0 by
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hp.dvd_of_dvd_pow (hpq.trans h0)
  obtain ⟨a,c,hre,him⟩ := coeff h q
  have hs : (x : ZMod q) + (y : ZMod q) = (b : ZMod q)^3 := by
    simpa using congrArg (Int.cast (R := ZMod q)) h.sum
  rcases ck a c b with h0 | nh | nh
  · exact h0
  · rw [hs] at hre
    exact (nh hre).elim
  · exact (nh y (by rw [← hs, add_sub_cancel_right]; exact him)).elim

private theorem ck2 : Checked 2 := by unfold Checked; decide +kernel
private theorem ck9 : Checked 9 := by unfold Checked; decide +kernel
set_option maxHeartbeats 2000000 in
private theorem ck19 : Checked 19 := by unfold Checked; decide +kernel

theorem other01 (h : Conditions x y b 0 1) :
    2 ∣ b ∧ 3 ∣ b ∧ 19 ∣ b :=
  ⟨apply_checked h 2 (by decide) (by decide) ck2,
   apply_checked h 9 (by decide) (by decide) ck9,
   apply_checked h 19 (by decide) (by decide) ck19⟩

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_FifthDescent
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent over the fifth cyclotomic field

See `FifthBase.lean` for background and interface.
The UFD step uses Mathlib's `IsCyclotomicExtension.Rat.five_pid`. We
avoid tracking all conjugates at once by directly using the quartic
cofactor of `x + ζ*y`, which reduces to `5*(ζ*y)^4` modulo it.
-/

set_option autoImplicit false
open NumberField
namespace OAI.NumberTheory.Beal.Pair.Fifth

/-! ## Factorization -/

private lemma cop_add {R : Type*} [CommRing R] {x y : R}
    (h : IsCoprime x y) : IsCoprime (x+y) y := by
  simpa using h.add_mul_left_left 1

private lemma factor {R : Type*} [CommRing R] {x y a b : R}
    (h : IsCoprime x y) (hab : IsCoprime a b) (ha : IsCoprime a 5)
    (hs : x+y = b*a) : ∃ c, IsCoprime a c ∧ a*c = x^5+y^5 := by
  let t := b*a
  let w := -(10 * y^3) + t * (10 * y^2 + t * (-(5 * y) + t))
  refine ⟨b * (5 * y^4 + a * (b * w)), ?_, ?_⟩
  · have hy := cop_add h
    rw [hs] at hy
    exact hab.mul_right ((ha.mul_right hy.of_mul_left_right.pow_right).add_mul_left_right _)
  · rw [show x = b*a-y by rw [← hs, add_sub_cancel_right]]
    dsimp [t, w]
    ring

private lemma sum_descent {x y z : ℤ} (h : IsCoprime x y)
    (hz : x^5+y^5 = z^3) :
    ∃ (d : ℕ) (b : ℤ), (d = 0 ∧ IsCoprime (x+y) 5 ∨ d = 1) ∧
      x+y = 25^d * b^3 := by
  have o : Odd (3 : ℕ) := ⟨1, rfl⟩
  have p : Prime (5 : ℤ) := by decide
  by_cases hd : 5 ∣ x+y
  · -- the quartic cofactor has exactly one factor of five
    obtain ⟨k, hk⟩ := hd
    let w := -(2 * y^3) + 5*k * (2 * y^2 + 5*k * (-y + k))
    let g := y^4 + (x+y) * w
    have hg : IsCoprime (x+y) g :=
      (cop_add h).pow_right.add_mul_left_right w
    have h5g : IsCoprime (5 * (x+y)) g :=
      (hg.of_isCoprime_of_dvd_left ⟨k, hk⟩).mul_left hg
    have eqn : 5 * (x+y) * g = z^3 := by
      unfold g w
      rw [← hz, hk, show x = 5*k-y by omega]
      ring
    obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left h5g o eqn
    have : 5 ∣ b := p.dvd_of_dvd_pow (show (5:ℤ) ∣ b ^ 3 by rw [← hb]; exact dvd_mul_right ..)
    obtain ⟨b', rfl⟩ := this
    refine ⟨1, b', .inr rfl, ?_⟩
    rw [mul_pow] at hb
    rw [pow_one]
    omega
  · have hc := (p.irreducible.coprime_iff_not_dvd.mpr hd).symm
    obtain ⟨c, hc', eqn⟩ := factor h isCoprime_one_right hc (one_mul _).symm
    obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hc' o (eqn.trans hz)
    exact ⟨0, b, .inl ⟨rfl, hc⟩, by rw [pow_zero, one_mul]; exact hb⟩

/-- Absorb the ramified prime so that the remaining factor is prime
to `5`, without needing any ideal factorization. -/
private lemma ramified {R : Type*} [CommRing R] {x y b r : R} {d : ℕ}
    (hr : phi r = 0) (h : IsCoprime x y)
    (hd : d = 0 ∧ IsCoprime (x+y) 5 ∨ d = 1)
    (hs : x+y = 25^d * b^3) :
    ∃ a : R, x + r*y = (r-1)^d * a ∧ IsCoprime a ((r-1)^d) ∧ IsCoprime a 5 := by
  let p := r-1
  have he : p^4 + 5 * (p * (p^2 + 2*p + 2) + 1) = 0 := by
    unfold phi at hr
    unfold p
    linear_combination hr
  have hp : p ∣ 5 := by
    refine ⟨-(p^3 + 5 * (p^2 + 2*p + 2)), ?_⟩
    linear_combination he
  have h5 : (5 : R) ∣ p^4 := by
    refine ⟨-(p * (p^2 + 2*p + 2) + 1), ?_⟩
    linear_combination he
  suffices ∃ a : R, x + r*y = p^d * a ∧ IsCoprime a p from by
    obtain ⟨a, ha, hpa⟩ := this
    exact ⟨a, ha, hpa.pow_right, hpa.pow_right.of_isCoprime_of_dvd_right h5⟩
  rw [show x + r*y = x+y + p*y by unfold p; ring]
  rcases hd with ⟨rfl, hc⟩ | rfl
  · rw [pow_zero]
    exact ⟨_, (one_mul _).symm, (hc.of_isCoprime_of_dvd_right hp).add_mul_left_left y⟩
  · rw [pow_one] at hs ⊢
    have : p^2 ∣ x+y := by
      rw [hs, show (25:R) = 5^2 by ring]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp _) _
    have hy : IsCoprime y p := by
      apply (cop_add h).symm.of_isCoprime_of_dvd_right
      exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans this
    obtain ⟨k, hk⟩ := this
    exact ⟨y + p*k, by rw [hk]; ring, hy.add_mul_left_left _⟩

private lemma twist_assoc {R : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [IsDomain R] {x y z b : ℤ} {d : ℕ} (r : R) (hr : phi r = 0)
    (h : IsCoprime x y) (hz : x^5+y^5 = z^3)
    (hd : d = 0 ∧ IsCoprime (x+y) 5 ∨ d = 1)
    (hs : x+y = 25^d * b^3) :
    ∃ (v : Rˣ) (a : R), x + r*y = (r-1)^d * v * a^3 := by
  have hr5 : r^5 = 1 := by
    unfold phi at hr
    linear_combination (r-1) * hr
  have hxy : IsCoprime (x : R) (r*y) :=
    (isCoprime_mul_unit_left_right (.of_pow_eq_one hr5 (by decide)) _ _).mpr h.intCast
  have hd' : d = 0 ∧ IsCoprime ((x : R)+y) 5 ∨ d = 1 := by
    rcases hd with ⟨hd, hc⟩ | hd
    · exact .inl ⟨hd, by simpa using hc.intCast (R := R)⟩
    · exact .inr hd
  have hs' : (x : R)+y = 25^d * (b : R)^3 := by
    simpa using congrArg (Int.cast (R := R)) hs
  obtain ⟨a, ha, hab, ha5⟩ := ramified hr h.intCast hd' hs'
  obtain ⟨c, hc, he⟩ := factor hxy hab ha5 ha
  have : a * c = (z : R)^3 := by
    rw [he, mul_pow, hr5, one_mul]
    simpa using congrArg (Int.cast (R := R)) hz
  obtain ⟨w, v, hv⟩ := exists_associated_pow_of_mul_eq_pow' hc this
  exact ⟨v, w, by rw [ha, ← hv]; ring⟩

/-! ## Cyclotomic specialization -/

open Polynomial IsCyclotomicExtension in
private lemma universal (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] :
    ∃ ρ : 𝓞 K, phi ρ = 0 ∧
      ∀ {R : Type} [CommRing R] (r : R), phi r = 0 → ∃ f : 𝓞 K →+* R, f ρ = r := by
  have hζ := zeta_spec 5 ℚ K
  let pb := hζ.integralPowerBasis
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have eqn : minpoly ℤ pb.gen = ∑ i ∈ Finset.range 5, X^i := by
    rw [hζ.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe,
      ← cyclotomic_prime]
    exact (cyclotomic_eq_minpoly hζ (by decide)).symm
  refine ⟨pb.gen, ?_, ?_⟩
  · have h := minpoly.aeval ℤ pb.gen
    rw [eqn] at h
    simpa [phi, Finset.sum_range_succ] using h
  · intro R _ r hr
    have h : aeval r (minpoly ℤ pb.gen) = 0 := by
      rw [eqn]
      simpa [phi, Finset.sum_range_succ] using hr
    exact ⟨(pb.lift r h).toRingHom, pb.lift_gen r h⟩

/-! ## Unit lemma -/

open NumberField.Units IsCyclotomicExtension.Rat in
private lemma generator (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] :
    ∃ g : (𝓞 K)ˣ, ∀ x, ∃ (m : ℤ) (w : (𝓞 K)ˣ), x = g^m * w^3 := by
  have rk : rank K = 1 := by
    rw [rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_eq_zero K (n := 5) (by decide),
      nrComplexPlaces_eq_totient_div_two 5 K, Nat.totient_prime Nat.prime_five]
  have hto : torsionOrder K = 10 := by
    rw [torsionOrder_eq (n := 5), ite_eq_right (by decide)]
  let i : Fin (rank K) := ⟨0, by omega⟩
  refine ⟨fundSystem K i, fun x => ?_⟩
  obtain ⟨⟨t, f⟩, hx⟩ := (exist_unique_eq_mul_prod K x).exists
  have ht : (t.val : (𝓞 K)ˣ) ^ 10 = 1 := by
    have : t ^ 10 = 1 := by
      rw [← hto]
      exact pow_card_eq_one'
    exact congrArg Subtype.val this
  rw [Fintype.prod_eq_single i] at hx
  · refine ⟨f i, t.val ^ 7, ?_⟩
    rw [← pow_mul, show 7*3 = 10*2 + 1 by decide, pow_add, pow_mul, ht, one_pow,
      pow_one, one_mul, mul_comm]
    exact hx
  · intro j hj
    exfalso
    exact hj (Fin.ext (by omega))

private lemma use_noncube {G : Type*} [CommGroup G] {g : G}
    (gen : ∀ x, ∃ (m : ℤ) (w : G), x = g^m * w^3)
    {e : G} (non : ∀ v : G, v^3 ≠ e) (x : G) :
    ∃ (u : ℕ) (w : G), u < 3 ∧ x = e^u * w^3 := by
  obtain ⟨m, v, rfl⟩ := gen e
  have hm : ¬3 ∣ m := by
    rintro ⟨k, rfl⟩
    apply non (g^k * v)
    rw [mul_pow, mul_comm 3 k, zpow_mul, zpow_ofNat]
  obtain ⟨n, w, rfl⟩ := gen x
  obtain ⟨u, hu, k, hk⟩ : ∃ u : ℕ, u < 3 ∧ 3 ∣ n - m*u := by
    have h : (m : ZMod 3) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).not.mpr hm
    refine ⟨((n : ZMod 3) / m).val, ZMod.val_lt _, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h,
      sub_self]
  refine ⟨u, (v^u)⁻¹ * (g^k * w), hu, ?_⟩
  rw [show n = m*u + k*3 by omega, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
    mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm 3, pow_mul, inv_pow]
  simp [mul_assoc, zpow_ofNat]

/-! ## Conclusion -/

private lemma conclusion (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K]
    {x y z : ℤ} (h : IsCoprime x y) (hz : x^5+y^5 = z^3) :
    ∃ b d u, d < 2 ∧ u < 3 ∧ Conditions x y b d u := by
  have := IsCyclotomicExtension.Rat.five_pid K
  obtain ⟨d, b, hd, hs⟩ := sum_descent h hz
  obtain ⟨ρ, hρ, maps⟩ := universal K
  obtain ⟨v, a, hv⟩ := twist_assoc ρ hρ h hz hd hs

  obtain ⟨e, he⟩ : IsUnit (1+ρ) := by
    apply IsUnit.of_mul_eq_one (-(ρ + ρ^3))
    unfold phi at hρ
    linear_combination -hρ
  have noncube (w : (𝓞 K)ˣ) : w^3 ≠ e := by
    obtain ⟨f, hf⟩ := maps (2 : ZMod 31) (by decide)
    intro hw
    have : ∀ i : ZMod 31, i^3 ≠ 1+2 := by decide +kernel
    apply this (f w)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hw, he, map_add, map_one, hf]
  obtain ⟨_, gen⟩ := generator K
  obtain ⟨u, w, hu, rfl⟩ := use_noncube gen noncube v
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, he,
    mul_assoc, mul_assoc, ← mul_pow] at hv

  refine ⟨b, d, u, by omega, hu, h, hs, ?_⟩
  intro R _ r hr
  obtain ⟨f, hf⟩ := maps r hr
  refine ⟨f (w*a), ?_⟩
  simpa only [map_add, map_mul, map_intCast, map_pow, map_one, map_sub, hf, mul_assoc]
    using congrArg f hv

/-- The six possibilities indexed by the power of `ζ-1` and the unit twist. -/
theorem descent {x y z : ℤ} (h : IsCoprime x y)
    (hz : x^5+y^5 = z^3) :
    ∃ b d u, d < 2 ∧ u < 3 ∧ Conditions x y b d u := by
  refine @conclusion (CyclotomicField 5 ℚ) _ _ ?_ x y z h hz
  -- Reconcile the rational-algebra instances.
  rw [show DivisionRing.toRatAlgebra = CyclotomicField.algebra 5 ℚ from Subsingleton.elim ..]
  exact CyclotomicField.isCyclotomicExtension 5 ℚ

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_FifthSplit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local obstruction: split primes

Let `q ≡ 1 mod 15`. In the residue field, we have a choice of
four primitive fifth roots; for each root `r`, the condition `twist`
restricts `x + r*y` by its cubic character computed using
exponent `(q-1)/3`.

One can simultaneously scale `b` by a nonzero scalar and `x, y` by
its cube. Thus, using `sum`, only a one-dimensional search is needed,
over `y` with `b = 0` or `1`. In the applications, there is either no
point (this is for `u = 2`), or `x*y` must vanish (`d = u = 0`), or
`b` must vanish (cases `d+u = 1`).

See `FifthBase.lean` for background and interface.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

private theorem allResidues_ok {q : ℕ} [NeZero q] {f : ZMod q → Bool}
    (h : allResidues q f = true) (y : ZMod q) : f y = true := by
  simp only [allResidues, List.all_eq_true, List.mem_range] at h
  have := y.val_lt
  specialize h (y.val/32) (by omega) (y.val%32) (by omega)
  rwa [Nat.div_add_mod, ZMod.natCast_zmod_val] at h

private theorem test_ok {q d u : ℕ} [Fact q.Prime] {x y b : ℤ}
    (h : Conditions x y b d u) (he : 3 * ((q-1)/3) = q-1)
    (v r : ZMod q) : test d u (v^3*(x : ZMod q)) (v^3*(y : ZMod q)) r = true := by
  simp only [test, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  by_cases hr : phi r = 0
  · obtain ⟨a, ha⟩ := h.twist r hr
    rw [show v^3*x + r*(v^3*y) = (r-1)^d * (1+r)^u * (v*a)^3 from by
      rw [show v^3*x + r*(v^3*y) = v^3 * (x + r*y) by ring, ha]; ring]
    by_cases h0 : v*a = 0
    · exact .inl (.inr (by simp [h0]))
    right
    simp only [char, Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [mul_pow, ← pow_mul, he, ZMod.pow_card_sub_one_eq_one h0, mul_one]
  · exact .inl (.inl hr)

private theorem check_ok {q d u root : ℕ} {x y b : ℤ}
    (h : Conditions x y b d u) (hc : check d u q root = true) :
    (q : ℤ) ∣ target d u x y b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨hp, he⟩, hc⟩
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨v, hv, vb⟩ : ∃ v : ZMod q, v ≠ 0 ∧ v*b ∈ ([0,1] : List (ZMod q)) := by
    by_cases hb : (b : ZMod q) = 0
    · exact ⟨1, one_ne_zero, by simp [hb]⟩
    · exact ⟨_, inv_ne_zero hb, by simp [hb]⟩
  have ht := allResidues_ok (hc _ vb) (v^3*y)
  have hx : 25^d * (v*b)^3 - v^3*y = v^3*x := by
    have hsum := congrArg (Int.cast (R := ZMod q)) h.sum
    push_cast at hsum
    rw [mul_pow, mul_left_comm, ← hsum]
    ring
  have pass (l : List (ZMod q)) :
      l.all (test d u (v^3*(x : ZMod q)) (v^3*(y : ZMod q))) = true :=
    List.all_eq_true.mpr fun r _ => test_ok h he v r
  simp only [hx, pass, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true] at ht
  rcases ht with ht | h0
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold target at *
    split_ifs at *
    · exact (one_ne_zero ht).elim
    · simpa [hv] using ht
    · simpa [hv] using ht
  · have hp := h.primitive.intCast (R := ZMod q)
    simp [hv] at h0
    rw [h0.1, h0.2] at hp
    exact (not_isCoprime_zero_zero hp).elim

private theorem bundle_ok {d u : ℕ} {x y b : ℤ}
    (h : Conditions x y b d u) (l : List (ℕ × ℕ)) (hc : bundle d u l = true) :
    ((l.map Prod.fst).prod : ℤ) ∣ target d u x y b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨q,r⟩
    simp only [bundle, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [List.map_cons, List.prod_cons, Nat.cast_mul]
    apply IsCoprime.mul_dvd _ (check_ok h hc.1.1) (ih hc.2)
    exact Int.isCoprime_iff_nat_coprime.mpr hc.1.2

set_option maxHeartbeats 4000000 in
private theorem wheel_pass : bundle 0 0 wheel = true := by decide +kernel

variable {x y b : ℤ}

theorem split00 (h : Conditions x y b 0 0) :
    2607646983940621856686351 ∣ x*y :=
  bundle_ok h wheel wheel_pass

theorem split01 (h : Conditions x y b 0 1) : 61 ∣ b :=
  check_ok (q := 61) (root := 9) h (by decide +kernel)

set_option maxHeartbeats 800000 in
theorem split10 (h : Conditions x y b 1 0) : 8401 ∣ b :=
  bundle_ok h [(31,2), (271,10)] (by decide +kernel)

theorem split02 (h : Conditions x y b 0 2) : False :=
  have : (31 : ℤ) ∣ 1 := check_ok (q := 31) (root := 2) h (by decide +kernel)
  (by decide : ¬(31 : ℤ) ∣ 1) this

theorem split12 (h : Conditions x y b 1 2) : False :=
  have : (31 : ℤ) ∣ 1 := check_ok (q := 31) (root := 2) h (by decide +kernel)
  (by decide : ¬(31 : ℤ) ∣ 1) this

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Fifth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

private lemma div_le {p n : ℤ} (hn : n ≠ 0) (hd : p ∣ n) : p.natAbs ≤ n.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)

theorem lower {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : IsCoprime x y) (he : x^5+y^5 = z^3) :
    6954^3 ≤ x.natAbs + y.natAbs := by
  obtain ⟨b, d, u, hd, hu, h⟩ := descent hp he
  have hb : b ≠ 0 := by
    rintro rfl
    have hs : x+y = 0 := by simpa using h.sum
    apply pow_ne_zero 3 hz
    rw [← he, show y = -x by omega]
    ring
  have big (bb : 6954 ≤ b.natAbs) : 6954^3 ≤ x.natAbs + y.natAbs := by
    apply le_trans (Nat.pow_le_pow_left bb 3)
    refine le_trans ?_ (Int.natAbs_add_le x y)
    rw [h.sum, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  rcases show d = 0 ∨ d = 1 by omega with rfl|rfl <;>
    rcases show u = 0 ∨ u = 1 ∨ u = 2 by omega with rfl|rfl|rfl
  · by_contra small
    have hxy := div_le (mul_ne_zero hx hy) (split00 h)
    rw [Int.natAbs_mul] at hxy
    have xle : x.natAbs ≤ 6954^3 := by omega
    have yle : y.natAbs ≤ 6954^3 := by omega
    exact (lt_irrefl _) ((hxy.trans (Nat.mul_le_mul xle yle)).trans_lt (by decide))
  · obtain ⟨h2, h3, h19⟩ := other01 h
    have hdvd : 2*3*19*61 ∣ b :=
      IsCoprime.mul_dvd (by decide)
        (IsCoprime.mul_dvd (by decide) (IsCoprime.mul_dvd (by decide) h2 h3) h19)
        (split01 h)
    exact big (div_le hb hdvd)
  · exact (split02 h).elim
  · exact big (le_trans (by decide) (div_le hb (split10 h)))
  · exact (other11 h).elim
  · exact (split12 h).elim

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair
open Cyclic Real

private theorem bits {x : ℕ} (hx : 0 < x) (n : ℕ) :
    x < 2^n ↔ log x < n * log 2 := by
  rw [← log_pow, log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

private theorem gap_add {x y H : ℝ} (px : 0 < x) (py : 0 < y) (n : ℕ)
    (hx : log x ≤ H) (hy : log y ≤ H - n * log 2) :
    log (x+y) ≤ H + 1 / 2^n := by
  rw [log_le_iff_le_exp px] at hx
  rw [log_le_iff_le_exp py, exp_sub, ← log_pow, exp_log (by positivity)] at hy
  rw [log_le_iff_le_exp (by positivity), exp_add]
  calc x + y ≤ exp H + exp H / 2^n := add_le_add hx hy
    _ = exp H * (1/2^n + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le

variable {X Y Z : ℕ}

private theorem half (h : PrimitiveSum X Y Z) (ord : Z ≤ Y) :
    logHt X Y Z ≤ log 2 + log Y := by
  have px := h.a_pos
  have py := h.b_pos
  have x := h.a_le
  have hm : 0 < max X (max Y Z) := by omega
  have le : max X (max Y Z) ≤ 2*Y := by omega
  rw [← log_mul (by norm_num) (by positivity)]
  exact log_le_log (by exact_mod_cast hm) (by exact_mod_cast le)

private theorem close (h : PrimitiveSum X Y Z)
    (gap : log Z ≤ logHt X Y Z - 15 * log 2) :
    logHt X Y Z - 0.001 ≤ log X ∧ logHt X Y Z - 0.001 ≤ log Y := by
  have aux (T : ℕ) (pt : 0 < T) (ht : max X (max Y Z) ≤ T+Z) :
      logHt X Y Z - 0.001 ≤ log T := by
    have pz := h.c_pos
    by_contra! small
    have u : logHt X Y Z ≤ log ((T : ℝ) + Z) := by
      have hm : 0 < max X (max Y Z) := by omega
      exact log_le_log (by exact_mod_cast hm) (by exact_mod_cast ht)
    replace u := u.trans (gap_add (by positivity) (by positivity) 14 small.le
      (by push_cast; linarith only [gap, log_two_gt_d9]))
    linarith only [u]
  exact ⟨aux X h.a_pos (by have := h.b_le; omega), aux Y h.b_pos (by have := h.a_le; omega)⟩

private theorem root_bound (h : PrimitiveSum X Y Z) (n : ℕ)
    (gap : log Z ≤ logHt X Y Z - 3 * n * log 2) :
    log ((Y : ℝ)^((1 : ℝ)/3) + (Z : ℝ)^((1 : ℝ)/3)) ≤
      logHt X Y Z / 3 + 1 / 2^n := by
  have py := h.b_pos
  have pz := h.c_pos
  apply gap_add (by positivity) (by positivity)
  · rw [log_rpow (by positivity)]
    linarith only [h.logb_le]
  · rw [log_rpow (by positivity)]
    linarith only [gap]

private theorem combo (d6 : DegreeSix) {j k : ℕ} {a b : ℝ}
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full j Y) (fz : Full k Z)
    (aok : ShortWeight j a) (bok : LongWeight k b)
    (big : 30 ≤ logHt X Y Z) :
    a * log Y + b * log Z ≤ logHt X Y Z / 3 + 2.333 := by
  have est := d6.bound h.bca aok bok fy fz fx
  rwa [show logHt Y Z X = logHt X Y Z by unfold logHt; rw [← max_assoc, max_comm _ X],
    max_eq_left (by linarith only [big])] at est

theorem bound357 (rb : RationalBounds) (d6 : DegreeSix)
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full 5 Y) (fz : Full 7 Z)
    (ord : Z ≤ Y) :
    Y < 2^129 ∧ Z < 2^99 := by
  rw [bits h.b_pos, bits h.c_pos]
  push_cast
  have ln := log_two_gt_d9
  rcases lt_or_ge (logHt X Y Z) (99 * log 2) with sm | big
  · exact ⟨by linarith only [sm, ln, h.logb_le], h.logc_le.trans_lt sm⟩
  have d := combo d6 h fx fy fz .five .seven (by linarith only [big, ln])
  obtain ⟨cx, cy⟩ := close h (by linarith only [big, d, half h ord, ln])
  have lim : logHt X Y Z < 129 * log 2 := by
    by_contra! ge
    have arch := root_bound h 10 (by push_cast; linarith only [ge, d, cy, ln])
    linarith only [rb.c6 h fx fy (fz.mono (by decide)), ge, ln, arch, cx, h.logb_le]
  exact ⟨h.logb_le.trans_lt lim, by linarith only [lim, cy, d, ln]⟩

theorem bound375 (rb : RationalBounds) (d6 : DegreeSix)
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full 7 Y) (fz : Full 5 Z)
    (ord : Z ≤ Y) :
    Y < 2^99 ∨ (Y < 2^102 ∧ Z < 2^75) := by
  rcases lt_or_ge (logHt X Y Z) (99 * log 2) with sm | big
  · left; rw [bits h.b_pos]; push_cast; exact h.logb_le.trans_lt sm
  right
  rw [bits h.b_pos, bits h.c_pos]
  push_cast
  have ln := log_two_gt_d9
  have d := combo d6 h fx fy fz .seven .five (by linarith only [big, ln])
  have gap : log Z ≤ logHt X Y Z - 21 * log 2 := by
    linarith only [big, d, half h ord, ln]
  obtain ⟨cx, cy⟩ := close h (by linarith only [gap, ln])
  have lim : logHt X Y Z < 102 * log 2 := by
    have arch := root_bound h 7 (by push_cast; linarith only [gap])
    rw [add_comm (_ ^ _)] at arch
    linarith only [rb.c6 h.acb fx fz (fy.mono (by decide)), ln, arch, cx, cy, d]
  exact ⟨h.logb_le.trans_lt lim, by linarith only [lim, cy, d, ln]⟩

theorem bound355 (d6 : DegreeSix) (d12 : DegreeTwelve)
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full 5 Y) (fz : Full 5 Z)
    (ord : Z ≤ Y) :
    Y < 2^191 ∧ Z < 2^165 := by
  rw [bits h.b_pos, bits h.c_pos]
  push_cast
  have ln := log_two_gt_d9
  rcases lt_or_ge (logHt X Y Z) (165 * log 2) with sm | big
  · exact ⟨by linarith only [sm, ln, h.logb_le], h.logc_le.trans_lt sm⟩
  have d := combo d6 h fx fy fz .five .five (by linarith only [big, ln])
  have gap : (2:ℝ)^8 * Z ≤ Y := by
    have py := h.b_pos
    have pz := h.c_pos
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith only [big, d, half h ord, ln]
  have lim := d12.sharp h.acb fx (fz.mono (by decide)) (fy.mono (by decide))
    (by exact_mod_cast gap)
  rw [max_comm Z Y] at lim
  have lim' : logHt X Y Z < 191 * log 2 := by
    have hm : 0 < max X (max Y Z) := by have := h.a_pos; omega
    rw [bits hm] at lim
    push_cast only [Nat.cast_ofNat] at lim
    exact lim
  exact ⟨h.logb_le.trans_lt lim', by linarith only [lim', half h ord, d, ln]⟩

end OAI.NumberTheory.Beal.Pair
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_SieveProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair

/-! ## Bit operations -/

theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

theorem shift_test {m k s : ℕ} (h : m.testBit k) :
    (m <<< s).testBit (s+k) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by simpa using h⟩

private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q)%q = k%q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

/-! ## Power-residue masks -/

private theorem duplicate_column {q d v : ℕ} (hv : v < q+q)
    (h : d.testBit (v%q * q)) :
    (d ||| (d <<< (q*q))).testBit (v*q) := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hv' : v < q
  · rw [Nat.mod_eq_of_lt hv'] at h
    exact .inl h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv')
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show u < q by omega)] at h
    right
    rw [add_mul]
    exact shift_test h

variable {i j Z : ℕ} {y : ℤ}

theorem Point.power (pt : Point i j Z y) : HasPower i j Z y := by
  obtain ⟨x, _, hx⟩ := pt.pow
  exact ⟨x, hx⟩

private theorem dots_bit (pt : HasPower i j Z y) {q v : ℕ} (hq : 0 < q)
    (hv : v < q+q) (hvEq : (v : ZMod q) = Z - (y : ZMod q)^j) :
    (dots i q).testBit (v*q) := by
  obtain ⟨x, hx⟩ := pt
  let a := x%q
  let r := a^i % q
  let s := (q-r)%q
  have hr : (r : ZMod q) = x^i := by simp [r, a]
  have hs : (s : ZMod q) = -(x^i) := by
    rw [show s = (q-r)%q from rfl, ZMod.natCast_mod,
      Nat.cast_sub (show r ≤ q from (Nat.mod_lt _ hq).le), ZMod.natCast_self, hr, zero_sub]
  unfold dots
  apply duplicate_column hv
  apply unionBit (show a < q from Nat.mod_lt _ hq)
  change ((1 <<< (r*q)) ||| (1 <<< (s*q))).testBit _ = true
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.one_shiftLeft]
  have single {t : ℕ} (ht : t < q) (he : (v : ZMod q) = t) :
      (2^(t*q) : ℕ).testBit (v%q * q) := by
    rw [← ZMod.val_natCast, he, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
    exact Nat.testBit_two_pow_self
  rcases Int.natAbs_eq_iff.mp hx with hx | hx
  · left
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hr]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx
  · right
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hs]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx

theorem row_bit' (pt : HasPower i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z%q)).testBit t := by
  let u := step*t + (q - bias%q)
  let r := u^j % q
  have hr : r < q := Nat.mod_lt _ hq
  have hu : (u : ZMod q) = y := by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hq).le,
      ZMod.natCast_mod, ZMod.natCast_self, hy, zero_sub, sub_eq_add_neg]
  let z := Z%q
  have hz : z < q := Nat.mod_lt _ hq
  change (((table i j q step bias) >>> (z*q)) &&& low q).testBit t = true
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
  refine ⟨?_, testBit_low ht⟩
  unfold table
  apply unionBit ht
  change ((dots i q) >>> ((q-r)*q - t)).testBit (z*q + t) = true
  have hle : t ≤ (q-r)*q := by
    calc t ≤ q := ht.le
         _ = 1*q := (one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right q (by omega)
  rw [Nat.testBit_shiftRight,
    show (q-r)*q - t + (z*q+t) = (z+(q-r))*q by rw [add_mul]; omega]
  apply dots_bit pt hq (by omega)
  rw [Nat.cast_add, Nat.cast_sub hr.le]
  simp [z, r, hu, sub_eq_add_neg]

theorem row_bit (pt : Point i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z%q)).testBit t :=
  row_bit' pt.power hq ht hy

private theorem row_bound (i j q step bias z : ℕ) :
    row i j q step bias z < 2^q := by
  have h : row i j q step bias z ≤ low q := Nat.and_le_right
  rw [low_eq] at h
  exact lt_of_le_of_lt h (by have := Nat.two_pow_pos q; omega)

theorem basic_bit' (pt : HasPower i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t := by
  have h : t < q * (count/q + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div count q
    have := Nat.mod_lt count hq
    omega
  rw [basic, copies_bit hq (row_bound ..) h]
  apply row_bit' pt hq (Nat.mod_lt _ hq)
  rw [hy, ZMod.natCast_mod]

theorem basic_bit (pt : Point i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t :=
  basic_bit' pt.power hq ht hy

/-! ## Sieve and exact tests -/

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

/-- A bit present through all masks survives sifting. -/
theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩

theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start+k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start+w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w+(k-w) = k := by omega
      have hm' : (m >>> w).testBit (k-w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'

private theorem reject_ok (h : reject i j Z y) (pt : Point i j Z y) : False := by
  obtain ⟨x,hx,hpow⟩ := pt.pow
  -- Don't unfold or normalize the root guess.
  unfold reject at h
  dsimp only at h
  generalize bisect i _ 48 0 = a at h
  simp [pt.ne, hpow, hx.ne', pt.cop.gcd_eq_one] at h
  rcases le_or_gt x a with hxa | hxa
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.1
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.2

/-- If some applicable index for a point has survived, `finish`
cannot succeed. -/
theorem finish_ok {read : ℕ → ℤ} {m t : ℕ}
    (h : finish i j Z read m)
    (pt : Point i j Z y) (he : read t = y) (hm : m.testBit t) : False := by
  apply reject_ok _ pt
  subst y
  unfold finish at h
  simpa using allBits_ok h hm

/-! ## Direct sieve -/

private theorem initial_bit {k z t bias count : ℕ} (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) :
    (initial bias count z).testBit t := by
  have h1 : bias ≠ t := by
    intro h
    exact pt.ne (by omega)
  have h2 : bias+z ≠ t := by
    intro h
    have hz : y = z := by omega
    have hc : (z^k).Coprime z := by simpa only [hz, Int.natAbs_natCast] using pt.cop
    have hone : z = 1 := by
      have hd : z ∣ z^k := dvd_pow_self z hk
      simpa [hc.gcd_eq_one] using Nat.dvd_gcd hd (dvd_refl z)
    obtain ⟨x,hx,hpow⟩ := pt.pow
    have hne : x^i ≠ 0 := (Nat.pow_pos hx).ne'
    exact hne (by rw [← hpow, hz, hone]; simp)
  simp only [initial, Nat.testBit_and, testBit_low ht, Nat.testBit_xor,
    Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, h1, h2]
  rfl

theorem direct_ok {k z t bias count : ℕ} {mods : List ℕ}
    (h : direct i j k mods bias count z) (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) : False := by
  unfold direct at h
  apply finish_ok (t := t) h pt he
  apply sift_bit _ (initial_bit hk pt he ht)
  intro q _
  apply basic_bit pt (by omega) ht
  rw [← he]
  simp

end OAI.NumberTheory.Beal.Pair
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_WheelProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Wheel

variable {Z : ℕ} {y : ℤ}

/-! ## Wheel digits from CRT -/

private theorem choiceAux_mem {p z t n : ℕ}
    (hrow : (row 3 5 p (M/p) 0 z).testBit t)
    (hcop : Nat.gcd (Nat.gcd p z) ((M/p)*t) = 1)
    (ht : t < n) : (M/p)*t ∈ choicesAux p z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ∈ (bif (row 3 5 p (M/p) 0 z).testBit n &&
      Nat.gcd (Nat.gcd p z) ((M/p)*n) == 1 then
        (M/p)*n :: choicesAux p z n
      else choicesAux p z n)
    rcases lt_or_eq_of_le (show t ≤ n by omega) with hlt | rfl
    · cases h : ((row 3 5 p (M/p) 0 z).testBit n &&
          Nat.gcd (Nat.gcd p z) ((M/p)*n) == 1)
      · exact ih hlt
      · exact .tail _ (ih hlt)
    · simp [hrow, hcop]

private theorem digit_cop (pt : Point 3 5 Z y) {p d : ℕ}
    (hd : (d : ZMod p) = y) :
    Nat.gcd (Nat.gcd p (Z%p)) d = 1 := by
  rw [Nat.gcd_comm p, ← Nat.gcd_rec p Z]
  let g := Nat.gcd p Z
  have he : (d : ℤ) ≡ y [ZMOD g] := by
    have he : (d : ℤ) ≡ y [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using hd
    refine he.of_dvd ?_
    exact_mod_cast Nat.gcd_dvd_left p Z
  have he' : (d : ℤ)%g = y%g := he
  rw [Nat.gcd_comm, ← Int.gcd_natCast_natCast, ← Int.gcd_emod, he',
    Int.gcd_emod, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
  exact pt.cop.of_dvd_left (Nat.gcd_dvd_right ..)

/-- Make a digit by reducing c*y mod p, where c is a chosen inverse of M/p. -/
private theorem get_digit (pt : Point 3 5 Z y) (p : ℕ) (c : ℤ)
    (hp : 0 < p) (hm : M/p * p = M)
    (hc : ((M/p : ℕ) : ZMod p) * c = 1) :
    ∃ d ∈ choices p Z, d < M ∧
      ∃ a : ℤ, (((M/p : ℕ) : ℤ)*c) * y = d + M*a := by
  let t := ((c*y) % p).toNat
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have htEq : (t : ℤ) = (c*y) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have ht : t < p := by
    have h : (t : ℤ) < p := by
      rw [htEq]
      exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  have htcast : (t : ZMod p) = (c : ZMod p) * y := by
    rw [← Int.cast_natCast, htEq, ZMod.intCast_mod, Int.cast_mul]
  have hd : ((M/p*t : ℕ) : ZMod p) = y := by
    rw [Nat.cast_mul, htcast, ← mul_assoc, hc, one_mul]
  refine ⟨M/p*t, ?_, ?_, c*y/p, ?_⟩
  · change _ ∈ choicesAux p (Z%p) p
    apply choiceAux_mem _ (digit_cop pt hd) ht
    apply row_bit pt hp ht
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_mul, hd]
  · have hpD : 0 < M/p := by
      have : 0 < M/p * p := by rw [hm]; decide
      exact Nat.pos_of_mul_pos_right this
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left ht hpD) hm
  · have he : c*y = t + (p : ℤ) * (c*y/p) := by
      rw [htEq, Int.emod_add_mul_ediv]
    rw [mul_assoc]
    conv => lhs; rhs; rw [he]
    rw [mul_add, ← mul_assoc _ (p : ℤ), ← Nat.cast_mul, ← Nat.cast_mul, hm]

private theorem wheel_decomp (pt : Point 3 5 Z y)
    (hy : y.natAbs ≤ M*3755) :
    ∃ d₁ ∈ choices 13 Z, ∃ d₂ ∈ choices 9 Z,
    ∃ d₃ ∈ choices 7 Z, ∃ d₄ ∈ choices 19 Z,
    ∃ t : ℕ, 720 ≤ t ∧ t < width ∧
      (M : ℤ)*t - bias + d₁ + d₂ + d₃ + d₄ = y := by
  -- Bezout coefficients: M/13 + M/9 + 2*(M/7) − 9*(M/19) = 1.
  obtain ⟨d₁,hd₁,b₁,a₁,e₁⟩ := get_digit pt 13 1 (by decide) (by decide) (by decide)
  obtain ⟨d₂,hd₂,b₂,a₂,e₂⟩ := get_digit pt 9 1 (by decide) (by decide) (by decide)
  obtain ⟨d₃,hd₃,b₃,a₃,e₃⟩ := get_digit pt 7 2 (by decide) (by decide) (by decide)
  obtain ⟨d₄,hd₄,b₄,a₄,e₄⟩ := get_digit pt 19 (-9) (by decide) (by decide) (by decide)
  refine ⟨d₁,hd₁,d₂,hd₂,d₃,hd₃,d₄,hd₄,
    (4479 + a₁ + a₂ + a₃ + a₄).toNat, ?_⟩
  clear hd₁ hd₂ hd₃ hd₄ pt
  dsimp [M, width, bias] at *
  omega

/-! ## The block invariant -/

private theorem sieve_facts : ∀ q ∈ sieves,
    0 < q ∧ q ≤ 181 ∧ (M * negInv q + 1) % q = 0 := by
  decide +kernel

private theorem shift_le {q d : ℕ} (hq : q ∈ sieves) : shift q d ≤ 180 := by
  obtain ⟨hp,hs,_⟩ := sieve_facts q hq
  have : shift q d < q := Nat.mod_lt _ hp
  omega

private theorem shift_spec {q : ℕ} (d : ℕ) (hq : q ∈ sieves) :
    (M : ZMod q) * shift q d = -d := by
  have h : (M : ZMod q) * negInv q + 1 = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add_one,
      ← ZMod.natCast_mod, (sieve_facts q hq).2.2]
    simp
  change (M : ZMod q) * (((negInv q * d) % q : ℕ) : ZMod q) = _
  rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, eq_neg_of_add_eq_zero_left h,
    neg_one_mul]

private theorem first_holds (pt : Point 3 5 Z y) {t : ℕ}
    (hw : t < width) (ht : 720 ≤ t) :
    Holds (first Z) y ((M : ℤ)*t - bias) 720 := by
  refine ⟨t, hw, rfl, ht, fun q hq s hs he => ?_⟩
  change (basic 3 5 q M bias width Z).testBit (t-s) = true
  apply basic_bit pt (sieve_facts q hq).1 (by omega)
  rw [he, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Padding lets us take the shifted copy of a block. -/
private theorem shifted_bit {b : Block} {v : ℤ} {pad : ℕ}
    (hb : Holds b y v (pad+180)) (d : ℕ) :
    ∃ t, t < b.span ∧ b.read t = v ∧ pad ≤ t ∧
      ∀ q ∈ sieves, ∀ s ≤ pad,
        (y : ZMod q) = (v : ZMod q) + d - (M : ZMod q)*s →
        (b.mask q <<< shift q d).testBit (t-s) := by
  obtain ⟨t, ht, ht', htpad, hb⟩ := hb
  refine ⟨t, ht, ht', by omega, ?_⟩
  intro q hq s hs he
  have hshift : shift q d ≤ 180 := shift_le hq
  rw [show t-s = shift q d + (t-(s+shift q d)) by omega]
  apply shift_test
  apply hb q hq _ (by omega)
  rw [he, Nat.cast_add, mul_add, shift_spec d hq]
  ring

private theorem combine_start {d : ℕ} {ds : List ℕ} (hd : d ∈ ds) :
    ∃ j, j < ds.length ∧ ds.reverse[j]? = some d ∧
      ∀ span q bits t : ℕ, (bits <<< shift q d).testBit t →
        (combine span q bits ds).testBit (span*j + t) := by
  induction ds with
  | nil => cases hd
  | cons d' ds ih =>
    rw [List.reverse_cons]
    have hcomb (span q bits : ℕ) :
        combine span q bits (d' :: ds) =
          ((bits <<< shift q d') <<< (span*ds.length)) ||| combine span q bits ds := by
      rw [← Nat.shiftLeft_add, add_comm (shift q d')]
      rfl
    rcases List.mem_cons.mp hd with h | h
    · subst d'
      refine ⟨ds.reverse.length, by simp, List.getElem?_concat_length, ?_⟩
      intro span q bits t hb
      rw [hcomb, Nat.testBit_or, Bool.or_eq_true, List.length_reverse]
      exact .inl (shift_test hb)
    · obtain ⟨j,hj,hget,hbit⟩ := ih h
      refine ⟨j, by simp; omega, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using hj)]
        exact hget
      intro span q bits t hb
      rw [hcomb, Nat.testBit_or, Bool.or_eq_true]
      exact .inr (hbit _ _ _ _ hb)

private theorem extend_holds {b : Block} {v : ℤ} {pad d : ℕ} {ds : List ℕ}
    (hb : Holds b y v (pad+180)) (hd : d ∈ ds) :
    Holds (b.extend ds) y (v+d) pad := by
  obtain ⟨t,ht,hr,hpad,hbit⟩ := shifted_bit hb d
  obtain ⟨j,hj,hget,hcomb⟩ := combine_start hd
  refine ⟨b.span*j + t, ?_, ?_, by omega, ?_⟩
  · calc
      b.span*j + t < b.span*(j+1) := by rw [Nat.mul_succ]; omega
      _ ≤ (b.extend ds).span := Nat.mul_le_mul_left b.span hj
  · have hmod : (b.span*j + t) % b.span = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hdiv : (b.span*j + t) / b.span = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
    simp only [Block.extend, hmod, hdiv, hr, hget]
    rfl
  intro q hq s hs he
  rw [show b.span*j + t - s = b.span*j + (t-s) by omega]
  apply hcomb
  apply hbit q hq s hs
  simpa using he

/-! ## End of verification -/

private theorem last_ok (pt : Point 3 5 Z y)
    {b : Block} {v : ℤ} {d : ℕ}
    (h : last Z b d) (hb : Holds b y v 180) (he : v + d = y) : False := by
  obtain ⟨t,ht,hr,_,hbit⟩ := shifted_bit (pad := 0) hb d
  unfold last at h
  apply finish_ok (t := t) h pt (by simpa [hr] using he)
  apply sift_bit _ (testBit_low ht)
  intro q hq
  apply hbit q hq 0 (by decide)
  rw [← he]
  simp

theorem check_ok (h : check Z) (pt : Point 3 5 Z y)
    (hy : y.natAbs ≤ M*3755) : False := by
  obtain ⟨d₁,h₁,d₂,h₂,d₃,h₃,d₄,h₄,t,ht,hw,he⟩ := wheel_decomp pt hy
  unfold check at h
  have hl : last Z (packed Z) d₄ := List.all_eq_true.mp h d₄ h₄
  apply last_ok pt hl _ he
  apply extend_holds _ h₃
  apply extend_holds _ h₂
  apply extend_holds _ h₁
  exact first_holds pt hw ht

end OAI.NumberTheory.Beal.Pair.Wheel
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Rectangles
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem split_get {test : ℕ → Bool} {b start n : ℕ}
    (h : Split test b start)
    (hlo : start ≤ n) (hhi : n < start + 2^b) : test n := by
  induction b generalizing start with
  | zero =>
    have : n = start := by simp at hhi; omega
    subst n
    exact h
  | succ b ih =>
    change Split test b start ∧ Split test b (start + 2^b) at h
    by_cases hn : n < start + 2^b
    · exact ih h.1 hlo hn
    · rw [pow_succ] at hhi
      exact ih h.2 (by omega) (by omega)

private theorem scan_get {runRow : ℕ → Bool} {k limit stride b start z : ℕ}
    (h : scan runRow k limit stride b start)
    (hlt : z^k < limit) (n : ℕ) (hn : n < 2^b) (he : start + stride*n = z) :
    runRow z := by
  induction b generalizing start n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp only [mul_zero, add_zero] at he
    subst start
    change (limit.ble (z^k) || runRow z) = true at h
    rw [Bool.or_eq_true, Nat.ble_eq] at h
    exact h.resolve_left (by omega)
  | succ b ih =>
    change (limit.ble (start^k) ||
      (scan runRow k limit stride b start &&
       scan runRow k limit stride b (start + stride * 2^b))) = true at h
    have hstart : start^k < limit :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hlt
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h.resolve_left (by omega)
    by_cases hn' : n < 2^b
    · exact ih h₁ n hn' he
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn')
      rw [pow_succ] at hn
      rw [mul_add, ← add_assoc] at he
      exact ih h₂ d (by omega) he

private theorem batches_get {runRow : ℕ → ℕ → Bool} {ks : List ℕ} {limit b k z : ℕ}
    (h : Batches runRow ks limit b)
    (hk : k ∈ ks) (hz : 0 < z) (hlt : z^k < limit) : runRow k z := by
  unfold Batches at h
  obtain ⟨hbound,hscan⟩ := Bool.and_eq_true _ _ |>.mp <|
    List.all_eq_true.mp
      (split_get (n := (z-1)%(2^b)) h (Nat.zero_le _)
        (by rw [zero_add]; exact Nat.mod_lt _ (Nat.two_pow_pos b))) k hk
  have hz' : z < 2^15 :=
    lt_of_pow_lt_pow_left' k (lt_of_lt_of_le hlt (Nat.le_of_ble_eq_true hbound))
  apply scan_get hscan hlt ((z-1)/2^b)
  · exact lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  · have := Nat.mod_add_div (z-1) (2^b)
    omega

private theorem each_get {l : List ℕ} {f : ℕ → Prop} (h : Each l f)
    {x : ℕ} (hx : x ∈ l) : f x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    change f a ∧ Each l f at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

variable {i j k : ℕ}

private theorem job_rect {ks : List ℕ} {yLimit zLimit : ℕ}
    (h : Job i j ks yLimit zLimit) (hk : k ∈ ks) :
    Rect i j k yLimit zLimit := by
  intro y z hz hk' hsg hylt hzlt pt
  let r := bisect j yLimit 20 0
  let b := if j == 4 then 0 else r
  have hbound : yLimit ≤ (r+1)^j := Nat.le_of_ble_eq_true h.1
  have hy : y.natAbs < r+1 := lt_of_pow_lt_pow_left' j (lt_of_lt_of_le hylt hbound)
  have hy' : 0 ≤ y+b := by
    by_cases hj : j = 4
    · have := hsg hj
      omega
    · have : b = r := by simp [b, hj]
      omega
  have te : ((y+b).toNat : ℤ) - b = y := by omega
  have tc : (y+b).toNat < b+r+1 := by omega
  have hc := batches_get h.2 hk hz hzlt
  exact direct_ok hc hk' pt te tc

theorem rectFour
    (hi : i ∈ exps 4 73) (hj : j ∈ exps i 73) (hk : k ∈ exps (max j 5) 73) :
    Rect i j k (2^74) (2^74) :=
  job_rect (each_get (each_get verified_q852.1 hi) hj) hk

theorem rectSeven
    (hj : j ∈ exps 7 103) (hk : k ∈ exps j 103) :
    Rect 3 j k (2^102) (2^102) :=
  job_rect (each_get verified_q852.2.1 hj) hk

theorem rectFiveSmall (hk : k ∈ exps 7 103) :
    Rect 3 5 k (2^75) (2^102) :=
  job_rect verified_q852.2.2.1 hk

theorem rectFiveLarge (hk : k ∈ exps 7 103) :
    Rect 3 5 k (2^129) (2^99) := by
  intro y z hz _ _ hylt hzlt pt
  have h : Wheel.check (z^k) := batches_get verified_q852.2.2.2 hk hz hzlt
  have hy : y.natAbs < Wheel.M*3755 :=
    lt_of_pow_lt_pow_left' 5 (lt_of_lt_of_le hylt (by decide))
  exact Wheel.check_ok h pt hy.le

end OAI.NumberTheory.Beal.Pair.Ranges
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair
open Cyclic Ranges

variable {i j k x y z : ℕ}

/-! ## From the rectangle checker to all orderings -/

private theorem pos (h : 0 < x^i) (hi : 0 < i) : 0 < x := by
  by_contra! small
  rw [Nat.eq_zero_of_le_zero small, zero_pow hi.ne'] at h
  exact lt_irrefl _ h

private theorem liftPoint {Y Z : ℕ} (r : Rect i j k Y Z)
    (hi : 0 < i) (hj : ReducedExponent j) (hk : 0 < k)
    (h : PrimitiveSum (x^i) (y^j) (z^k))
    (orient : x^i = y^j + z^k → j ≠ 4)
    (hy : y^j < Y) (hz : z^k < Z) : False := by
  have j3 := hj.1
  have py := pos h.b_pos (by omega)
  have cop := (Nat.coprime_pow_left_iff (by omega : 0 < j) _ _).mp h.bc
  obtain ⟨t, ha, hs, he⟩ :
      ∃ t : ℤ, t.natAbs = y ∧ (j = 4 → 0 ≤ t) ∧
        ((↑(z^k) : ℤ) - t^j).natAbs = x^i := by
    rcases h.eqn with e | e | e
    · have jne := orient e
      have odd := (hj.2.resolve_right jne).odd_of_ne_two (by omega)
      refine ⟨-y, by omega, by omega, ?_⟩
      rw [odd.neg_pow, ← Int.natCast_pow]
      omega
    · refine ⟨y, rfl, by omega, ?_⟩
      rw [← Int.natCast_pow]
      omega
    · refine ⟨y, rfl, by omega, ?_⟩
      rw [← Int.natCast_pow]
      omega
  exact r (pos h.c_pos hk) hk.ne' hs (by rw [ha]; exact hy) hz
    ⟨by omega, by rw [ha]; exact cop.symm, x, pos h.a_pos hi, he⟩

private theorem liftFour {B : ℕ} (r : Rect i j k B B)
    (hi : 4 ≤ i) (ij : i ≤ j) (hj : ReducedExponent j) (hk : 0 < k)
    (h : PrimitiveSum (x^i) (y^j) (z^k))
    (hx : x^i < B) (hy : y^j < B) (hz : z^k < B) : False := by
  by_cases he : x^i = y^j + z^k ∧ j = 4
  · have : i = j := by omega
    subst i
    exact liftPoint r (by omega) hj hk h.bac_q852 (by have := h.c_pos; omega) hx hz
  · exact liftPoint r (by omega) hj hk h (by omega) hy hz

private theorem mem_exps {lo hi : ℕ} (h : ReducedExponent j) (j4 : 4 ≤ j)
    (hl : lo ≤ j) (hu : j ≤ hi) : j ∈ exps lo hi := by
  simp only [exps, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  refine ⟨by omega, hl, ?_⟩
  rcases h.2 with p|e
  · simp only [Ne, ← Nat.dvd_iff_mod_eq_zero, Nat.dvd_prime p]
    omega
  · exact .inl (.inl (.inl e))

/-- Cap an exponent at `m`. With a height bound below `2^(m+1)`,
larger exponents can only occur with base one. -/
private theorem cap {m : ℕ} (pos : 0 < x)
    (bound : x^i < 2^(m+1)) : x^i = x^(min i m) := by
  rcases le_or_gt i m with h | h
  · rw [min_eq_left h]
  · have : x = 1 := by
      by_contra ne
      exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        (Nat.pow_le_pow_left (by omega) _))
    rw [this, one_pow, one_pow]

private theorem capReduced {m : ℕ} (hi : ReducedExponent i) (hm : ReducedExponent m) :
    ReducedExponent (min i m) := by
  rcases le_total i m with le | le
  · rwa [min_eq_left le]
  · rwa [min_eq_right le]

/-! ## Four or higher -/

-- Compare the permutations in `exclude333` in `OAI.NumberTheory.Beal.SmallSignatures`.
private theorem four : Exclude 4 4 4 := by
  intro x y z h
  have px := (pos h.a_pos (by decide)).ne'
  have py := (pos h.b_pos (by decide)).ne'
  have pz := (pos h.c_pos (by decide)).ne'
  rcases h.eqn with e|e|e
  · exact fermatLastTheoremFour y z x py pz px e.symm
  · exact fermatLastTheoremFour x z y px pz py e.symm
  · exact fermatLastTheoremFour x y z px py pz e.symm

private theorem allFour (rb : RationalBounds)
    (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (i4 : 4 ≤ i) (ij : i ≤ j) (jk : j ≤ k) : Exclude i j k := by
  by_cases k4 : k = 4
  · rw [show i = 4 by omega, show j = 4 by omega, k4]
    exact four
  intro x y z h
  have px := pos h.a_pos (by omega)
  have py := pos h.b_pos (by omega)
  have pz := pos h.c_pos (by omega)
  have bounds := rb.c4_lt h ((Full.pow px _).mono i4)
    ((Full.pow py _).mono (by omega)) ((Full.pow pz _).mono (by omega))
  rw [max_lt_iff, max_lt_iff] at bounds
  rw [cap (m := 73) px bounds.1, cap (m := 73) py bounds.2.1,
    cap (m := 73) pz bounds.2.2] at h bounds
  have m : ReducedExponent 73 := ⟨by decide, .inl (by decide)⟩
  refine liftFour (rectFour ?_ ?_ ?_) (by omega) (by omega)
    (capReduced hj m) (by omega) h bounds.1 bounds.2.1 bounds.2.2
  · exact mem_exps (capReduced hi m) (by omega) (by omega) (by omega)
  · exact mem_exps (capReduced hj m) (by omega) (by omega) (by omega)
  · exact mem_exps (capReduced hk m) (by omega) (by omega) (by omega)

/-! ## Two fifth powers -/

private theorem twoFifth_sorted (d6 : DegreeSix) (d12 : DegreeTwelve)
    (h : PrimitiveSum (x^3) (y^5) (z^5)) (ord : z^5 ≤ y^5) : False := by
  have px := pos h.a_pos (by decide)
  have py := pos h.b_pos (by decide)
  have pz := pos h.c_pos (by decide)
  obtain ⟨by5, bz5⟩ := bound355 d6 d12 h (Full.pow px _) (Full.pow py _) (Full.pow pz _) ord
  have small : y + z < 6954^3 := by
    have : y < 316000000000 := lt_of_pow_lt_pow_left' 5 (by5.trans_le (by decide))
    have : z < 2^33 := lt_of_pow_lt_pow_left' 5 (bz5.trans_le (by decide))
    omega
  have X : (x : ℤ) ≠ 0 := by omega
  have Y : (y : ℤ) ≠ 0 := by omega
  have Z : (z : ℤ) ≠ 0 := by omega
  have cop : IsCoprime (y : ℤ) (z : ℤ) := by
    have c := h.bc
    rw [Nat.coprime_pow_left_iff (by decide), Nat.coprime_pow_right_iff (by decide)] at c
    exact Int.isCoprime_iff_nat_coprime.mpr c
  have odd : Odd (5 : ℕ) := ⟨2, rfl⟩
  rcases h.eqn with e|e|e
  · exact (not_le_of_gt small) (Fifth.lower Y Z X cop (by exact_mod_cast e.symm))
  · have := Fifth.lower Y (neg_ne_zero.mpr Z) X cop.neg_right (by
      rw [odd.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact_mod_cast e)
    omega
  · have := Fifth.lower Z (neg_ne_zero.mpr Y) X cop.symm.neg_right (by
      rw [odd.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact_mod_cast e)
    omega

private theorem twoFifth (d6 : DegreeSix) (d12 : DegreeTwelve) : Exclude 3 5 5 := by
  intro x y z h
  rcases le_total (z^5) (y^5) with ord | ord
  · exact twoFifth_sorted d6 d12 h ord
  · exact twoFifth_sorted d6 d12 h.acb ord

/-! ## Cube, fifth or higher, seventh or higher -/

private theorem red103 : ReducedExponent 103 := ⟨by decide, .inl (by decide)⟩

private theorem oneFifth (rb : RationalBounds) (d6 : DegreeSix)
    (hk : ReducedExponent k) (k7 : 7 ≤ k) : Exclude 3 5 k := by
  intro x y z h
  have fx := Full.pow (pos h.a_pos (by decide)) 3
  have fy := Full.pow (pos h.b_pos (by decide)) 5
  have pz := pos h.c_pos (by omega)
  have fz := (Full.pow pz _).mono k7
  have bounds : y^5 < 2^129 ∧ z^k < 2^99 ∨ y^5 < 2^75 ∧ z^k < 2^102 := by
    rcases le_total (z^k) (y^5) with ord | ord
    · exact .inl (bound357 rb d6 h fx fy fz ord)
    · rcases bound375 rb d6 h.acb fx fz fy ord with sm | pair
      · exact .inl ⟨by omega, sm⟩
      · exact .inr ⟨pair.2, pair.1⟩
  rw [cap (m := 103) pz (by omega : z^k < _)] at h bounds
  have kmem : min k 103 ∈ exps 7 103 :=
    mem_exps (capReduced hk red103) (by omega) (by omega) (by omega)
  have f : ReducedExponent 5 := ⟨by decide, .inl (by decide)⟩
  rcases bounds with b|b
  · exact liftPoint (rectFiveLarge kmem) (by decide) f (by omega) h (by omega) b.1 b.2
  · exact liftPoint (rectFiveSmall kmem) (by decide) f (by omega) h (by omega) b.1 b.2

private theorem twoSeven (rb : RationalBounds) (d6 : DegreeSix)
    (hj : ReducedExponent j) (hk : ReducedExponent k) (j7 : 7 ≤ j) (jk : j ≤ k) :
    Exclude 3 j k := by
  intro x y z h
  have fx := Full.pow (pos h.a_pos (by decide)) 3
  have py := pos h.b_pos (by omega)
  have pz := pos h.c_pos (by omega)
  have fy := (Full.pow py _).mono j7
  have fz := (Full.pow pz _).mono (j7.trans jk)
  have bounds : y^j < 2^102 ∧ z^k < 2^102 := by
    rcases le_total (z^k) (y^j) with ord | ord
    · have := bound375 rb d6 h fx fy (fz.mono (by decide)) ord
      omega
    · have := bound375 rb d6 h.acb fx fz (fy.mono (by decide)) ord
      omega
  rw [cap (m := 103) py (by omega : y^j < _),
      cap (m := 103) pz (by omega : z^k < _)] at h bounds
  refine liftPoint (rectSeven ?_ ?_) (by decide) (capReduced hj red103)
    (by omega) h (by omega) bounds.1 bounds.2
  · exact mem_exps (capReduced hj red103) (by omega) (by omega) (by omega)
  · exact mem_exps (capReduced hk red103) (by omega) (by omega) (by omega)

private theorem five_or_more (hj : ReducedExponent j) (j5 : 5 ≤ j) :
    j = 5 ∨ 7 ≤ j := by
  have p := hj.2.resolve_right (by omega)
  have odd := p.odd_of_ne_two (by omega)
  rcases odd with ⟨_,_⟩
  omega

/-- All reduced signatures with smallest exponent at least four
or middle exponent at least five. -/
theorem exclude_q852_oai (rb : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)
    ⦃i j k : ℕ⦄ (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (ij : i ≤ j) (jk : j ≤ k) (h : i ≥ 4 ∨ j ≥ 5) : Exclude i j k := by
  by_cases i4 : 4 ≤ i
  · exact allFour rb hi hj hk i4 ij jk
  have : i = 3 := by have := hi.1; omega
  subst i
  rcases five_or_more hj (by omega) with rfl | j7
  · rcases five_or_more hk jk with rfl | k7
    · exact twoFifth d6 d12
    · exact oneFifth rb d6 hk k7
  · exact twoSeven rb d6 hj hk j7 jk

end OAI.NumberTheory.Beal.Pair
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Pair.exclude_q852_oai := @OAI.NumberTheory.Beal.Pair.exclude_q852_oai
