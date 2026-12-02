-- Prove2me | solution 1 for OAI.TotientAsymptotic.uniform_prime_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T18:19:10.324265+00:00
-- url     : https://prove2.me/submissions/70d88f39-1190-465f-8878-11d62f7e69b2

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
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
import Mathlib.NumberTheory.Primorial
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_71.hex_53.Def_OAIQ556U000
import Definitions.hex_bb.hex_a9.Def_Sieve_Selberg_defs
import Theorems.hex_0a.hex_ac.Thm_SelbergSieve_selberg_bound_simple


namespace OAI
end OAI

section
section
namespace OAI

/-! Arithmetic data and renewal coefficients for counting totient values. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

def a (j : ℕ) : ℝ := (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1

def RenewalRootSet : Set ℝ :=
  {z | 0 < z ∧ z < 1 ∧ (∑' j : ℕ, a (j+1) * z^(j+1)) = 1}

def rho : ℝ := sInf RenewalRootSet

def lam : ℝ := Real.log (1 / rho)

def B (x : ℝ) : ℝ := Real.log (Real.log x)
def psi (b : ℝ) : ℝ := (Real.log b - Real.log (Real.log b)) / lam

def m (x : ℝ) : ℕ := ⌊psi (B x)⌋₊
def theta (x : ℝ) : ℝ := psi (B x) - m x

def P (H : ℕ) : ℕ := ⌊Real.log (Real.log (H : ℝ))⌋₊
def alpha (s : ℝ) : ℝ := lam * Real.exp (lam * s)

def largestPrimeFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)



def R (x : ℝ) (H : ℕ) : ℕ := m x - H
def L (x : ℝ) (H : ℕ) : ℕ := m x - P H

def bandScale (x : ℝ) (i : ℕ) : ℝ :=
  alpha (theta x) * (m x-i : ℕ) * (rho^(m x-i))⁻¹

def xi (x : ℝ) (i : ℕ) : ℝ :=
  1 + (1/10000 : ℝ) * Real.exp (-((m x-i : ℕ) : ℝ) / 40)

structure RemainderDatum (L : ℕ) where
  primes : Fin L → ℕ
  cofactor : ℕ

def remainderPrime {J : ℕ} (η : RemainderDatum J) (i : ℕ) : ℕ :=
  if hi : 1 ≤ i ∧ i ≤ J then η.primes ⟨i-1, by omega⟩ else 1

def remainderCoord {J : ℕ} (x : ℝ) (η : RemainderDatum J) (i : ℕ) : ℝ :=
  if i = 0 then B x else Real.log (Real.log (remainderPrime η i : ℝ))

def IsBasicRemainder (x : ℝ) (H : ℕ) (η : RemainderDatum (L x H)) : Prop :=
  0 < η.cofactor ∧
  (∀ i ∈ Finset.Icc 1 (L x H),
    (remainderPrime η i).Prime ∧
    (9/10 : ℝ) * bandScale x i ≤ remainderCoord x η i ∧
    remainderCoord x η i ≤ (11/10 : ℝ) * bandScale x i) ∧
  (∀ i ∈ Finset.Icc 0 (L x H),
    (∑ r ∈ Finset.Icc (i+1) (L x H), a (r-i) * remainderCoord x η r) ≤
      (if i = L x H then 1 else xi x i) * remainderCoord x η i) ∧
  largestPrimeFactor η.cofactor ≤ remainderPrime η (L x H) ∧
  Real.log (η.cofactor : ℝ) ≤ Real.exp (2 * bandScale x (L x H))

def remainderTail (x : ℝ) (H : ℕ) (η : RemainderDatum (L x H)) : ℕ :=
  η.cofactor * ∏ i ∈ Finset.Icc (R x H+1) (L x H), remainderPrime η i

structure PrefixDatum (R : ℕ) where
  primes : Fin R → ℕ
  d : ℕ

def IsPrefixDatum (x : ℝ) (H : ℕ) (ζ : PrefixDatum (R x H)) : Prop :=
  ∃ η : RemainderDatum (L x H), IsBasicRemainder x H η ∧
    (remainderTail x H η).totient = ζ.d ∧
    ∀ i : Fin (R x H), ζ.primes i = remainderPrime η (i.val+1)

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
The published comparison input for the conditional collision proof.

Kevin Ford, *The distribution of totients*, Ramanujan J. 2 (1998), 67–151,
revised arXiv:1104.3264v2 (14 July 2013), Lemma 5.1, pp. 21–22.
The published statement permits `k ≥ 1`, including a single surviving
prime. The author-hosted copy also makes this endpoint explicit:
https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf (Lemma 5.1).
We use its specialization with no auxiliary factors (`l = 0`) and with
the entire left shifted product squarefree above the terminal cutoff. The
latter is already part of the application’s good-witness conditions. All its
cutoff, small-remainder, small-cancelled-product and separation hypotheses
are retained here. Its larger smooth-factor exponent is sufficient for the
application; we do not assume the new comparison proposition of the manuscript.
-/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Local sieve densities for a prime q with b*q+1 also prime. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

def shiftedSieveRoots (p b : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun r => r*((b:ZMod p)*r+1)=0)

lemma shiftedSieveRoots_of_dvd (p b : ℕ) [Fact p.Prime] (hpb : p ∣ b) :
    shiftedSieveRoots p b = {0} := by
  have hb : (b:ZMod p)=0 := by simpa only [ZMod.natCast_eq_zero_iff] using hpb
  ext r
  simp [shiftedSieveRoots,hb]

lemma shiftedSieveRoots_of_not_dvd (p b : ℕ) [Fact p.Prime] (hpb : ¬p ∣ b) :
    shiftedSieveRoots p b = {0,-(b:ZMod p)⁻¹} := by
  have hb : (b:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff b p).not.mpr hpb
  have hlin (r : ZMod p) : (b:ZMod p)*r+1=0 ↔ r=-(b:ZMod p)⁻¹ := by
    constructor
    · intro hr
      apply mul_left_cancel₀ hb
      rw [mul_neg,mul_inv_cancel₀ hb]
      exact eq_neg_of_add_eq_zero_left hr
    · rintro rfl
      simp [hb]
  ext r
  simp [shiftedSieveRoots,mul_eq_zero,hlin]

lemma shiftedSieveRoots_card (p b : ℕ) [Fact p.Prime] :
    (shiftedSieveRoots p b).card = if p ∣ b then 1 else 2 := by
  by_cases hpb : p ∣ b
  · simp [shiftedSieveRoots_of_dvd p b hpb,hpb]
  · rw [shiftedSieveRoots_of_not_dvd p b hpb,ite_eq_right hpb]
    have hb : (b:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff b p).not.mpr hpb
    exact Finset.card_pair (Ne.symm (neg_ne_zero.mpr (inv_ne_zero hb)))

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The concrete two-linear-form sieve used for shifted primes. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

def shiftedSievePolynomial (b q : ℕ) : ℕ := q*(b*q+1)

lemma shiftedSievePolynomial_strictMono (b : ℕ) : StrictMono (shiftedSievePolynomial b) := by
  intro q r hqr
  have hsq := Nat.mul_le_mul hqr.le hqr.le
  have hh := Nat.mul_le_mul_left b hsq
  dsimp [shiftedSievePolynomial]
  nlinarith

def oddSievePrimes (z : ℕ) : Finset ℕ :=
  (Nat.primesLE z).filter (fun p => p ≠ 2)

lemma mem_oddSievePrimes {z p : ℕ} : p ∈ oddSievePrimes z ↔ p ≤ z ∧ p.Prime ∧ p ≠ 2 := by
  simp [oddSievePrimes,Nat.mem_primesLE,and_assoc]

lemma oddSievePrimes_prod_squarefree (z : ℕ) : Squarefree (∏ p ∈ oddSievePrimes z,p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    have hpp := (mem_oddSievePrimes.mp hp).2.1
    have hqp := (mem_oddSievePrimes.mp hq).2.1
    exact hpp.coprime_iff_not_dvd.mpr (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd))
  · intro p hp
    exact (mem_oddSievePrimes.mp hp).2.1.squarefree

lemma mem_oddSievePrimes_of_dvd {z p : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ oddSievePrimes z,q) : p ∈ oddSievePrimes z := by
  obtain ⟨q,hq,hdq⟩ := hp.prime.exists_mem_finset_dvd hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (mem_oddSievePrimes.mp hq).2.1).mp hdq
  simpa only [he] using hq

def shiftedSieveDensity (b : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => if p ∣ b then (p:ℝ)⁻¹ else 2/(p:ℝ))

lemma shiftedSieveDensity_prime (b p : ℕ) (hp : p.Prime) :
    shiftedSieveDensity b p = if p ∣ b then (p:ℝ)⁻¹ else 2/(p:ℝ) := by
  simp [shiftedSieveDensity,ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

lemma shiftedSieveDensity_positive (b p : ℕ) (hp : p.Prime) : 0 < shiftedSieveDensity b p := by
  rw [shiftedSieveDensity_prime b p hp]
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

lemma shiftedSieveDensity_lt_one (b p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    shiftedSieveDensity b p < 1 := by
  rw [shiftedSieveDensity_prime b p hp]
  have hpR : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hp.two_le; omega)
  split_ifs
  · exact inv_lt_one_of_one_lt₀ (by linarith)
  · exact (div_lt_one (by linarith)).mpr hpR

/-- Every density and support here is concrete; only the local discrepancy and
bounding sum remain to be estimated in the subsequent counting argument. -/
def shiftedPrimeSieve (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) : SelbergSieve where
  support := (Finset.Icc 1 X).image (shiftedSievePolynomial b)
  prodPrimes := ∏ p ∈ oddSievePrimes z,p
  prodPrimes_squarefree := oddSievePrimes_prod_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X
  nu := shiftedSieveDensity b
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ => shiftedSieveDensity_positive b p hp
  nu_lt_one_of_prime := fun p hp hd => shiftedSieveDensity_lt_one b p hp
    (mem_oddSievePrimes.mp (mem_oddSievePrimes_of_dvd hp hd)).2.2
  level := y
  one_le_level := hy

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Finite product mass and its first logarithmic moment for the Selberg denominator. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

lemma subset_weight_moment (S : Finset ℕ) (w l : ℕ → ℝ)
    (hw : ∀ p ∈ S,0 ≤ w p) :
    (∑ T ∈ S.powerset,(∏ p ∈ T,w p)*(∑ p ∈ T,l p)) =
      (∏ p ∈ S,(1+w p))*(∑ p ∈ S,w p*l p/(1+w p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hwS : ∀ p ∈ S,0 ≤ w p := fun p hp => hw p (Finset.mem_insert_of_mem hp)
    have ha0 := hw a (Finset.mem_insert_self _ _)
    have hne : 1+w a ≠ 0 := by linarith
    have hnew : (∑ T ∈ S.powerset,(∏ p ∈ insert a T,w p)*(∑ p ∈ insert a T,l p)) =
        w a*l a*(∑ T ∈ S.powerset,∏ p ∈ T,w p)+
          w a*(∑ T ∈ S.powerset,(∏ p ∈ T,w p)*(∑ p ∈ T,l p)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      rw [Finset.prod_insert haT,Finset.sum_insert haT]
      ring_nf
    rw [Finset.sum_powerset_insert ha,hnew,← Finset.prod_one_add,ih hwS,
      Finset.prod_insert ha,Finset.sum_insert ha]
    field_simp [hne]
    ring

/-- If the first moment is at most half the cutoff, at least half of the
Euler-product mass comes from subsets below that cutoff. -/
lemma subset_weight_below_half (S : Finset ℕ) (w l : ℕ → ℝ)
    (hw : ∀ p ∈ S,0 ≤ w p) (hl : ∀ p ∈ S,0 ≤ l p)
    {L : ℝ} (hL : 0 < L)
    (hmean : (∑ p ∈ S,w p*l p/(1+w p)) ≤ L/2) :
    (∏ p ∈ S,(1+w p))/2 ≤
      ∑ T ∈ S.powerset,if (∑ p ∈ T,l p) ≤ L then (∏ p ∈ T,w p) else 0 := by
  classical
  have hwT (T : Finset ℕ) (hT : T ∈ S.powerset) : 0 ≤ ∏ p ∈ T,w p :=
    Finset.prod_nonneg (fun p hp => hw p (Finset.mem_powerset.mp hT hp))
  have hlT (T : Finset ℕ) (hT : T ∈ S.powerset) : 0 ≤ ∑ p ∈ T,l p :=
    Finset.sum_nonneg (fun p hp => hl p (Finset.mem_powerset.mp hT hp))
  have hpoint : ∀ T ∈ S.powerset,L*(∏ p ∈ T,w p) ≤
      L*(if (∑ p ∈ T,l p) ≤ L then (∏ p ∈ T,w p) else 0)+
        (∏ p ∈ T,w p)*(∑ p ∈ T,l p) := by
    intro T hT
    split_ifs with hsmall
    · nlinarith [mul_nonneg (hwT T hT) (hlT T hT)]
    · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (hwT T hT)
      nlinarith
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.prod_one_add,
    subset_weight_moment S w l hw] at hsum
  have hprod : 0 ≤ ∏ p ∈ S,(1+w p) := Finset.prod_nonneg (fun p hp => by have := hw p hp; linarith)
  have hm := mul_le_mul_of_nonneg_left hmean hprod
  nlinarith

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Existence, uniqueness and positivity of the renewal parameters. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

def renewalSeries (r : ℝ) : ℝ := ∑' n : ℕ, a (n+1) * r^(n+1)

@[simp] lemma renewalSeries_zero : renewalSeries 0 = 0 := by
  simp [renewalSeries]

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Uniform finite tail bounds and nonnegative coefficients from exponential random variables. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic


open MeasureTheory ProbabilityTheory
open scoped Classical

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Reciprocal totient majorants, including repeated primes in the cofactor. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
The cofactor envelope from Mertens' published prime-product theorem.
We use only its upper bound, stated as Theorem 1.1, equation (1.2), in
J. D. Lichtman, *Mertens' prime product formula, dissected*,
arXiv:2002.03361v3 (2021), citing Mertens (1874),
*J. reine angew. Math.* 78, 46–62. This is an explicit conditional input.
-/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

def primeEulerProduct (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (p : ℝ)/(p-1)

lemma totient_ratio_product {n : ℕ} (hn : 0 < n) :
    (n : ℝ)/n.totient = ∏ p ∈ n.primeFactors, (p : ℝ)/(p-1) := by
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hprod : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p-1 : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have hh : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  have he := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors n)
  push_cast at he
  have he' : (n.totient : ℝ)*(∏ p ∈ n.primeFactors, (p : ℝ)) =
      n*(∏ p ∈ n.primeFactors, (p-1 : ℝ)) := by
    convert he using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  rw [Finset.prod_div_distrib]
  exact (div_eq_div_iff hφ.ne' hprod.ne').mpr (by nlinarith [he'])

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A finite summation-by-parts bound sufficient for the Mertens product. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

private lemma weighted_sum_le_harmonic (a : ℕ → ℝ) (C : ℝ)
    (ha0 : a 0=0)
    (hA : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), a i) ≤ C*(n+1)) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), a i/(i : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), a i)/(n+1)+C*(harmonic n : ℝ) := by
  induction n with
  | zero => simp [ha0]
  | succ n ih =>
    have hn : (0 : ℝ)<n+1 := by positivity
    have hn2 : (0 : ℝ)<n+2 := by positivity
    let A := ∑ i ∈ Finset.range (n+2), a i
    have hA' : A ≤ C*(n+2) := by
      convert hA (n+1) using 1
      all_goals try with_reducible_and_instances rfl
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    have hstep : A/(n+1) ≤ A/(n+2)+C/(n+1) := by
      apply (div_le_iff₀ hn).mpr
      have hdiv : A/(n+2) ≤ C := (div_le_iff₀ hn2).mpr hA'
      have he : A/(n+2)*(n+2)=A := div_mul_cancel₀ A hn2.ne'
      rw [add_mul,div_mul_cancel₀ _ hn.ne']
      nlinarith
    have hrec : A=(∑ i ∈ Finset.range (n+1), a i)+a (n+1) := by
      exact Finset.sum_range_succ a (n+1)
    calc
      _ = (∑ i ∈ Finset.range (n+1), a i/(i : ℝ))+a (n+1)/(n+1) := by
        rw [Finset.sum_range_succ]
        push_cast
        rfl
      _ ≤ (∑ i ∈ Finset.range (n+1), a i)/(n+1)+C*(harmonic n : ℝ)+
          a (n+1)/(n+1) := add_le_add ih le_rfl
      _ = A/(n+1)+C*(harmonic n : ℝ) := by
        rw [hrec,add_div]
        ring
      _ ≤ A/(n+2)+C/(n+1)+C*(harmonic n : ℝ) := add_le_add hstep le_rfl
      _ = _ := by
        rw [harmonic_succ]
        push_cast
        dsimp [A]
        ring

/-- Only a coarse logarithmic bound is needed; no Mertens theorem is assumed. -/
lemma prime_log_mass_le (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log p/(p : ℝ)) ≤
      Real.log 4*(2+Real.log N) := by
  classical
  let a : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
  have he (n : ℕ) : (∑ i ∈ Finset.range (n+1), a i)=Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,← Nat.range_succ_eq_Icc_zero,
      Finset.sum_filter]

  have hA (n : ℕ) : (∑ i ∈ Finset.range (n+1), a i) ≤ Real.log 4*(n+1) := by
    rw [he]
    have hh := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    have hc : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith
  have hb := weighted_sum_le_harmonic a (Real.log 4) (by simp [a]) hA N
  have hsum : (∑ i ∈ Finset.range (N+1), a i/(i : ℝ))=
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log p/(p : ℝ) := by
    rw [Nat.range_succ_eq_Icc_zero,Finset.sum_filter]
    simp only [a,ite_div,zero_div]
    symm
    apply Finset.sum_subset (fun p hp => by
      have hh := Finset.mem_Icc.mp hp
      exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
    · intro p hp hnot
      have hp2 : p<2 := by
        have hh := Finset.mem_Icc.mp hp
        simp only [Finset.mem_Icc,not_and_or,not_le] at hnot
        omega
      have hprime : ¬p.Prime := fun hh => (not_le_of_gt hp2) hh.two_le
      simp [hprime]
  rw [hsum] at hb
  have ht := (div_le_iff₀ (show (0 : ℝ)<N+1 by positivity)).mpr (hA N)
  have hh := harmonic_le_one_add_log N
  have hc : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hh hc
  nlinarith

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A finite Euler-product lower bound for the concrete Selberg denominator. -/
noncomputable section
open scoped BigOperators
open BoundingSieve SelbergSieve
namespace TotientAsymptotic

def shiftedSieveWeight (b p : ℕ) : ℝ :=
  shiftedSieveDensity b p / (1-shiftedSieveDensity b p)

lemma shiftedSieveWeight_nonneg (b : ℕ) {z p : ℕ} (hp : p ∈ oddSievePrimes z) :
    0 ≤ shiftedSieveWeight b p := by
  obtain ⟨_,hpp,hp2⟩ := mem_oddSievePrimes.mp hp
  exact div_nonneg (shiftedSieveDensity_positive b p hpp).le
    (sub_pos.mpr (shiftedSieveDensity_lt_one b p hpp hp2)).le

lemma shiftedSieveWeight_moment (b : ℕ) {z p : ℕ} (hp : p ∈ oddSievePrimes z) :
    shiftedSieveWeight b p * Real.log p / (1+shiftedSieveWeight b p) =
      shiftedSieveDensity b p * Real.log p := by
  obtain ⟨_,hpp,hp2⟩ := mem_oddSievePrimes.mp hp
  have hn : 1-shiftedSieveDensity b p ≠ 0 :=
    (sub_pos.mpr (shiftedSieveDensity_lt_one b p hpp hp2)).ne'
  have hn' : 1+shiftedSieveWeight b p ≠ 0 := by
    have := shiftedSieveWeight_nonneg b hp
    linarith
  unfold shiftedSieveWeight
  field_simp
  ring

lemma shiftedSieve_moment_le (b z : ℕ) (hz : 2 ≤ z) :
    (∑ p ∈ oddSievePrimes z,
      shiftedSieveWeight b p * Real.log p / (1+shiftedSieveWeight b p)) ≤
        2*Real.log 4*(2+Real.log z) := by
  have hpoint (p : ℕ) (hp : p ∈ oddSievePrimes z) :
      shiftedSieveWeight b p * Real.log p / (1+shiftedSieveWeight b p) ≤
        2*(Real.log p/(p:ℝ)) := by
    obtain ⟨_,hpp,_⟩ := mem_oddSievePrimes.mp hp
    rw [shiftedSieveWeight_moment b hp,shiftedSieveDensity_prime b p hpp]
    have hp0 : (0:ℝ)<p := by exact_mod_cast hpp.pos
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    split_ifs <;> simp only [div_eq_mul_inv] <;> nlinarith [mul_nonneg (inv_nonneg.mpr hp0.le) hl]
  calc
    _ ≤ ∑ p ∈ oddSievePrimes z,2*(Real.log p/(p:ℝ)) := Finset.sum_le_sum hpoint
    _ ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime,2*(Real.log p/(p:ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpz,hpp,_⟩ := mem_oddSievePrimes.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le,hpz⟩,hpp⟩
      · intro p hp _
        have hpp := (Finset.mem_filter.mp hp).2
        exact mul_nonneg (by norm_num) (div_nonneg
          (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      nlinarith [prime_log_mass_le z hz]

lemma shiftedSieveTerms_prod (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (T : Finset ℕ) (hT : T ⊆ oddSievePrimes z) :
    selbergTerms (shiftedPrimeSieve b X z y hy).toBoundingSieve (∏ p ∈ T,p) =
      ∏ p ∈ T,shiftedSieveWeight b p := by
  rw [(selbergTerms_mult _).map_prod_of_prime T
    (fun p hp => (mem_oddSievePrimes.mp (hT hp)).2.1)]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := (mem_oddSievePrimes.mp (hT hp)).2.1
  rw [SelbergSieve.selbergTerms_apply]
  simp only [hpp.primeFactors,Finset.prod_singleton]
  change shiftedSieveDensity b p * (1/(1-shiftedSieveDensity b p)) = _
  simp [shiftedSieveWeight,div_eq_mul_inv]

lemma shiftedSieveBoundingSum_powerset (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    selbergBoundingSum (shiftedPrimeSieve b X z y hy) =
      ∑ T ∈ (oddSievePrimes z).powerset,
        if ((∏ p ∈ T,p : ℕ):ℝ)^2 ≤ y then ∏ p ∈ T,shiftedSieveWeight b p else 0 := by
  classical
  have hsq := oddSievePrimes_prod_squarefree z
  unfold selbergBoundingSum
  change (∑ d ∈ (∏ p ∈ oddSievePrimes z,p).divisors,
    if (d:ℝ)^2 ≤ y then selbergTerms (shiftedPrimeSieve b X z y hy).toBoundingSieve d else 0) = _
  rw [← Nat.divisors_filter_squarefree_of_squarefree hsq,
    Nat.sum_divisors_filter_squarefree hsq.ne_zero,Nat.factors_eq]
  simp only [List.toFinset_coe,Finset.prod_val]
  change (∑ T ∈ (∏ p ∈ oddSievePrimes z,p).primeFactors.powerset,
    if ((∏ p ∈ T,p : ℕ):ℝ)^2 ≤ y then
      selbergTerms (shiftedPrimeSieve b X z y hy).toBoundingSieve (∏ p ∈ T,p) else 0) = _
  rw [Nat.primeFactors_prod (fun p hp => (mem_oddSievePrimes.mp hp).2.1)]
  apply Finset.sum_congr rfl
  intro T hT
  rw [shiftedSieveTerms_prod b X z y hy T (Finset.mem_powerset.mp hT)]

/-- The logarithmic first moment confines at least half of the Euler product to
integers within the square-root cutoff used by Selberg's denominator. -/
theorem shiftedSieveBoundingSum_lower (b X z : ℕ) (y : ℝ) (hy : 1 < y)
    (hz : 2 ≤ z) (hscale : 8*Real.log 4*(2+Real.log z) ≤ Real.log y) :
    (∏ p ∈ oddSievePrimes z,(1+shiftedSieveWeight b p))/2 ≤
      selbergBoundingSum (shiftedPrimeSieve b X z y hy.le) := by
  classical
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hl : 0 < Real.log y / 2 := by positivity
  have hm : (∑ p ∈ oddSievePrimes z,
      shiftedSieveWeight b p * Real.log p / (1+shiftedSieveWeight b p)) ≤
        (Real.log y/2)/2 := by
    nlinarith [shiftedSieve_moment_le b z hz]
  have hh := subset_weight_below_half (oddSievePrimes z) (shiftedSieveWeight b)
    (fun p => Real.log p) (fun p hp => shiftedSieveWeight_nonneg b hp)
    (fun p hp => Real.log_nonneg (by
      exact_mod_cast (mem_oddSievePrimes.mp hp).2.1.one_lt.le)) hl hm
  apply hh.trans
  rw [shiftedSieveBoundingSum_powerset]
  apply Finset.sum_le_sum
  intro T hT
  have hTp := Finset.mem_powerset.mp hT
  have hprimes : ∀ p ∈ T,p.Prime := fun p hp => (mem_oddSievePrimes.mp (hTp hp)).2.1
  have hpos : (0:ℝ) < (∏ p ∈ T,p : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => (hprimes p hp).pos)
  have hlog : Real.log ((∏ p ∈ T,p : ℕ):ℝ) = ∑ p ∈ T,Real.log p := by
    rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hprimes p hp).ne_zero)]
  split_ifs with hsmall hcut hcut
  · exact le_rfl
  · exfalso
    apply hcut
    apply (Real.log_le_log_iff (sq_pos_of_pos hpos) (by linarith : 0<y)).mp
    rw [Real.log_pow,hlog]
    norm_num
    linarith
  · exact Finset.prod_nonneg (fun p hp => shiftedSieveWeight_nonneg b (hTp hp))
  · exact le_rfl

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Factor-count additivity and largest-factor alignment for collision pairs. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

lemma primeFactor_le_largest {n p : ℕ} (hp : p ∈ n.primeFactorsList) :
    p ≤ largestPrimeFactor n := by
  have hm : p ∈ n.primeFactors := by
    change p ∈ n.primeFactorsList.toFinset
    exact List.mem_toFinset.mpr hp
  exact (Finset.le_sup (f := id) hm).trans (le_max_right _ _)

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The finite Euler product bounds the entire smooth residual-integer sum. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

def reciprocalNatHom : ℕ →* ℝ where
  toFun := fun n => (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intro m n; simp [mul_comm]

lemma prime_reciprocal_norm_lt_one {p : ℕ} (hp : p.Prime) : ‖reciprocalNatHom p‖ < 1 := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  simpa only [reciprocalNatHom,MonoidHom.coe_mk,OneHom.coe_mk,Real.norm_eq_abs,
    abs_inv,abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)] using (inv_lt_one₀ (zero_lt_one.trans hpR)).mpr hpR

lemma reciprocal_prime_factor (p : ℕ) (hp : p.Prime) :
    (1-reciprocalNatHom p)⁻¹=(p : ℝ)/(p-1) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change (1-(p : ℝ)⁻¹)⁻¹=(p : ℝ)/(p-1)
  field_simp

/-- Only positivity and smoothness are used; the residuals may repeat prime
factors and the upper cutoff on their size is arbitrary. -/
theorem smooth_residual_reciprocal_mass (N : ℕ) (Q : Finset ℕ)
    (hQ : ∀ n ∈ Q, 0 < n ∧ largestPrimeFactor n ≤ N) :
    (∑ n ∈ Q, (n : ℝ)⁻¹) ≤ primeEulerProduct N := by
  classical
  let S := Finset.Icc 2 N
  have hm (n : ℕ) (hn : n ∈ Q) : n ∈ Nat.factoredNumbers S := by
    refine ⟨(hQ n hn).1.ne',?_⟩
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactorsList hp).two_le,
      (primeFactor_le_largest hp).trans (hQ n hn).2⟩
  let e : {n // n ∈ Q} → Nat.factoredNumbers S := fun n => ⟨n.1,hm n.1 n.2⟩
  let T : Finset (Nat.factoredNumbers S) := Q.attach.image e
  have he : Function.Injective e := by
    intro n m h
    apply Subtype.ext
    exact congrArg (fun z : Nat.factoredNumbers S => z.val) h
  have hsum : (∑ n ∈ Q, (n : ℝ)⁻¹) = ∑ n ∈ T, reciprocalNatHom n := by
    dsimp only [T]
    rw [Finset.sum_image (fun n _ m _ h => he h)]
    change (∑ n ∈ Q, (n : ℝ)⁻¹) = ∑ n ∈ Q.attach, (n.val : ℝ)⁻¹
    exact (Finset.sum_attach Q (fun n : ℕ => (n : ℝ)⁻¹)).symm
  have hseries := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := reciprocalNatHom) (fun {_} hp => prime_reciprocal_norm_lt_one hp) S
  calc
    _ = ∑ n ∈ T, reciprocalNatHom n := hsum
    _ ≤ ∑' n : Nat.factoredNumbers S, reciprocalNatHom n := by
      apply hseries.1.of_norm.sum_le_tsum
      intro n _
      change 0 ≤ (n.val : ℝ)⁻¹
      positivity
    _ = ∏ p ∈ S with p.Prime, (1-reciprocalNatHom p)⁻¹ := hseries.2.tsum_eq
    _ = primeEulerProduct N := by
      apply Finset.prod_congr rfl
      intro p hp
      exact reciprocal_prime_factor p (Finset.mem_filter.mp hp).2

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Total factor counts and largest-factor locations for normal shifts. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A coarse numerical separation sufficient for the cofactor envelope. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Concrete renewal bounds needed for the manuscript's collision cutoff.
These are proved from the defining series; no additional numerical input is assumed. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
Minimal structural inputs from Ford, *The distribution of totients*,
arXiv:1104.3264v2 (14 July 2013), Theorems 10 and 16.

The exceptional sets count values with **some** failing preimage, as in the
convention preceding Theorem 10, p. 5.  Consequently every preimage of a value
outside the exceptional set satisfies the property.  Ford's coordinates in
(4.2), p. 17, are clamped double logarithms.  Theorem 16, (6.1)--(6.2), p. 29,
also supplies the terminal lower bound that allows removing this clamp.

The band center below is Ford's B*rho^i*(1-i/m), not the phase-dependent
`bandScale` in Basic.lean.  Passing between these two centers is an additional
analytic step, governed by the manuscript's equation alpha-comparison.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Cofinal logarithmic phases and convergence of the coefficient approximants. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
The comparison of the exact Ford band centers with the phase-dependent
centers in the manuscript, equation `alpha-comparison`.  The ratio is
independent of the retained prime index, so its convergence gives a
uniform comparison over all indices below `m`.
-/

noncomputable section
open scoped Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The exact logarithmic cutoff and polynomially separated collision layers. -/

noncomputable section
open scoped Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The zero alternative for weighted totient counts when no arithmetic seed exists. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
Arithmetic facts for the weighted companion theorem.  The inverse-fiber
transport is the elementary consequence used after Ford's propagation
construction (The distribution of totients, 2013 revision, Section 5,
equations (5.10)--(5.19), and Section 7.3).
-/

noncomputable section
open scoped BigOperators Topology

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Finiteness and order properties of the actual arithmetic prefix mass. -/

noncomputable section
open scoped BigOperators Topology Classical

namespace TotientAsymptotic

def remainderPrimeBound (x : ℝ) (i : ℕ) : ℕ :=
  max 1 ⌈Real.exp (Real.exp ((11/10 : ℝ) * bandScale x i))⌉₊

def remainderCofactorBound (x : ℝ) (H : ℕ) : ℕ :=
  ⌈Real.exp (Real.exp (2 * bandScale x (L x H)))⌉₊

lemma basic_remainder_prime_bound {x : ℝ} {H : ℕ}
    {η : RemainderDatum (L x H)} (hη : IsBasicRemainder x H η) (i : Fin (L x H)) :
    η.primes i ≤ remainderPrimeBound x (i.val+1) := by
  have hi : i.val+1 ∈ Finset.Icc 1 (L x H) := by simp
  have hp := hη.2.1 (i.val+1) hi
  have heq : remainderPrime η (i.val+1) = η.primes i := by
    simp [remainderPrime, i.isLt]
  have hcoord : remainderCoord x η (i.val+1) =
      Real.log (Real.log (η.primes i : ℝ)) := by
    simp only [remainderCoord, Nat.add_one_ne_zero, ↓reduceIte, heq]
  rw [heq] at hp
  have hpos : (1 : ℝ) < η.primes i := by exact_mod_cast hp.1.one_lt
  have hlog := Real.log_pos hpos
  have hu : Real.log (Real.log (η.primes i : ℝ)) ≤ (11/10 : ℝ)*bandScale x (i.val+1) := by
    simpa only [hcoord] using hp.2.2
  have hb := (Real.log_le_iff_le_exp (zero_lt_one.trans hpos)).1
    ((Real.log_le_iff_le_exp hlog).1 hu)
  have hb' : η.primes i ≤ ⌈Real.exp (Real.exp ((11/10 : ℝ)*bandScale x (i.val+1)))⌉₊ := by
    exact_mod_cast hb.trans (Nat.le_ceil _)
  exact hb'.trans (le_max_right _ _)

lemma basic_remainder_cofactor_bound {x : ℝ} {H : ℕ}
    {η : RemainderDatum (L x H)} (hη : IsBasicRemainder x H η) :
    η.cofactor ≤ remainderCofactorBound x H := by
  have hp : (0 : ℝ) < η.cofactor := by exact_mod_cast hη.1
  have hb := (Real.log_le_iff_le_exp hp).1 hη.2.2.2.2
  exact_mod_cast hb.trans (Nat.le_ceil _)

def remainderUniverse (x : ℝ) (H : ℕ) : Set (RemainderDatum (L x H)) :=
  {η | (∀ i, η.primes i ≤ remainderPrimeBound x (i.val+1)) ∧
    η.cofactor ≤ remainderCofactorBound x H}

lemma remainderUniverse_finite (x : ℝ) (H : ℕ) : (remainderUniverse x H).Finite := by
  let F : RemainderDatum (L x H) → (Fin (L x H) → ℕ) × ℕ := fun η => (η.primes, η.cofactor)
  have hF : Function.Injective F := by
    intro η ξ h
    cases η
    cases ξ
    simpa [F, Prod.mk.injEq] using h
  have hf := (Set.Finite.pi (fun i : Fin (L x H) =>
    Set.finite_Iic (remainderPrimeBound x (i.val+1)))).prod
    (Set.finite_Iic (remainderCofactorBound x H))
  have hp := hf.preimage hF.injOn
  convert hp using 1
  all_goals try with_reducible_and_instances rfl
  ext η
  simp [remainderUniverse, F, Pi.le_def]

lemma basicRemainders_finite (x : ℝ) (H : ℕ) :
    {η : RemainderDatum (L x H) | IsBasicRemainder x H η}.Finite := by
  apply (remainderUniverse_finite x H).subset
  intro η hη
  exact ⟨fun i => basic_remainder_prime_bound hη i, basic_remainder_cofactor_bound hη⟩

def prefixOfRemainder (x : ℝ) (H : ℕ) (η : RemainderDatum (L x H)) : PrefixDatum (R x H) :=
  ⟨fun i => remainderPrime η (i.val+1), (remainderTail x H η).totient⟩

lemma isPrefixDatum_iff (x : ℝ) (H : ℕ) (ζ : PrefixDatum (R x H)) :
    IsPrefixDatum x H ζ ↔ ∃ η : RemainderDatum (L x H),
      IsBasicRemainder x H η ∧ prefixOfRemainder x H η = ζ := by
  constructor
  · rintro ⟨η, hη, hd, hp⟩
    refine ⟨η, hη, ?_⟩
    cases ζ with
    | mk primes d =>
      simp only [prefixOfRemainder, PrefixDatum.mk.injEq]
      exact ⟨funext (fun i => (hp i).symm), hd⟩
  · rintro ⟨η, hη, rfl⟩
    exact ⟨η, hη, rfl, fun _ => rfl⟩

theorem prefixData_finite (x : ℝ) (H : ℕ) :
    {ζ : PrefixDatum (R x H) | IsPrefixDatum x H ζ}.Finite := by
  have h := (basicRemainders_finite x H).image (prefixOfRemainder x H)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext ζ
  simp only [Set.mem_ofPred_eq, Set.mem_image, isPrefixDatum_iff]

end TotientAsymptotic
end

end OAI
end
end

section
section
namespace OAI

/-! Coarse bands are ordered and disjoint, including across two witnesses. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The finite tail witness extracted from a basic remainder. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Normalization of totient counts and uniform coefficient asymptotics. -/

noncomputable section
open scoped Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic
end

end OAI
end
end

section
section
namespace OAI

/-!
The triangular slack calculation underlying `lem:simplex` and
`eq:intersection-volume` in the manuscript. These are identities for the
actual renewal coefficients, with no volume or counting estimate assumed.
-/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The elementary simplex volume used by the prefix mass calculation. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Exact finite-tail intersection volumes, before prime-box approximation. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
The dominated convolution limit needed for the finite-tail volume asymptotic.
The sole published input here is Ford's bounded renewal error, Lemma 3.7 of
*The distribution of totients*, arXiv:1104.3264v2 (2013), with Ford's constant
lambda denoted by gamma in this development.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The normalized finite-tail budget and its renewal-convolution limit. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Uniform exponential approximation for the shrinking tail of a simplex. -/

noncomputable section
open scoped Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Exponential limit of the finite-tail simplex factor, uniformly in phase. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The finite-tail prefactor, including its dependence on the moving phase. -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Convergence of the actual finite-tail intersection volumes. -/

noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A fixed finite universe for the phase-dependent inclusion-exclusion sums. -/

noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
attribute [local instance] Classical.propDecidable

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-!
Unit-box prime sums. The conditional input is the one-dimensional Mertens
estimate displayed in the proof of Ford, *The distribution of totients*,
arXiv:1104.3264v2 (2013), Lemma 3.1, p. 11: the reciprocal-shift sum over
`exp(exp(m-1)) ≤ p < exp(exp(m))` equals `1 + O(exp(-m))`.
-/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Reciprocal prime mass of finite disjoint unions of unit boxes. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Fixed finite tail support and exact grouping of the actual prefix mass. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace TotientAsymptotic

def prefixDataFinset (x : ℝ) (H : ℕ) : Finset (PrefixDatum (R x H)) :=
  (prefixData_finite x H).toFinset

@[simp] lemma mem_prefixDataFinset {x : ℝ} {H : ℕ} {ζ : PrefixDatum (R x H)} :
    ζ ∈ prefixDataFinset x H ↔ IsPrefixDatum x H ζ := by
  simp [prefixDataFinset]

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Reconstructing a basic remainder from its prime prefix and finite tail witness. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Exact separation of the prime prefix from its discrete tail thresholds. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Summing over witnesses is an upper bound, including repeated tail primes. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace TotientAsymptotic

def basicRemainderFinset (x : ℝ) (H : ℕ) : Finset (RemainderDatum (L x H)) :=
  (basicRemainders_finite x H).toFinset

@[simp] lemma mem_basicRemainderFinset {x : ℝ} {H : ℕ} {η : RemainderDatum (L x H)} :
    η ∈ basicRemainderFinset x H ↔ IsBasicRemainder x H η := by
  simp [basicRemainderFinset]

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Exact suffix totient factorizations for basic witnesses. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Smoothness of the residual totient in an actual basic collision witness. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

lemma largestPrimeFactor_le_of_prime_divisors {n z : ℕ} (hz : 1 ≤ z)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → n ≠ 0 → p ≤ z) : largestPrimeFactor n ≤ z := by
  apply max_le hz
  apply Finset.sup_le
  intro p hp
  obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact h p hp' hd hn

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Largest-factor bands derived from normality, including the small-prime case. -/

noncomputable section

namespace TotientAsymptotic

lemma largestPrimeFactor_le_self {n : ℕ} (hn : 1 ≤ n) : largestPrimeFactor n ≤ n := by
  apply largestPrimeFactor_le_of_prime_divisors hn
  intro p _ hp hn0
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hp

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Elementary lower bounds for the sieve Euler product. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

lemma primeEulerProduct_log_lower (N : ℕ) : Real.log N ≤ primeEulerProduct N := by
  have h := smooth_residual_reciprocal_mass N (Finset.Icc 1 N) (by
    intro n hn
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hn
    exact ⟨hn1,(largestPrimeFactor_le_self hn1).trans hnN⟩)
  have he : (∑ n ∈ Finset.Icc 1 N,(n:ℝ)⁻¹) = (harmonic N:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [he] at h
  have hl := log_le_harmonic_floor (N:ℝ) (Nat.cast_nonneg N)
  simp only [Nat.floor_natCast] at hl
  exact hl.trans h

lemma oddEulerProduct_eq (z : ℕ) (hz : 2 ≤ z) :
    primeEulerProduct z = 2 * ∏ p ∈ oddSievePrimes z,(p:ℝ)/(p-1) := by
  classical
  have htwo : 2 ∈ (Finset.Icc 2 z).filter Nat.Prime := by norm_num [hz]
  have hs : oddSievePrimes z = ((Finset.Icc 2 z).filter Nat.Prime).erase 2 := by
    ext p
    simp only [mem_oddSievePrimes,Finset.mem_erase,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨hpz,hpp,hp2⟩
      exact ⟨hp2,⟨hpp.two_le,hpz⟩,hpp⟩
    · rintro ⟨hp2,⟨_,hpz⟩,hpp⟩
      exact ⟨hpz,hpp,hp2⟩
  rw [hs,primeEulerProduct,← Finset.mul_prod_erase _ _ htwo]
  norm_num

lemma oddEulerProduct_log_lower (z : ℕ) (hz : 2 ≤ z) :
    Real.log z / 2 ≤ ∏ p ∈ oddSievePrimes z,(p:ℝ)/(p-1) := by
  have h := primeEulerProduct_log_lower z
  rw [oddEulerProduct_eq z hz] at h
  linarith

lemma shiftedSieveWeight_euler_factor (b p : ℕ) (hpp : p.Prime) (hp2 : p ≠ 2) :
    ((p:ℝ)/(p-1))^2 ≤
      (1+shiftedSieveWeight b p) * (if p ∣ b then (p:ℝ)/(p-1) else 1) := by
  have hpR : (2:ℝ) < p := by have := hpp.two_le; exact_mod_cast (by omega : 2<p)
  rw [shiftedSieveWeight,shiftedSieveDensity_prime b p hpp]
  split_ifs with hd
  · have hn : (p:ℝ)≠0 := by linarith
    have he : 1+(p:ℝ)⁻¹/(1-(p:ℝ)⁻¹) = (p:ℝ)/(p-1) := by
      field_simp [show (p:ℝ)-1≠0 by linarith]
      ring
    rw [he]
    exact le_of_eq (pow_two _)
  · have hn : (p:ℝ)-2>0 := by linarith
    have hn' : (p:ℝ)-1>0 := by linarith
    have he : 1+2/(p:ℝ)/(1-2/(p:ℝ)) = (p:ℝ)/(p-2) := by field_simp <;> ring
    rw [mul_one,he]
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hn') hn).mpr
    nlinarith

lemma sieve_exceptional_product_le_totient {b : ℕ} (hb : 0 < b) (z : ℕ) :
    (∏ p ∈ oddSievePrimes z,if p ∣ b then (p:ℝ)/(p-1) else 1) ≤ (b:ℝ)/b.totient := by
  classical
  rw [← Finset.prod_filter,totient_ratio_product hb]
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_oddSievePrimes.mp hp).2.1,hd,hb.ne'⟩
  · intro p hp
    have hpp := (mem_oddSievePrimes.mp (Finset.mem_filter.mp hp).1).2.1
    have hp1 : (1:ℝ)<p := by exact_mod_cast hpp.one_lt
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · intro p hp _
    have hp1 : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    apply (le_div_iff₀ (by linarith : (0:ℝ)<p-1)).mpr
    linarith

lemma shiftedSieveEulerProduct_lower {b : ℕ} (hb : 0 < b) (z : ℕ) (hz : 2 ≤ z) :
    (Real.log z)^2 / 4 ≤
      (∏ p ∈ oddSievePrimes z,(1+shiftedSieveWeight b p)) * ((b:ℝ)/b.totient) := by
  have hfactor : (∏ p ∈ oddSievePrimes z,(p:ℝ)/(p-1))^2 ≤
      (∏ p ∈ oddSievePrimes z,(1+shiftedSieveWeight b p)) *
        (∏ p ∈ oddSievePrimes z,if p ∣ b then (p:ℝ)/(p-1) else 1) := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      exact shiftedSieveWeight_euler_factor b p (mem_oddSievePrimes.mp hp).2.1
        (mem_oddSievePrimes.mp hp).2.2
  have hp : 0 ≤ ∏ p ∈ oddSievePrimes z,(1+shiftedSieveWeight b p) :=
    Finset.prod_nonneg (fun p hp => by have := shiftedSieveWeight_nonneg b hp; linarith)
  have he := mul_le_mul_of_nonneg_left (sieve_exceptional_product_le_totient hb z) hp
  have hl := oddEulerProduct_log_lower z hz
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1≤z by omega))
  nlinarith

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Multiplication of the exact shifted-prime residue counts by the Chinese remainder theorem. -/
noncomputable section
namespace TotientAsymptotic

def shiftedRootCount (d b : ℕ) : ℕ :=
  Nat.card {r : ZMod d // r*((b:ZMod d)*r+1)=0}

lemma shiftedRootCount_eq_card (d b : ℕ) [NeZero d] :
    shiftedRootCount d b = (shiftedSieveRoots d b).card := by
  rw [shiftedRootCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

lemma shiftedRootCount_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) (b : ℕ) :
    shiftedRootCount (m*n) b = shiftedRootCount m b*shiftedRootCount n b := by
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  let e := ZMod.chineseRemainder hcop
  have he (r : ZMod (m*n)) : r*((b:ZMod (m*n))*r+1)=0 ↔
      (e r).1*((b:ZMod m)*(e r).1+1)=0 ∧ (e r).2*((b:ZMod n)*(e r).2+1)=0 := by
    calc
      _ ↔ e (r*((b:ZMod (m*n))*r+1))=0 := e.map_eq_zero_iff.symm
      _ ↔ _ := by
        simp only [map_mul,map_add,map_natCast,map_one,Prod.ext_iff]
        rfl
  let ep : {r : ZMod (m*n) // r*((b:ZMod (m*n))*r+1)=0} ≃
      {r : ZMod m × ZMod n //
        r.1*((b:ZMod m)*r.1+1)=0 ∧ r.2*((b:ZMod n)*r.2+1)=0} :=
    e.toEquiv.subtypeEquiv he
  let ee := ep.trans (Equiv.subtypeProdEquivProd
    (p := fun r : ZMod m => r*((b:ZMod m)*r+1)=0)
    (q := fun r : ZMod n => r*((b:ZMod n)*r+1)=0))
  unfold shiftedRootCount
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Fintype.card_congr ee).trans (Fintype.card_prod _ _)

lemma shiftedRootCount_prime (p b : ℕ) [Fact p.Prime] :
    shiftedRootCount p b = if p ∣ b then 1 else 2 := by
  rw [shiftedRootCount_eq_card,shiftedSieveRoots_card]

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Identifying finite congruence counts with the exact CRT root count. -/
noncomputable section
namespace TotientAsymptotic

lemma shiftedRootCount_eq_count (d b : ℕ) (hd : 0 < d) :
    shiftedRootCount d b = Nat.count (fun q => d ∣ shiftedSievePolynomial b q) d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let e : {q : ℕ // q<d ∧ d ∣ shiftedSievePolynomial b q} ≃
      {r : ZMod d // r*((b:ZMod d)*r+1)=0} := {
    toFun := fun q => ⟨q.val,by
      have hh := (ZMod.natCast_eq_zero_iff (shiftedSievePolynomial b q.val) d).mpr q.property.2
      simpa only [shiftedSievePolynomial,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hh⟩
    invFun := fun r => ⟨r.val.val, ZMod.val_lt r.val,by
      apply (ZMod.natCast_eq_zero_iff (shiftedSievePolynomial b r.val.val) d).mp
      simpa only [shiftedSievePolynomial,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        ZMod.natCast_zmod_val] using r.property⟩
    left_inv := fun q => by
      apply Subtype.ext
      exact ZMod.val_natCast_of_lt q.property.1
    right_inv := fun r => by
      apply Subtype.ext
      exact ZMod.natCast_zmod_val r.val }
  let _ : Fintype {q : ℕ // q<d ∧ d ∣ shiftedSievePolynomial b q} :=
    Nat.CountSet.fintype (fun q => d ∣ shiftedSievePolynomial b q) d
  rw [Nat.count_eq_card_fintype]
  exact (Nat.card_congr e).symm.trans Nat.card_eq_fintype_card

lemma shiftedRootCount_one (b : ℕ) : shiftedRootCount 1 b = 1 := by
  rw [shiftedRootCount_eq_count 1 b (by norm_num),Nat.count_one]
  simp [shiftedSievePolynomial]

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The concrete multiplicative sieve density equals the exact residue proportion. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

lemma shiftedRootCount_prod (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    shiftedRootCount (∏ p ∈ S,p) b = ∏ p ∈ S,shiftedRootCount p b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using shiftedRootCount_one b
  | @insert p S hp ih =>
    have hprime := hS p (Finset.mem_insert_self _ _)
    have hS' : ∀ q ∈ S,q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S,q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply hprime.coprime_iff_not_dvd.mpr
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq hprime (hS' q hq)).mp hd
      exact hp (he ▸ hq)
    rw [Finset.prod_insert hp,shiftedRootCount_mul hprime.ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun q hq => (hS' q hq).ne_zero)) hcop,
      ih hS',Finset.prod_insert hp]

lemma shiftedRootCount_density (b d : ℕ) (hd : Squarefree d) :
    (shiftedRootCount d b:ℝ) = d*shiftedSieveDensity b d := by
  classical
  have hprod : ∏ p ∈ d.primeFactors,p = d := Nat.prod_primeFactors_of_squarefree hd
  have hcount : shiftedRootCount d b = ∏ p ∈ d.primeFactors,if p ∣ b then 1 else 2 := by
    conv_lhs => rw [← hprod]
    rw [shiftedRootCount_prod b d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    apply Finset.prod_congr rfl
    intro p hp
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact shiftedRootCount_prime p b
  have hdensity : shiftedSieveDensity b d =
      ∏ p ∈ d.primeFactors,if p ∣ b then (p:ℝ)⁻¹ else 2/(p:ℝ) :=
    ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero
  calc
    _ = ∏ p ∈ d.primeFactors,if p ∣ b then (1:ℝ) else 2 := by
      rw [hcount,Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p _
      split_ifs <;> simp
    _ = ∏ p ∈ d.primeFactors,(p:ℝ)*(if p ∣ b then (p:ℝ)⁻¹ else 2/(p:ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (p:ℝ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      split_ifs <;> field_simp
    _ = _ := by
      rw [Finset.prod_mul_distrib,hdensity,← Nat.cast_prod,hprod]

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Finite interval errors for the periodic congruence classes in the sieve. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

lemma count_periodic_blocks (d : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n ↔ P (n%d)) (q r : ℕ) :
    Nat.count P (q*d+r) = q*Nat.count P d+Nat.count P r := by
  have hshift (q : ℕ) : (fun k => P (q*d+k)) = P := by
    funext k
    apply propext
    rw [hP (q*d+k)]
    simp only [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    exact (hP k).symm
  have hblocks : Nat.count P (q*d)=q*Nat.count P d := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Nat.count_add,ih]
      simp only [hshift]
      ring
  rw [Nat.count_add,hblocks]
  simp only [hshift]

lemma count_periodic_error (d : ℕ) (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n ↔ P (n%d)) (N : ℕ) :
    |(Nat.count P N:ℝ)-(N:ℝ)/d*(Nat.count P d:ℝ)| ≤ d := by
  have hsplit : N=(N/d)*d+N%d := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N d).symm
  have hc : Nat.count P N=(N/d)*Nat.count P d+Nat.count P (N%d) := by
    conv_lhs => rw [hsplit]
    exact count_periodic_blocks d P hP (N/d) (N%d)
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hr : ((N%d:ℕ):ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have htail : (Nat.count P (N%d):ℝ) ≤ ((N%d:ℕ):ℝ) := by exact_mod_cast Nat.count_le P
  have hmass : (Nat.count P d:ℝ) ≤ d := by exact_mod_cast Nat.count_le P
  have hfrac : ((N%d:ℕ):ℝ)/d*(Nat.count P d:ℝ) ≤ ((N%d:ℕ):ℝ) := by
    calc
      _ ≤ ((N%d:ℕ):ℝ)/d*d := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := div_mul_cancel₀ _ hdR.ne'
  have hid : (Nat.count P N:ℝ)-(N:ℝ)/d*(Nat.count P d:ℝ) =
      (Nat.count P (N%d):ℝ)-((N%d:ℕ):ℝ)/d*(Nat.count P d:ℝ) := by
    rw [hc]
    push_cast
    have hNr : (N:ℝ)=(N/d:ℕ)* (d:ℝ)+(N%d:ℕ) := by exact_mod_cast hsplit
    rw [hNr]
    field_simp
    ring
  rw [hid]
  apply abs_le.mpr
  constructor
  · have hnon : (0:ℝ) ≤ Nat.count P (N%d) := Nat.cast_nonneg _
    linarith
  · have hnon : (0:ℝ) ≤ ((N%d:ℕ):ℝ)/d*(Nat.count P d:ℝ) := by positivity
    linarith

lemma shiftedSievePolynomial_mod (b d q : ℕ) :
    shiftedSievePolynomial b q % d = shiftedSievePolynomial b (q%d) % d := by
  simp [shiftedSievePolynomial,Nat.add_mod,Nat.mul_mod]

lemma shiftedSieve_count_error (b d : ℕ) (hd : 0 < d) (N : ℕ) :
    |(Nat.count (fun q => d ∣ shiftedSievePolynomial b q) N:ℝ)-
      (N:ℝ)/d*(Nat.count (fun q => d ∣ shiftedSievePolynomial b q) d:ℝ)| ≤ d := by
  apply count_periodic_error d hd
  intro q
  simp only [Nat.dvd_iff_mod_eq_zero,shiftedSievePolynomial_mod b d q]
lemma interval_count_discrepancy (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card:ℝ)-(Nat.count P N:ℝ)| ≤ 1 := by
  have hupper : ((Finset.Icc 1 N).filter P).card ≤ Nat.count P N+1 := by
    have hs : (Finset.Icc 1 N).filter P ⊆ (Finset.range (N+1)).filter P := by
      intro n hn
      obtain ⟨hn,hP⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega),hP⟩
    have hh := Finset.card_le_card hs
    rw [← Nat.count_eq_card_filter_range,Nat.count_succ] at hh
    split_ifs at hh <;> omega
  have hlower : Nat.count P N ≤ ((Finset.Icc 1 N).filter P).card+1 := by
    have hs : (Finset.range N).filter P ⊆ insert 0 ((Finset.Icc 1 N).filter P) := by
      intro n hn
      obtain ⟨hn,hP⟩ := Finset.mem_filter.mp hn
      by_cases hz : n=0
      · simp [hz]
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega,by have := Finset.mem_range.mp hn; omega⟩,hP⟩
    have hh := (Finset.card_le_card hs).trans (Finset.card_insert_le 0 _)
    rwa [← Nat.count_eq_card_filter_range] at hh
  have hu : (((Finset.Icc 1 N).filter P).card:ℝ) ≤ (Nat.count P N:ℝ)+1 := by exact_mod_cast hupper
  have hl : (Nat.count P N:ℝ) ≤ (((Finset.Icc 1 N).filter P).card:ℝ)+1 := by exact_mod_cast hlower
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma shiftedSieve_interval_error (b d : ℕ) (hd : 0 < d) (N : ℕ) :
    |(((Finset.Icc 1 N).filter (fun q => d ∣ shiftedSievePolynomial b q)).card:ℝ)-
      (N:ℝ)/d*(Nat.count (fun q => d ∣ shiftedSievePolynomial b q) d:ℝ)| ≤ d+1 := by
  calc
    _ ≤ |(((Finset.Icc 1 N).filter (fun q => d ∣ shiftedSievePolynomial b q)).card:ℝ)-
        (Nat.count (fun q => d ∣ shiftedSievePolynomial b q) N:ℝ)|+
      |(Nat.count (fun q => d ∣ shiftedSievePolynomial b q) N:ℝ)-
        (N:ℝ)/d*(Nat.count (fun q => d ∣ shiftedSievePolynomial b q) d:ℝ)| := abs_sub_le _ _ _
    _ ≤ 1+d := add_le_add (interval_count_discrepancy _ N) (shiftedSieve_count_error b d hd N)
    _ = _ := by ring

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Exact translation of simultaneous shifted primes into the Selberg sieve. -/
noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open BoundingSieve SelbergSieve
namespace TotientAsymptotic

def shiftedPrimePairs (b X z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun q => q.Prime ∧ (b*q+1).Prime ∧ z<q ∧ z<b*q+1)

lemma shiftedPrimePair_coprime {b X z q : ℕ} (hq : q ∈ shiftedPrimePairs b X z) :
    (∏ p ∈ oddSievePrimes z,p).Coprime (shiftedSievePolynomial b q) := by
  obtain ⟨_,hprime,hshift,hzq,hzs⟩ := Finset.mem_filter.mp hq
  apply Nat.coprime_of_dvd
  intro p hp hpd hpv
  have hpz := (mem_oddSievePrimes.mp (mem_oddSievePrimes_of_dvd hp hpd)).1
  change p ∣ q*(b*q+1) at hpv
  rcases hp.dvd_mul.mp hpv with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp hshift).mp hd
    omega

lemma shiftedPrimePairs_le_sifted (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    ((shiftedPrimePairs b X z).card:ℝ) ≤
      siftedSum (s := (shiftedPrimeSieve b X z y hy).toBoundingSieve) := by
  let f := shiftedSievePolynomial b
  have hinj := (shiftedSievePolynomial_strictMono b).injective
  have hsubset : (shiftedPrimePairs b X z).image f ⊆
      ((Finset.Icc 1 X).image f).filter
        (fun n => (∏ p ∈ oddSievePrimes z,p).Coprime n) := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp hq).1,rfl⟩,
      shiftedPrimePair_coprime hq⟩
  have hh := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj] at hh
  have he : siftedSum (s := (shiftedPrimeSieve b X z y hy).toBoundingSieve) =
      (((Finset.Icc 1 X).image f).filter
        (fun n => (∏ p ∈ oddSievePrimes z,p).Coprime n)).card := by
    change (∑ d ∈ (Finset.Icc 1 X).image f,
      if (∏ p ∈ oddSievePrimes z,p).Coprime d then (1:ℝ) else 0) = _
    rw [← Finset.sum_filter]
    simp
  rw [he]
  exact_mod_cast hh

lemma shiftedPrimeSieve_multSum (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) (d : ℕ) :
    multSum (s := (shiftedPrimeSieve b X z y hy).toBoundingSieve) d =
      (((Finset.Icc 1 X).filter (fun q => d ∣ shiftedSievePolynomial b q)).card:ℝ) := by
  simp only [multSum,shiftedPrimeSieve]
  rw [Finset.sum_image]
  · simp only [Finset.sum_boole]
  · exact fun a _ b _ h => (shiftedSievePolynomial_strictMono _).injective h

/-- A genuine sieve bound for the actual prime pairs, with the exact local
remainders still visible for the next arithmetic estimate. -/
theorem shiftedPrimePairs_selberg (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    let s := shiftedPrimeSieve b X z y hy
    ((shiftedPrimePairs b X z).card:ℝ) ≤ X / selbergBoundingSum s +
      ∑ d ∈ (∏ p ∈ oddSievePrimes z,p).divisors,
        if (d:ℝ) ≤ y then (3:ℝ)^ArithmeticFunction.cardDistinctFactors d*
          |rem (s := s.toBoundingSieve) d| else 0 := by
  exact (shiftedPrimePairs_le_sifted b X z y hy).trans
    (selberg_bound_simple (shiftedPrimeSieve b X z y hy))

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! An explicit local discrepancy bound for the actual shifted-prime sieve. -/
noncomputable section
namespace TotientAsymptotic

lemma shiftedPrimeSieve_rem_le (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) {d : ℕ}
    (hd : Squarefree d) :
    |BoundingSieve.rem (s := (shiftedPrimeSieve b X z y hy).toBoundingSieve) d| ≤ d+1 := by
  rw [BoundingSieve.rem,shiftedPrimeSieve_multSum]
  change |(((Finset.Icc 1 X).filter (fun q => d ∣ shiftedSievePolynomial b q)).card:ℝ)-
    shiftedSieveDensity b d*(X:ℝ)| ≤ d+1
  have he : (X:ℝ)/d*(Nat.count (fun q => d ∣ shiftedSievePolynomial b q) d:ℝ) =
      shiftedSieveDensity b d*(X:ℝ) := by
    rw [← shiftedRootCount_eq_count d b (Nat.pos_of_ne_zero hd.ne_zero),shiftedRootCount_density b d hd]
    field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne_zero]
  rw [← he]
  exact shiftedSieve_interval_error b d (Nat.pos_of_ne_zero hd.ne_zero) X

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A polynomial bound for the complete error term of the concrete Selberg sieve. -/
noncomputable section
open scoped BigOperators
open BoundingSieve SelbergSieve
namespace TotientAsymptotic

lemma odd_sieve_divisor_weight {z d : ℕ} (hd : d ∣ ∏ p ∈ oddSievePrimes z,p) :
    (3:ℕ)^ArithmeticFunction.cardDistinctFactors d ≤ d := by
  have hsq := (oddSievePrimes_prod_squarefree z).squarefree_of_dvd hd
  have hlen : ArithmeticFunction.cardDistinctFactors d ≤ d.primeFactorsList.length :=
    d.primeFactorsList.dedup_sublist.length_le
  calc
    _ ≤ 3^d.primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) hlen
    _ ≤ d.primeFactorsList.prod := List.pow_card_le_prod _ 3 (by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactorsList hp
      have hmem := mem_oddSievePrimes_of_dvd hprime ((Nat.dvd_of_mem_primeFactorsList hp).trans hd)
      have hh := mem_oddSievePrimes.mp hmem
      have := hprime.two_le
      omega)
    _ = d := Nat.prod_primeFactorsList hsq.ne_zero

lemma shiftedPrimeSieve_error_sum (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (∑ d ∈ (∏ p ∈ oddSievePrimes z,p).divisors,
      if (d:ℝ) ≤ y then (3:ℝ)^ArithmeticFunction.cardDistinctFactors d*
        |rem (s := (shiftedPrimeSieve b X z y hy).toBoundingSieve) d| else 0) ≤ 2*y^3 := by
  classical
  let P : ℕ := ∏ p ∈ oddSievePrimes z,p
  let T : Finset ℕ := P.divisors.filter (fun d : ℕ => (d:ℝ) ≤ y)
  have hP := oddSievePrimes_prod_squarefree z
  have hT (d : ℕ) (hd : d∈T) : d∣P ∧ 1≤d ∧ (d:ℝ)≤y := by
    obtain ⟨hd,hy⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd,hP0⟩ := Nat.mem_divisors.mp hd
    have h0 : d≠0 := by
      intro h
      subst d
      exact hP0 (zero_dvd_iff.mp hd)
    exact ⟨hd,Nat.one_le_iff_ne_zero.mpr h0,hy⟩
  have hcard : (T.card:ℝ) ≤ y := by
    have hsub : T ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro d hd
      have hh := hT d hd
      exact Finset.mem_Icc.mpr ⟨hh.2.1,Nat.le_floor hh.2.2⟩
    have hh := Finset.card_le_card hsub
    have hc : (T.card:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (by simpa using hh : T.card ≤ ⌊y⌋₊)
    exact hc.trans (Nat.floor_le (by linarith))
  rw [← Finset.sum_filter]
  change (∑ d ∈ T,(3:ℝ)^ArithmeticFunction.cardDistinctFactors d*
      |rem (s := (shiftedPrimeSieve b X z y hy).toBoundingSieve) d|) ≤ _
  calc
    _ ≤ ∑ _d ∈ T,2*y^2 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd,h1,hdy⟩ := hT d hd
      have hweight : (3:ℝ)^ArithmeticFunction.cardDistinctFactors d ≤ d := by
        exact_mod_cast odd_sieve_divisor_weight hd
      have hrem := shiftedPrimeSieve_rem_le b X z y hy (hP.squarefree_of_dvd hd)
      have hdR : (1:ℝ)≤d := by exact_mod_cast h1
      have hh := mul_le_mul hweight hrem (abs_nonneg _) (by positivity : (0:ℝ)≤d)
      nlinarith
    _ = (T.card:ℝ)*(2*y^2) := by simp
    _ ≤ y*(2*y^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- All arithmetic remainders in the two-linear-form sieve are now eliminated. -/
theorem shiftedPrimePairs_bound (b X z : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    ((shiftedPrimePairs b X z).card:ℝ) ≤
      X/selbergBoundingSum (shiftedPrimeSieve b X z y hy)+2*y^3 :=
  (shiftedPrimePairs_selberg b X z y hy).trans
    (add_le_add le_rfl (shiftedPrimeSieve_error_sum b X z y hy))

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A concrete Euler-product moment for the remaining-factor exclusion.
The exponent three is sufficient for the application. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A concrete Rankin moment for the smooth cofactor discarded in extraction. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A finite Euler product controlled by a convergent real power series. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Comparison of the ordinary and convergent prime Euler factors. -/
noncomputable section
namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The concrete Mertens upper bound used by the totient asymptotic. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The reciprocal cost of fixing the canceled primes, from Mertens' input. -/

noncomputable section
open scoped BigOperators

namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A uniform log-log bound for the elementary totient ratio. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! The two-linear-form upper bound with all Selberg quantities eliminated. -/
noncomputable section
open scoped BigOperators
open SelbergSieve
namespace TotientAsymptotic

 theorem shiftedPrimePairs_log_bound {b : ℕ} (hb : 0<b) (X z : ℕ)
    (y : ℝ) (hy : 1<y) (hz : 2≤z)
    (hscale : 8*Real.log 4*(2+Real.log z) ≤ Real.log y) :
    ((shiftedPrimePairs b X z).card:ℝ) ≤
      8*X*((b:ℝ)/b.totient)/(Real.log z)^2+2*y^3 := by
  let s := shiftedPrimeSieve b X z y hy.le
  let P := ∏ p ∈ oddSievePrimes z,(1+shiftedSieveWeight b p)
  let R : ℝ := (b:ℝ)/b.totient
  have hR : 0≤R := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD : 0 < selbergBoundingSum s := selbergBoundingSum_pos s
  have hlog : 0<Real.log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have hP : P/2 ≤ selbergBoundingSum s := shiftedSieveBoundingSum_lower b X z y hy hz hscale
  have hprod : (Real.log z)^2/4 ≤ P*R := shiftedSieveEulerProduct_lower hb z hz
  have hden : (Real.log z)^2 ≤ 8*selbergBoundingSum s*R := by
    have hh := mul_le_mul_of_nonneg_right hP hR
    nlinarith
  have hmain : (X:ℝ)/selbergBoundingSum s ≤ 8*X*R/(Real.log z)^2 := by
    apply (div_le_div_iff₀ hD (sq_pos_of_pos hlog)).mpr
    have hh := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg X : (0:ℝ)≤X)
    nlinarith
  exact (shiftedPrimePairs_bound b X z y hy.le).trans (add_le_add hmain le_rfl)

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Restoring the small primes removed by the sieve cutoff. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic


lemma allShiftedPrimePairs_card_le (b X : ℕ) : (allShiftedPrimePairs b X).card ≤ X := by
  have h := Finset.card_le_card (Finset.filter_subset
    (fun q => q.Prime ∧ (b*q+1).Prime) (Finset.Icc 1 X))
  simpa [allShiftedPrimePairs] using h

lemma allShiftedPrimePairs_cutoff {b : ℕ} (hb : 0<b) (X z : ℕ) :
    (allShiftedPrimePairs b X).card ≤ (shiftedPrimePairs b X z).card+z := by
  classical
  have hsub : allShiftedPrimePairs b X ⊆ shiftedPrimePairs b X z ∪ Finset.Icc 1 z := by
    intro q hq
    obtain ⟨hqX,hqp,hbq⟩ := Finset.mem_filter.mp hq
    by_cases hqz : q≤z
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqX).1,hqz⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hqX,hqp,hbq,by omega,?_⟩
      have hq : q≤b*q := by simpa using Nat.mul_le_mul_right q hb
      omega
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa using h

lemma totient_ratio_one_le {b : ℕ} (hb : 0<b) : (1:ℝ)≤(b:ℝ)/b.totient := by
  have hφ : (0:ℝ)<b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  apply (le_div_iff₀ hφ).mpr
  simpa using (show (b.totient:ℝ)≤b by exact_mod_cast Nat.totient_le b)

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! Explicit small-power cutoffs for the two-linear-form sieve. -/
noncomputable section
namespace TotientAsymptotic

def shiftedPrimeCutoff (L : ℝ) : ℕ := ⌊Real.exp (L/(128*Real.log 4))⌋₊

lemma shiftedPrimeCutoff_bounds {L : ℝ} (hL : 512*Real.log 4 ≤ L) :
    2 ≤ shiftedPrimeCutoff L ∧
    L/(256*Real.log 4) ≤ Real.log (shiftedPrimeCutoff L) ∧
    Real.log (shiftedPrimeCutoff L) ≤ L/(128*Real.log 4) ∧
    (shiftedPrimeCutoff L:ℝ) ≤ Real.exp (3*L/4) := by
  have hc : 1 ≤ Real.log 4 := by
    have h := Real.log_two_gt_d9
    have he : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    linarith
  have hL0 : 0<L := by nlinarith
  have hd : 0<128*Real.log 4 := by positivity
  have hu : 4 ≤ L/(128*Real.log 4) := (le_div_iff₀ hd).mpr (by nlinarith)
  have he2 : (2:ℝ) ≤ Real.exp (L/(128*Real.log 4)) := by
    have hh := Real.add_one_le_exp (L/(128*Real.log 4))
    linarith
  have hz : 2 ≤ shiftedPrimeCutoff L := (Nat.le_floor_iff (by positivity)).mpr he2
  have hz0 : (0:ℝ) < shiftedPrimeCutoff L := by exact_mod_cast (show 0 < shiftedPrimeCutoff L by omega)
  have hfloor := Nat.sub_one_lt_floor (Real.exp (L/(128*Real.log 4)))
  have hhalf : Real.exp (L/(128*Real.log 4))/2 ≤ (shiftedPrimeCutoff L:ℝ) := by
    dsimp [shiftedPrimeCutoff]
    linarith
  have hlower := Real.log_le_log (by positivity) hhalf
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hlower
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    exact this
  have hfrac : L/(256*Real.log 4) = (L/(128*Real.log 4))/2 := by ring
  refine ⟨hz,?_,?_,?_⟩
  · rw [hfrac]
    linarith
  · have hh := Real.log_le_log hz0 (Nat.floor_le (Real.exp_pos _).le)
    simpa only [Real.log_exp] using hh
  · apply (Nat.floor_le (Real.exp_pos _).le).trans
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hd).mpr
    nlinarith

lemma shiftedPrimeCutoff_scale {L : ℝ} (hL : 512*Real.log 4 ≤ L) :
    8*Real.log 4*(2+Real.log (shiftedPrimeCutoff L)) ≤
      Real.log (Real.exp (L/4)) := by
  have hc : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hh := (shiftedPrimeCutoff_bounds hL).2.2.1
  have hm := mul_le_mul_of_nonneg_left hh (show 0≤8*Real.log 4 by positivity)
  have he : 8*Real.log 4*(L/(128*Real.log 4))=L/16 := by field_simp <;> ring
  rw [he] at hm
  rw [Real.log_exp]
  nlinarith

lemma shiftedPrimeCutoff_error {L : ℝ} (hL : 512*Real.log 4 ≤ L) :
    (shiftedPrimeCutoff L:ℝ)+2*(Real.exp (L/4))^3 ≤
      96*Real.exp L/L^2 := by
  have hc : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hL0 : 0<L := by nlinarith
  have he : (Real.exp (L/4))^3 = Real.exp (3*L/4) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0≤L/4)
  have hsmall : L^2 ≤ 32*Real.exp (L/4) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (3*L/4)).le
  have hsum : Real.exp (L/4)*Real.exp (3*L/4)=Real.exp L := by
    rw [← Real.exp_add]; congr 1; ring
  have hbound : 3*Real.exp (3*L/4) ≤ 96*Real.exp L/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL0)).mpr
    rw [mul_assoc,hsum] at hm
    nlinarith
  rw [he]
  exact (by linarith [(shiftedPrimeCutoff_bounds hL).2.2.2] :
    (shiftedPrimeCutoff L:ℝ)+2*Real.exp (3*L/4) ≤ 3*Real.exp (3*L/4)).trans hbound

end TotientAsymptotic

end

end OAI
end
end

section
section
namespace OAI

/-! A uniform elementary upper-bound sieve for q and bq+1. -/
noncomputable section
open scoped BigOperators
namespace TotientAsymptotic

lemma allShiftedPrimePairs_large_bound {b X : ℕ} (hb : 0<b)
    (hX : 512*Real.log 4 ≤ Real.log X) :
    ((allShiftedPrimePairs b X).card:ℝ) ≤
      (8*(256*Real.log 4)^2+96)*X*((b:ℝ)/b.totient)/(Real.log X)^2 := by
  let L := Real.log (X:ℝ)
  let d := 256*Real.log (4:ℝ)
  let R : ℝ := (b:ℝ)/b.totient
  have hc : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hd : 0<d := by dsimp [d] <;> positivity
  have hL : 0<L := by dsimp [L] <;> nlinarith
  have hX0 : (0:ℝ)<X := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL)
  have hR : 1≤R := totient_ratio_one_le hb
  have hz := shiftedPrimeCutoff_bounds hX
  have hy : 1<Real.exp (L/4) := Real.one_lt_exp_iff.mpr (by positivity)
  have hp := shiftedPrimePairs_log_bound hb X (shiftedPrimeCutoff L)
    (Real.exp (L/4)) hy hz.1 (shiftedPrimeCutoff_scale hX)
  have hcard : ((allShiftedPrimePairs b X).card:ℝ) ≤
      (shiftedPrimePairs b X (shiftedPrimeCutoff L)).card+shiftedPrimeCutoff L := by
    exact_mod_cast allShiftedPrimePairs_cutoff hb X (shiftedPrimeCutoff L)
  have hmain : 8*X*R/(Real.log (shiftedPrimeCutoff L))^2 ≤ 8*d^2*X*R/L^2 := by
    calc
      _ ≤ 8*X*R/(L/d)^2 := div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) hz.2.1 2)
      _ = _ := by field_simp
  have herr := shiftedPrimeCutoff_error hX
  rw [Real.exp_log hX0] at herr
  have herr' : 96*(X:ℝ)/L^2 ≤ 96*X*R/L^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  calc
    ((allShiftedPrimePairs b X).card:ℝ) ≤
        8*X*R/(Real.log (shiftedPrimeCutoff L))^2+
          (shiftedPrimeCutoff L+2*(Real.exp (L/4))^3) := by linarith
    _ ≤ 8*d^2*X*R/L^2+96*X*R/L^2 := add_le_add hmain (herr.trans herr')
    _ = _ := by dsimp [L,d,R] <;> ring

/-- Uniform in the positive coefficient b; no analytic input is assumed. -/
theorem uniform_prime_pair_bound_oai : ∃ C : ℝ, 0<C ∧ ∀ b : ℕ, 0<b →
    ∀ X : ℕ, 2≤X → ((allShiftedPrimePairs b X).card:ℝ) ≤
      C*X*((b:ℝ)/b.totient)/(Real.log X)^2 := by
  let K := 512*Real.log (4:ℝ)
  let A := 8*(256*Real.log (4:ℝ))^2+96
  have hA : 0<A := by dsimp [A] <;> positivity
  have hK : 0<K := by dsimp [K] <;> positivity
  refine ⟨A+K^2,by positivity,?_⟩
  intro b hb X hX
  have hL : 0<Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hR : 1≤(b:ℝ)/b.totient := totient_ratio_one_le hb
  by_cases hlarge : K≤Real.log X
  · apply (allShiftedPrimePairs_large_bound hb hlarge).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hpos : 0≤(X:ℝ)*((b:ℝ)/b.totient) := by positivity
    nlinarith [mul_nonneg (sq_nonneg K) hpos]
  · have hcard : ((allShiftedPrimePairs b X).card:ℝ)≤X := by
      exact_mod_cast allShiftedPrimePairs_card_le b X
    apply hcard.trans
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    have hsq : (Real.log X)^2≤K^2 := pow_le_pow_left₀ hL.le (le_of_not_ge hlarge) 2
    have h1 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg X : (0:ℝ)≤X)
    have h2 := mul_le_mul_of_nonneg_left hR (show 0≤(A+K^2)*X by positivity)
    nlinarith [mul_nonneg hA.le (Nat.cast_nonneg X : (0:ℝ)≤X)]

end TotientAsymptotic

end

end OAI
end
end

theorem solution : type_of% @OAI.TotientAsymptotic.uniform_prime_pair_bound_oai := @OAI.TotientAsymptotic.uniform_prime_pair_bound_oai
