-- Prove2me | solution 1 for OAI.CartierSections.isCompact_closedChartFieldRetraction_cone
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:22:41.210837+00:00
-- url     : https://prove2.me/submissions/3e9e295f-2d53-449e-9936-6f6d484ca8c8

import Definitions.hex_2b.hex_56.Def_OAICartierChart

set_option linter.all false

namespace OAI

noncomputable section
open scoped BigOperators NNReal ENNReal

namespace CartierSections.FormalMonomial
variable {σ k : Type*} [Fintype σ] [CommRing k]

/-- A single finite subset of the support computes all nonnegative weighted
orders, including all faces. The exponents do not depend on the weights. -/
lemma exists_finite_formula (f : MvPowerSeries σ k) :
    ∃ T : Finset (σ →₀ ℕ), ∀ w : σ → NNReal,
      value w f = T.inf (fun d => (Finsupp.weight w d : ENNReal)) := by
  obtain ⟨T, hTS, hT⟩ := finite_dominated_generators {d | MvPowerSeries.coeff d f ≠ 0}
  refine ⟨T, fun w => le_antisymm ?_ ?_⟩
  · exact Finset.le_inf_iff.mpr fun d hd => value_le_weight w (hTS hd)
  · apply (le_value_iff w).mpr
    intro d hd
    obtain ⟨e, he, hed⟩ := hT d hd
    exact (Finset.inf_le he).trans (ENNReal.coe_le_coe.mpr (weight_mono w hed))

omit [Fintype σ] in
lemma continuous_weight (d : σ →₀ ℕ) :
    Continuous (fun w : σ → NNReal => Finsupp.weight w d) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  fun_prop

/-- Formal monomial evaluation is continuous on the closed cone of nonnegative weights. -/
lemma continuous_value (f : MvPowerSeries σ k) :
    Continuous (fun w : σ → NNReal => value w f) := by
  obtain ⟨T, hT⟩ := exists_finite_formula f
  simp_rw [hT]
  exact Continuous.finset_inf_apply fun d _ => ENNReal.continuous_coe.comp (continuous_weight d)

end CartierSections.FormalMonomial

namespace CartierSections
variable {σ k A : Type*} [Fintype σ] [Field k] [CommRing A] [Algebra k A]

lemma continuous_monomial_evaluation (θ : A →ₐ[k] MvPowerSeries σ k) (f : A) :
    Continuous (fun w : σ → NNReal => expansionValuation θ w f) :=
  FormalMonomial.continuous_value (θ f)

lemma isClosed_normalizedWeights (a : σ → NNReal) :
    IsClosed (normalizedWeights a) := by
  change IsClosed {w : σ → NNReal | ∑ i, a i * w i = 1}
  exact isClosed_eq (by fun_prop) continuous_const

lemma isCompact_normalizedWeights (a : σ → NNReal) (ha : ∀ i, 0 < a i) :
    IsCompact (normalizedWeights a) := by
  refine (isCompact_Icc (a := (0 : σ → NNReal)) (b := fun i => (a i)⁻¹)).of_isClosed_subset
    (isClosed_normalizedWeights a) ?_
  intro w hw
  refine ⟨fun i => bot_le, fun i => ?_⟩
  have h : a i * w i ≤ 1 := calc
    a i * w i ≤ ∑ j, a j * w j := Finset.single_le_sum (f := fun j => a j * w j) (fun j _ => bot_le) (Finset.mem_univ i)
    _ = 1 := hw
  have hd : w i ≤ (1 : NNReal) / a i := (le_div_iff₀ (ha i)).mpr (by
    simpa only [mul_comm] using h)
  simpa only [one_div] using hd

end CartierSections

namespace CartierSections
section FractionField
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

lemma fractionValuation_ratio (v : AddValuation A ENNReal)
    (hv : ∀ a ≠ 0, v a ≠ ⊤) (a b : A) :
    fractionValuation (K := K) v hv (algebraMap A K a / algebraMap A K b) =
      nonnegToExtendedReal (v a) - nonnegToExtendedReal (v b) := by
  rw [AddValuation.map_div, fractionValuation_algebraMap, fractionValuation_algebraMap]

end FractionField
end CartierSections

namespace CartierSections

lemma nonnegToExtendedReal_eq_coe_toReal {x : ENNReal} (hx : x ≠ ⊤) :
    nonnegToExtendedReal x = (x.toReal : WithTop ℝ) := by
  lift x to NNReal using hx with x
  rfl

section FractionFieldTopology
variable {T A K : Type*} [TopologicalSpace T] [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- A continuous family of finite local-ring valuations extends continuously
in the pointwise topology to the actual fraction field. The value at zero is
infinity; for a nonzero fraction this is the difference of two finite real
continuous functions. In particular, we do not apply continuity of subtraction
at infinity minus infinity. -/
lemma continuous_fractionValuation_apply
    (v : T → AddValuation A ENNReal)
    (hv : ∀ t a, a ≠ 0 → v t a ≠ ⊤)
    (hc : ∀ a, Continuous (fun t => v t a)) (x : K) :
    Continuous (fun t => fractionValuation (v t) (hv t) x) := by
  by_cases hx : x = 0
  · subst x
    simpa only [AddValuation.map_zero] using
      (continuous_const : Continuous (fun _ : T => (⊤ : WithTop ℝ)))
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A x
  have ha : a ≠ 0 := by
    intro haz
    apply hx
    rw [← hab, haz, map_zero, zero_div]
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hc' (a : A) (ha : a ≠ 0) : Continuous (fun t => (v t a).toReal) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (ENNReal.continuousAt_toReal (hv t a ha)).comp
      (f := fun t => v t a) (hc a).continuousAt
  have heq : (fun t => fractionValuation (v t) (hv t) x) =
      (fun t => (((v t a).toReal - (v t b).toReal : ℝ) : WithTop ℝ)) := by
    funext t
    rw [← hab, fractionValuation_ratio,
      nonnegToExtendedReal_eq_coe_toReal (hv t a ha),
      nonnegToExtendedReal_eq_coe_toReal (hv t b hb')]
    rfl
  rw [heq]
  exact WithTop.continuous_coe.comp ((hc' a ha).sub (hc' b hb'))

lemma continuous_fractionValuation_evaluations
    (v : T → AddValuation A ENNReal)
    (hv : ∀ t a, a ≠ 0 → v t a ≠ ⊤)
    (hc : ∀ a, Continuous (fun t => v t a)) :
    Continuous (fun t => fun x : K => fractionValuation (v t) (hv t) x) :=
  continuous_pi (continuous_fractionValuation_apply v hv hc)

end FractionFieldTopology

section ExpandedFractionField
variable {σ k A K : Type*} [Fintype σ] [Field k] [CommRing A] [IsDomain A]
  [Algebra k A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- A genuine monomial valuation on a fraction field, constructed from an
injective formal-coordinate expansion of its local ring. -/
noncomputable def expandedFractionValuation
    (θ : A →ₐ[k] MvPowerSeries σ k) (hθ : Function.Injective θ)
    (w : σ → NNReal) : AddValuation K (WithTop ℝ) :=
  fractionValuation (expansionValuation θ w)
    (fun _ hf => (expansionValuation_finite θ hθ w hf).ne)

@[simp] lemma expandedFractionValuation_regular
    (θ : A →ₐ[k] MvPowerSeries σ k) (hθ : Function.Injective θ)
    (w : σ → NNReal) (a : A) :
    expandedFractionValuation (K := K) θ hθ w (algebraMap A K a) =
      nonnegToExtendedReal (expansionValuation θ w a) :=
  fractionValuation_algebraMap _ _ _

lemma continuous_expandedFractionValuation_evaluations
    (θ : A →ₐ[k] MvPowerSeries σ k) (hθ : Function.Injective θ) :
    Continuous (fun w : σ → NNReal => fun x : K =>
      expandedFractionValuation θ hθ w x) :=
  continuous_fractionValuation_evaluations (expansionValuation θ)
    (fun w _ hf => (expansionValuation_finite θ hθ w hf).ne)
    (continuous_monomial_evaluation θ)

end ExpandedFractionField
end CartierSections

namespace CartierSections
section ClosedChartFieldTopology
universe u
attribute [local instance] OAI.CartierSections.polynomialOrigin_isMaximal_topology

variable {σ k R A K : Type u} [Fintype σ] [Field k] [IsAlgClosed k]
  [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
  [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)] [Algebra.FormallyUnramified R A]
  [Algebra.EssFiniteType R A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

lemma continuous_closedChartFieldRetraction_evaluations :
    Continuous (fun w : σ → NNReal => fun x : K =>
      closedChartFieldRetraction (σ := σ) (k := k) (R := R) (A := A) w x) :=
  continuous_expandedFractionValuation_evaluations
    (closedChartExpansion (σ := σ) (k := k) (R := R) (A := A))
    (closedChartExpansion_injective (σ := σ) (k := k) (R := R) (A := A))

end ClosedChartFieldTopology
end CartierSections

end

end OAI

open OAI OAI.CartierSections
open scoped BigOperators NNReal ENNReal

universe u
attribute [local instance] OAI.CartierSections.polynomialOrigin_isMaximal_topology

variable {σ k R A K : Type u} [Fintype σ] [Field k] [IsAlgClosed k]
  [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
  [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)] [Algebra.FormallyUnramified R A]
  [Algebra.EssFiniteType R A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

theorem solution
    (a : σ → NNReal) (ha : ∀ i, 0 < a i) :
    IsCompact ((fun w : σ → NNReal => fun x : K =>
      closedChartFieldRetraction (σ := σ) (k := k) (R := R) (A := A) w x) ''
      normalizedWeights a) :=
  (isCompact_normalizedWeights a ha).image
    (continuous_closedChartFieldRetraction_evaluations
      (σ := σ) (k := k) (R := R) (A := A) (K := K))

