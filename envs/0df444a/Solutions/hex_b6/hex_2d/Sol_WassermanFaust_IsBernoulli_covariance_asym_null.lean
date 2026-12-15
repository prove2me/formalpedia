-- Prove2me | solution 1 for WassermanFaust.IsBernoulli.covariance_asym_null
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:13:14.553437+00:00
-- url     : https://prove2.me/submissions/d2838e85-4c73-49a6-b5e8-b8a8a48c42e5

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass
import Theorems.hex_5a.hex_ec.Thm_WassermanFaust_covariance_H_of_indep
import Theorems.hex_51.hex_df.Thm_WassermanFaust_subgraphClass_pair
import Theorems.hex_56.hex_81.Thm_WassermanFaust_IsBernoulli_prob_dyad
import Theorems.hex_b1.hex_ee.Thm_WassermanFaust_IsBernoulli_P2_eq

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem dyadAsym_ne_dyadNull : dyadAsym ≠ dyadNull := by decide

variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

end HollandLeinhardt
end

section
open Finset MeasureTheory ProbabilityTheory HollandLeinhardt

namespace WassermanFaust

section Homogeneous

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

end Homogeneous

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma dyadProb_asym (p : ℝ) : dyadProb p dyadAsym = 2 * p * (1 - p) := by
  rw [dyadProb, show ({x | dyadOf x.1 x.2 = dyadAsym} : Finset (Bool × Bool)) =
    {(true, false), (false, true)} by decide]
  rw [sum_pair (by decide)]; simp; ring

lemma dyadProb_null (p : ℝ) : dyadProb p dyadNull = (1 - p) ^ 2 := by
  rw [dyadProb, show ({x | dyadOf x.1 x.2 = dyadNull} : Finset (Bool × Bool)) =
    {(false, false)} by decide]
  simp [sq]

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

/-- Every `2`-subset is a pair `{a, b}` with `a ≠ b`. -/
lemma exists_pair {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2) :
    ∃ a b, a ≠ b ∧ K = {a, b} :=
  card_eq_two.mp (mem_powersetCard.mp hK).2

lemma IsBernoulli.P_eq (hX : IsBernoulli μ X p) {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2)
    (u : IsoClass 2) : P μ (subgraphClass 2 X) K u = dyadProb p u := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair hK
  simp only [P, subgraphClass_pair X _ hab]
  exact hX.prob_dyad hab u

omit [IsProbabilityMeasure μ] in
lemma IsBernoulli.measurableSet (hX : IsBernoulli μ X p) (K : Finset (Fin g)) (u : IsoClass 2) :
    MeasurableSet {ω | subgraphClass 2 X ω K = u} :=
  measurableSet_subgraphClass hX.measurable K u

/-- `Cov(H_u, H_v) = -C(g,2) P(u) P(v)` for different dyad types: the census is multinomial. -/
theorem IsBernoulli.covariance (hX : IsBernoulli μ X p) {u v : IsoClass 2} (huv : u ≠ v) :
    cov[H 2 (subgraphClass 2 X) u, H 2 (subgraphClass 2 X) v; μ] =
      -(g.choose 2 * (dyadProb p u * dyadProb p v)) := by
  rw [covariance_H_of_indep μ 2 _ hX.measurableSet (dyadProb p) (fun K hK u => hX.P_eq hK u)
    (fun K hK L hL hKL u v => hX.P2_eq hK hL hKL u v) huv, Fintype.card_fin]

end WassermanFaust
end

open Finset MeasureTheory ProbabilityTheory HollandLeinhardt
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}
theorem solution (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadAsym, H 2 (subgraphClass 2 X) dyadNull; μ] =
      -(g.choose 2 * (2 * p * (1 - p) * (1 - p) ^ 2)) := by
  rw [hX.covariance dyadAsym_ne_dyadNull, dyadProb_asym, dyadProb_null]
