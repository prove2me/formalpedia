-- Prove2me | solution 1 for CVQKD.Discrete.raisedGrade_in
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:57.85289+00:00
-- url     : https://prove2.me/submissions/3c3e753f-3427-4109-b326-0d57c0ac0483

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Theorems.hex_84.hex_1a.Thm_CVQKD_Discrete_gradePoly_vector

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable {M : Type*}

private theorem photon_product (q : ℕ) (P : ℕ → Prop) (x : Space M) :
    photons M (· = q) (photons M P x) = if P q then photons M (· = q) x else 0 := by
  apply lp.ext
  funext d
  by_cases hd : d.degree = q
  · by_cases hp : P q <;> simp [photons,occupationProjection_apply,hd,hp]
  · split <;> simp [photons,occupationProjection_apply,hd]
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {M : Type*}

theorem solution (n q : ℕ) (P : ℕ → Prop) (x : Space (ABModes n)) :
    raisedGrade n q (photons (ABModes n) P x) = if P q then raisedGrade n q x else 0 := by
  have he : gradePoly q (photons (ABModes n) P x) = if P q then gradePoly q x else 0 := by
    apply polynomialVector_injective
    rw [gradePoly_vector,photon_product]
    split <;> simp [gradePoly_vector]
  rw [raisedGrade_apply,he]
  split <;> simp [raisedGrade_apply]
