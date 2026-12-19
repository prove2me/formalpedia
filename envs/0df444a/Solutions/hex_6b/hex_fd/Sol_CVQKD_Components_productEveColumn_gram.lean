-- Prove2me | solution 1 for CVQKD.Components.productEveColumn_gram
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:35.297037+00:00
-- url     : https://prove2.me/submissions/170845c4-4900-44b1-a2fa-4299a01438fb

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J : Type*} [Countable J]
open scoped CVQKD.Components.LocalInst_CVQKD_Components_FiniteColumnProducts
omit [Countable J]

theorem solution (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (p : Fin n → J → ℝ)
    (hg : ∀ i j k, inner ℂ (v i j) (v i k) = if j = k then (p i j : ℂ) else 0)
    (j k : Fin n → J) :
    inner ℂ (productEveColumn n v j) (productEveColumn n v k) =
      if j = k then ((∏ i, p i (j i) : ℝ) : ℂ) else 0 := by
  classical
  rw [productEveColumn, productEveColumn, copyProduct_inner]
  simp only [hg]
  by_cases hj : j = k
  · subst k
    simp
  · rw [if_neg hj]
    have hne : ¬ ∀ i, j i = k i := fun h => hj (funext h)
    obtain ⟨i,hi⟩ := not_forall.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
