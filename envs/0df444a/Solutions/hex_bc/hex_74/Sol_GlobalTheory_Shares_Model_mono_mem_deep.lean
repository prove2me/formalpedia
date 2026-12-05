-- Prove2me | solution 1 for GlobalTheory.Shares.Model.mono_mem_deep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:08.883697+00:00
-- url     : https://prove2.me/submissions/c710e280-6e77-4d15-ad86-068f18812861

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_9b.hex_33.Thm_GlobalTheory_Shares_Model_degree_eq
import Theorems.hex_1b.hex_86.Thm_GlobalTheory_Shares_Model_exists_le_sum
import Theorems.hex_5a.hex_38.Thm_GlobalTheory_Shares_Model_mon_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} (R : Rdg X)
  (φ : MvPolynomial (Fin (WeightFamilies.dimY D j + 1)) ℂ →ₐ[ℂ] (R.Y → ℂ))
  (hsp : ∀ u : WeightFamilies.Wt D j, R.sp u Set.univ = (homogeneousSubmodule _ ℂ (u.n / 2)).map φ.toLinearMap)
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
  (hs : ∀ i, R.s w t i = φ (MvPolynomial.X i))
include hs hsp
theorem solution (u : WeightFamilies.Wt D j) (a : ℕ) (β : Fin (WeightFamilies.dimY D j + 1) →₀ ℕ) (c : ℂ)
    (hd : β.degree = u.n / 2 + a) (ha : a ≤ tl β) : φ (monomial β c) ∈ R.deep w t u a := by
  obtain ⟨α, h1, h2⟩ := exists_le_sum (fun i => β i.succ) a ha
  have hle : ex 0 α ≤ β := fun i => Fin.cases (by simp) (fun i => by simpa using h1 i) i
  have hdeg : (ex 0 α).degree = a := by rw [degree_eq]; simpa [tl] using h2
  have hsum : ex 0 α + (β - ex 0 α) = β := add_tsub_cancel_of_le hle
  refine Submodule.subset_span ⟨α, φ (monomial (β - ex 0 α) c), h2, ?_, ?_⟩
  · rw [hsp]
    refine ⟨_, isHomogeneous_monomial c ?_, rfl⟩
    have := congrArg Finsupp.degree hsum
    rw [map_add] at this
    omega
  · have := mon_eq R φ w t hs α 0
    rw [pow_zero, mul_one] at this
    rw [this, ← map_mul, monomial_mul, hsum, one_mul]
