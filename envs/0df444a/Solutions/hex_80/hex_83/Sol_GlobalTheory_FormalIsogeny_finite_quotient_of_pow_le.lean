-- Prove2me | solution 1 for GlobalTheory.FormalIsogeny.finite_quotient_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:02:08.936894+00:00
-- url     : https://prove2.me/submissions/afc9191f-33a5-4ae3-8284-5870f147c670

import Mathlib
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_c6.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_FourierCoeffIntSt
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_3b.hex_7b.Thm_GlobalTheory_germIdeal_eq_span
import Theorems.hex_e8.hex_56.Thm_GlobalTheory_mem_germIdeal_pow_iff_le_order
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries
open GlobalTheory GlobalTheory.FormalIsogeny
variable {R : Type*} [CommRing R] {σ τ : Type*} [Finite σ]
namespace GlobalTheory.FormalIsogeny
theorem _root_.solution {J : Ideal (MvPowerSeries σ R)} {N : ℕ}
    (h : Ideal.span (Set.range X) ^ N ≤ J) : Module.Finite R (MvPowerSeries σ R ⧸ J) := by
  refine Module.Finite.of_surjective (((Ideal.Quotient.mkₐ R J).comp
    (MvPolynomial.coeToMvPowerSeries.algHom R)).toLinearMap ∘ₗ
      (MvPolynomial.restrictTotalDegree σ R N).subtype) fun y => ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨⟨truncTotal (N + 1) g, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    (Nat.le_of_lt_succ (totalDegree_truncTotal_lt _ N.succ_ne_zero))⟩, ?_⟩
  refine Ideal.Quotient.eq.2 (h ?_)
  rw [← germIdeal_eq_span, mem_germIdeal_pow_iff_le_order]
  refine nat_le_order fun d hd => ?_
  simp [coeff_truncTotal _ (Nat.lt_succ_of_lt hd)]
end GlobalTheory.FormalIsogeny
