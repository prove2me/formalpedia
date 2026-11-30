-- Prove2me | solution 1 for GlobalTheory.FixedPrimeNorm.fixed_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:57:13.025264+00:00
-- url     : https://prove2.me/submissions/eb0f53a0-2b47-41c2-8343-f36826d3819f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_02.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTwoPlacesOverOfIsSquareLocal
import Definitions.hex_1f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddOrderAtEvenElsewhere
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Definitions.hex_b0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNorm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.FixedPrimeNorm
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory.QNorm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {δ : F} {θ : E} {σ : E ≃ₐ[F] E}
namespace GlobalTheory.FixedPrimeNorm
theorem _root_.solution (hq : IsQuad δ θ σ) (x : E) (hx : σ x = x) : ∃ a : F, algebraMap F E a = x := by
  obtain ⟨a, b, rfl⟩ := hq.span x
  have hθ : θ ≠ 0 := by
    rintro rfl
    have := hq.sq
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at this
    exact hq.nonsq (this ▸ IsSquare.zero)
  rw [map_add, map_mul, σ.commutes, σ.commutes, hq.conj] at hx
  have : algebraMap F E b * θ = 0 := by linear_combination (-1 / 2 : E) * hx
  exact ⟨a, by rw [this, add_zero]⟩
end GlobalTheory.FixedPrimeNorm
