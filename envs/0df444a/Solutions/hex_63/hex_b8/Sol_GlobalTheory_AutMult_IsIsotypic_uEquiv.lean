-- Prove2me | solution 1 for GlobalTheory.AutMult.IsIsotypic.uEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:21:25.597702+00:00
-- url     : https://prove2.me/submissions/38d912d8-6178-40bf-a5f4-226b38a75d91

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Theorems.hex_42.hex_b0.Thm_GlobalTheory_AutMult_isoPart_le
import Theorems.hex_5d.hex_20.Thm_GlobalTheory_AutMult_IsIsotypic_homIn_ne_bot
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_AutMult_inner_eq_zero_of_not_uEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.AutMult
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
variable [TopologicalSpace G]
variable [CompleteSpace K]
namespace GlobalTheory.AutMult
namespace IsIsotypic
theorem _root_.solution [Nontrivial K] (hπ : IsIrrUnitary π) (hπ' : IsIrrUnitary π') (hρ : IsUnitaryRep ρ)
    (h : IsIsotypic π ρ) (h' : IsIsotypic π' ρ) : UEquiv π π' := by
  by_contra hn
  refine h'.homIn_ne_bot (eq_bot_iff.2 fun S hS => ContinuousLinearMap.ext fun y => ?_)
  have : isoPart π ρ ⊤ ≤ (ℂ ∙ S y)ᗮ := isoPart_le (Submodule.isClosed_orthogonal _) fun T hT x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_eq_zero_of_not_uEquiv hπ hπ' hρ hn hT hS x y)
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this (h.ge Submodule.mem_top)))
end IsIsotypic
end GlobalTheory.AutMult
