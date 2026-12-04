-- Prove2me | solution 1 for GlobalTheory.AutMult.multIn_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:11:59.543854+00:00
-- url     : https://prove2.me/submissions/e1e0cf40-9ec3-44d4-900a-c8733b0ebe2d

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
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
omit [CompleteSpace K]
namespace GlobalTheory.AutMult
theorem _root_.solution (hπ : IsIrrUnitary π) : multIn π π ⊤ = 1 := by
  have := hπ.complete
  have := hπ.irred.1
  have h1 : ContinuousLinearMap.id ℂ H ∈ homIn π π ⊤ := mem_homIn_top.2 fun _ _ => rfl
  have : homIn π π ⊤ = ℂ ∙ ContinuousLinearMap.id ℂ H := by
    refine le_antisymm (fun T hT => Submodule.mem_span_singleton.2 ⟨be T (.id ℂ H), ContinuousLinearMap.ext fun x =>
      ext_inner_left ℂ fun y => ?_⟩) ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
    exact (inner_smul_right _ _ _).trans (inner_eq_be hπ hπ.unitary hT h1 x y).symm
  rw [multIn, this, ← Module.finrank_eq_rank, finrank_span_singleton (show ContinuousLinearMap.id ℂ H ≠ 0 from one_ne_zero),
    Nat.cast_one]
end GlobalTheory.AutMult
