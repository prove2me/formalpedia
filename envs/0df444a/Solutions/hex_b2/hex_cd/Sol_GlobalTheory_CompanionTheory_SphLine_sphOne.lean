-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphLine.sphOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:10:01.527988+00:00
-- url     : https://prove2.me/submissions/07d24bb6-797c-42de-b7e1-3f722f4d5242

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CommutativeHeckeActsByScalarOnFixedVectors
import Definitions.hex_3f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CayleyRuleOfBiInvariantVacuumCoefficient
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_ed.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CommensuratedOfIsOpenIsCompact
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Theorems.hex_57.hex_54.Thm_GlobalTheory_CompanionTheory_SphLine_finrank_fixed_eq_one
import Theorems.hex_e5.hex_70.Thm_GlobalTheory_CompanionTheory_SphLine_isOpen_KL
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_CompanionTheory_SphLine_isCompact_KL
import Theorems.hex_57.hex_63.Thm_GlobalTheory_CompanionTheory_SphLine_conv_comm_split
import Theorems.hex_af.hex_fe.Thm_GlobalTheory_CompanionTheory_SphLine_conv_comm_inert
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_1d.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_commensurated_of_isOpen_isCompact
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.PRep
open PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphLine
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.SphLine
theorem _root_.solution : SphOne := by
  intro E _ _ _ hU n w σ hne hfd
  have hcomm : ∀ f₁ ∈ Hecke ℂ (KL n w), ∀ f₂ ∈ Hecke ℂ (KL n w),
      conv (KL n w) f₁ f₂ = conv (KL n w) f₂ f₁ := fun f₁ h₁ f₂ h₂ => by
    by_cases hw : IsSplitAt w
    · exact conv_comm_split hw f₁ f₂ h₁.1 h₂.1
    · exact conv_comm_inert hU hw f₁ f₂ h₁.1 h₂.1
  exact finrank_fixed_eq_one σ.ρ (KL n w) (isCompact_KL hU n w)
    (PI.UnitaryGroupMassFormula.AdIndexEq.commensurated_of_isOpen_isCompact _ (isOpen_KL n w) (isCompact_KL hU n w)) hcomm
    ⟨σ.smooth, σ.irred⟩ hfd hne
end GlobalTheory.CompanionTheory.SphLine
