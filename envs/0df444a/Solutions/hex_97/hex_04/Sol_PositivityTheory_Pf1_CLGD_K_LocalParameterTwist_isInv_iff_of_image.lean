-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.LocalParameterTwist.isInv_iff_of_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:41:28.002041+00:00
-- url     : https://prove2.me/submissions/2f86fef4-6f9f-48ec-ad75-23d86a95dbf2

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatakeOfIsLocComp
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleRestrictNormalFiniteIndex
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleOfRestrictNormalFiniteIndex
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_b9.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_LocalParameterTwist
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal
  Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
variable {k : Type} [Field k] {a : ℕ}
namespace PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
theorem _root_.solution {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂] (ρ₁ : Γ₁ →* GL (Fin a) k)
    (ρ₂ : Γ₂ →* GL (Fin a) k) (h₁₂ : ∀ g, ∃ g', ρ₂ g' = ρ₁ g) (h₂₁ : ∀ g', ∃ g, ρ₁ g = ρ₂ g')
    (W : Submodule k (Fin a → k)) : IsInv ρ₁ W ↔ IsInv ρ₂ W := by
  constructor
  · intro hW g v hv
    obtain ⟨g₁, e⟩ := h₂₁ g
    rw [← e]
    exact hW g₁ v hv
  · intro hW g v hv
    obtain ⟨g₂, e⟩ := h₁₂ g
    rw [← e]
    exact hW g₂ v hv
end PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
