-- Prove2me | solution 1 for CrystallineSemistableComparison.ssModel_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:19:12.329532+00:00
-- url     : https://prove2.me/submissions/c66ab8b4-2b60-429b-81d9-4d59033899e0

import Mathlib
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_05.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalizationStatement
import Definitions.hex_ff.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomainStatement
import Definitions.hex_bb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibrePropertyStatement
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SsModelAlgebraMapInjective
import Theorems.hex_be.hex_c3.Thm_CrystallineSemistableComparison_ssModel_isDomain
import Theorems.hex_bf.hex_60.Thm_CrystallineSemistableComparison_ssModel_algebraMap_ne_zero
import Theorems.hex_66.hex_40.Thm_GlobalTheory_T_isIntegrallyClosed_of_reduced_quotient_localization
import Theorems.hex_55.hex_4d.Thm_GlobalTheory_T_semistable_generic_fibre_localization
import Theorems.hex_ae.hex_e2.Thm_GlobalTheory_T_semistable_special_fibre_property
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
  (m r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ m)
include hϖ h1 h2
namespace CrystallineSemistableComparison
theorem _root_.solution (F : Type) [Field F] [Algebra O F] [IsLocalization.Away ϖ F] :
    IsDomain (GlobalTheory.Et.ssModel O ϖ m r) ∧ IsIntegrallyClosed (GlobalTheory.Et.ssModel O ϖ m r) := by
  have hd := ssModel_isDomain O ϖ hϖ m r h1 h2
  refine ⟨hd, ?_⟩
  have ht := ssModel_algebraMap_ne_zero O ϖ hϖ m r h1 h2
  have hred := GlobalTheory.T.semistable_special_fibre_property O ϖ hϖ m r h1 h2
  have hs := GlobalTheory.T.semistable_generic_fibre_localization O ϖ hϖ m r h1 h2 F
  haveI : Smooth (Spec.map (CommRingCat.ofHom (IsLocalization.Away.map F
      (Localization.Away (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r) ϖ)) (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r)) ϖ))) :=
    HasRingHomProperty.Spec_iff.mpr hs
  have hn := GlobalTheory.isNormalScheme_of_smooth (Spec.map (CommRingCat.ofHom (IsLocalization.Away.map F
      (Localization.Away (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r) ϖ)) (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r)) ϖ)))
  haveI : IsDomain (Localization.Away (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r) ϖ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hic := (GlobalTheory.IsNormalScheme.spec_iff_of_isDomain
    (CommRingCat.of (Localization.Away (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r) ϖ)))).mp hn
  exact GlobalTheory.T.isIntegrallyClosed_of_reduced_quotient_localization _ _ ht hred hic
end CrystallineSemistableComparison
