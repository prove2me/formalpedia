-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.Pse.iso2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:07:35.296576+00:00
-- url     : https://prove2.me/submissions/133a609b-c5fd-4ec4-b71c-dcf18bb6cf69

import Definitions.hex_e8.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
import Definitions.hex_af.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_ValuationDetKO
import Definitions.hex_9d.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_IsSmoothCharUnr
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSatakeParameterOfIsSubquotientOfInjective
import Definitions.hex_d7.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairIrreducibleUnlinked
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_9e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialOfIsSubquotient
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
import Theorems.hex_8c.hex_7f.Thm_PositivityTheory_Rg_BcB_N3_Pse_iP_sph
import Theorems.hex_01.hex_7f.Thm_PositivityTheory_Rg_BcB_N3_Pse_swap_param
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_e0.hex_5f.Thm_GlobalTheory_CompanionTheory_SphSupp_isSatakeParameter_of_isSubquotient
import Theorems.hex_25.hex_c8.Thm_GlobalTheory_CompanionTheory_SphSupp_isSpherical_iff_fixedVectors
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_1e.hex_71.Thm_GlobalTheory_OneFunctional_Iso_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_60.hex_51.Thm_GroundTheory_Automorphic_Spherical_isSatakeParameter_comp
import Theorems.hex_9e.hex_87.Thm_GroundTheory_Automorphic_Spherical_nonempty_equiv_of_isSatakeParameter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL ValuativeRel MeasureTheory
open GlobalTheory.TypeTwo.PowIrrProof
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.BcB.N3.Pse
theorem _root_.solution (a b : ℂˣ) (hI1 : (iP (k := k) ![a, b]).IsIrreducible) (hI2 : (iP (k := k) ![b, a]).IsIrreducible) :
    Nonempty ((iP (k := k) ![a, b]).Equiv (iP (k := k) ![b, a])) := by
  borelize (GL (Fin 2) k)
  have hA := GlobalTheory.CompanionTheory.SphSupp.isSatakeParameter_of_isSubquotient (k := k) ![a, b] (IsSubquotient.refl _)
    (μ := Measure.haar)
  have hB := GlobalTheory.CompanionTheory.SphSupp.isSatakeParameter_of_isSubquotient (k := k) ![b, a] (IsSubquotient.refl _)
    (μ := Measure.haar)
  have hA' := GroundTheory.Automorphic.Spherical.isSatakeParameter_comp hA (Equiv.swap (0 : Fin 2) 1)
  rw [swap_param] at hA'
  haveI := hI1
  haveI := hI2
  exact GroundTheory.Automorphic.Spherical.nonempty_equiv_of_isSatakeParameter (fun v => isSmooth_parInd _ _ v)
    (fun v => isSmooth_parInd _ _ v)
    ((GlobalTheory.CompanionTheory.SphSupp.isSpherical_iff_fixedVectors _).1 (iP_sph ![a, b]))
    ((GlobalTheory.CompanionTheory.SphSupp.isSpherical_iff_fixedVectors _).1 (iP_sph ![b, a])) hA' hB
end PositivityTheory.Rg.BcB.N3.Pse
