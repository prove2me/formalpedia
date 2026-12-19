-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSeg.NuPairIrr.one_le_jmL_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:32:25.558233+00:00
-- url     : https://prove2.me/submissions/27ed4be0-2d86-4354-8bb2-8e2a57594fe6

import Mathlib
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_df.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetSubLeftOfAdmissible
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Definitions.hex_7b.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducible
import Definitions.hex_9b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardQuotientGenericOfIrreducible
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_ef.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LUnlinkedIrr
import Theorems.hex_b0.hex_c1.Thm_GlobalTheory_CompanionTheory_BZSeg_NuPairIrr_one_le_jmL_append
import Theorems.hex_b0.hex_33.Thm_GlobalTheory_CompanionTheory_BZSeg_NuPairIrr_one_le_jm_of_injective
import Theorems.hex_23.hex_02.Thm_GlobalTheory_CompanionTheory_BZSeg_NuPairIrr_one_le_jmL_single
import Theorems.hex_29.hex_fb.Thm_GlobalTheory_CompanionTheory_ProdFL_hasFiniteLength_prodIrr
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSeg GlobalTheory.CompanionTheory.BZSeg.NuPairIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSeg.NuPairIrr
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (X : IrrGL k) (z : Fin 2 → IrrGL k)
    (hz : ∑ a, (z a).1 = X.1) (g : X.rep.IntertwiningMap (prodIrr z hz)) (hg : Function.Injective g)
    (W : List (IrrGL k)) (hW : 1 ≤ jmL W (z 1).rep) : 1 ≤ jmL (z 0 :: W) X.rep := by
  haveI := nontrivial_of_irreducible X.2.rep.irr
  have hfl : HasFiniteLength X.rep :=
    GlobalTheory.ProdLength.hasFiniteLength_of_injective g hg (GlobalTheory.CompanionTheory.ProdFL.hasFiniteLength_prodIrr hA z hz)
  exact one_le_jmL_append hA z hz [z 0] W X.rep X.2.rep.smooth hfl
    (one_le_jm_of_injective hA z hz X.rep X.2.rep.smooth g hg) (one_le_jmL_single hA _) hW
end GlobalTheory.CompanionTheory.BZSeg.NuPairIrr
