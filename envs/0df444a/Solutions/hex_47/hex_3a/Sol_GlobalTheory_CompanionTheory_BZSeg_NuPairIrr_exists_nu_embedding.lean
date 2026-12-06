-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSeg.NuPairIrr.exists_nu_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:30.215387+00:00
-- url     : https://prove2.me/submissions/33486fb6-d8f7-4245-9baf-f7deb3c89ed0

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
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
theorem _root_.solution (x : IrrGL k) (y : Fin 2 → IrrGL k) (hd : ∑ a, (y a).1 = x.1)
    (f : x.rep.IntertwiningMap (prodIrr y hd)) (hf : Function.Injective f) (s : ℂ) :
    ∃ g : (x.nu s).rep.IntertwiningMap (prodIrr (fun a => (y a).nu s)
      (show ∑ a, ((y a).nu s).1 = (x.nu s).1 from hd)), Function.Injective g := by
  let φ₁ := x.twEquiv (absPow k s) (isSmoothChar_absPow s)
  let φ₂ := prodIrrTwistEquiv y hd (absPow k s) (isSmoothChar_absPow s)
  refine ⟨φ₂.toIntertwiningMap.comp ((twistMap f _).comp φ₁.symm.toIntertwiningMap), ?_⟩
  intro a b e
  exact φ₁.symm.injective (hf (φ₂.injective e))
end GlobalTheory.CompanionTheory.BZSeg.NuPairIrr
