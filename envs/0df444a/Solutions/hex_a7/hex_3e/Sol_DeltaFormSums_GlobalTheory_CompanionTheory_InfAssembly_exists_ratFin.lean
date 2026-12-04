-- Prove2me | solution 1 for DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.exists_ratFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:42:53.736017+00:00
-- url     : https://prove2.me/submissions/a597a8ca-dc60-4a5d-9eb0-4de7a6b43fd4

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSumSizeBoundLargeDataFromFactors
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_AutFunCompare_projFin_ofFin
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_AutFunCompare_projInf_ofFin
import Theorems.hex_8c.hex_2c.Thm_GlobalTheory_ConjSplit_finE_ratPt_units
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DeltaFormSums
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
noncomputable section
open DeltaFormSums.GlobalTheory DeltaFormSums.GlobalTheory.CompanionTheory DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
namespace DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly
theorem _root_.solution {D : D7} (V : HSp D) (γ : UR D.sp.cm V.gram) :
    ∃ x' : GfC V, x' ∈ ratFin V ∧ finG V x' = bc (inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) γ.1 := by
  have hγ : cT (D.sp.cm.sig : D.host.E →+* D.host.E) γ.1.1 * V.gram * γ.1.1 = V.gram := γ.2
  have hq : GlobalTheory.ConjSplit.ratPt D V γ.1 hγ ∈ GQ V := Subgroup.mem_subgroupOf.2 ⟨γ.1, γ.2, rfl⟩
  let y := GlobalTheory.AdelicU.projFin _ _ (GlobalTheory.ConjSplit.ratPt D V γ.1 hγ)
  have he : Lev.finE V (GlobalTheory.AdelicU.ofFin _ _ y) = Lev.finE V (GlobalTheory.ConjSplit.ratPt D V γ.1 hγ) := by
    have e : finHom V (GlobalTheory.AdelicU.ofFin _ _ y) = finHom V (GlobalTheory.ConjSplit.ratPt D V γ.1 hγ) :=
      congrArg (GlobalTheory.AdelicU.matHom _ D.sp.cm.sig V.gram) (GlobalTheory.AdelicU.projFin_ofFin D.sp.cm.sig V.gram y)
    exact congrArg (bc (Lev.swapAE D)) e
  refine ⟨⟨GlobalTheory.AdelicU.ofFin _ _ y, GlobalTheory.AdelicU.mem_finPts.2 (GlobalTheory.AdelicU.projInf_ofFin _ _ y)⟩,
    ⟨_, hq, he.symm⟩, he.trans ?_⟩
  exact GlobalTheory.ConjSplit.finE_ratPt_units D V γ.1 hγ
end DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly
