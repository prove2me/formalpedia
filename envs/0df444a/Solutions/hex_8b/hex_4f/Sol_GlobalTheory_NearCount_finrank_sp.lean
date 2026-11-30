-- Prove2me | solution 1 for GlobalTheory.NearCount.finrank_sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:58:19.068234+00:00
-- url     : https://prove2.me/submissions/dfb4a85d-ca8b-4200-ad36-4e2ee5fb3e41

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
import Definitions.hex_f9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAndNcardLeProdOfLevels
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSubspaces
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRealSubmoduleBlockFinrankLe
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubmoduleSkewBlockFinrankLe
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoweringDifferenceOfIsometries
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFirstBlocksByLayers
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerAddInnerEqZeroSpan
import Definitions.hex_1d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
import Theorems.hex_4b.hex_17.Thm_Formalism_HN_PlaceDecomposition_finrank_span_complex
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_PointFlag_frm_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.NearCount
theorem _root_.solution (w : InfinitePlace I.E) (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) :
    Module.finrank ℂ (sp I x w S) = rkK S := by
  have := I.cm.cmUnram.1
  have h : sp I x w S = (Submodule.span ℂ (Formalism.HermitianLatticesTheory.fcoord (bas I) (frm I x) w '' (S : Set _))).map
      ((WithLp.linearEquiv 2 ℂ (Fin I.n → ℂ)).symm : (Fin I.n → ℂ) →ₗ[ℂ] Hn I.n) := by
    rw [Submodule.map_span, Set.image_image]; rfl
  rw [h, LinearEquiv.finrank_map_eq]
  exact PlaceDecomposition.finrank_span_complex _ _ (FrameMajorant.frm_unit I x) S w
end GlobalTheory.NearCount
