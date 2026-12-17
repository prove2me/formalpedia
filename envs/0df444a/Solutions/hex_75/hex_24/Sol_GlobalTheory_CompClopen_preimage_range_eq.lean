-- Prove2me | solution 1 for GlobalTheory.CompClopen.preimage_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:04:25.256734+00:00
-- url     : https://prove2.me/submissions/afeb9e66-6736-4c3f-8698-8455651faff6

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfIsReducedOfRangeSubset
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRangeComplexUniformization
import Theorems.hex_e5.hex_dc.Thm_GlobalTheory_CompClopen_isPreimmersion_gen
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_f6.hex_37.Thm_P2M_GlobalTheory_FlagCptBase_isClosed_range___426c8abf5914
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompClopen
namespace GlobalTheory.CompClopen
theorem _root_.solution {D : D7} {O : Setup D} {c : O.s.Comp} (M : DRBase O c) :
    genι O.s.T.Z ⁻¹' Set.range M.b = Set.range (O.Φ.C c).π := by
  have := isPreimmersion_gen O
  have hw : closure {(O.Φ.C c).π (genericPoint (O.Φ.C c).Y.X)} = Set.range (O.Φ.C c).π := by
    have h := (genericPoint_spec (O.Φ.C c).Y.X).image (O.Φ.C c).π.continuous
    rwa [Set.image_univ, (GlobalTheory.FlagCptBase.isClosed_range_π (O.Φ.C c)).closure_eq] at h
  have hb : closure {M.b (genericPoint M.B)} = Set.range M.b := by
    have h := (genericPoint_spec M.B).image M.b.continuous
    rwa [Set.image_univ, M.b.isClosedEmbedding.isClosed_range.closure_eq] at h
  rw [← hw, ← hb, (genι O.s.T.Z).isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton, M.gen]
end GlobalTheory.CompClopen
