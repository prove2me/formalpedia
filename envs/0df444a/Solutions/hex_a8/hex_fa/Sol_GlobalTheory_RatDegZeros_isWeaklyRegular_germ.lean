-- Prove2me | solution 1 for GlobalTheory.RatDegZeros.isWeaklyRegular_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:46:45.426644+00:00
-- url     : https://prove2.me/submissions/5146f694-7de0-486b-b26b-6442c1cc8596

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_29.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfRelativeDimensionSpreadFromGeneric
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreeEqOrderSum
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_28.hex_5e.Thm_GlobalTheory_QCoh_IsFlatOver_isSMulRegular
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option autoImplicit false
open GlobalTheory GlobalTheory.RatDegZeros
namespace GlobalTheory.RatDegZeros
theorem _root_.solution : ∀ (Y : Scheme.{0}) [IsIntegral Y] (L : LB Y) (s : L.Sec), genericPoint Y ∈ nonzeroLocus s → ∀ (y : Y) (J : L.ι) (hJ : y ∈ L.U J), RingTheory.Sequence.IsWeaklyRegular ((QCoh.structureModule Y).presheaf.stalk y :) [Y.presheaf.germ _ y hJ (s.f J)] := by
  intro Y _ L s hs y J hJ
  refine ((QCoh.structureModuleStalkEquiv y).isWeaklyRegular_congr _).2 ?_
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  have hη : genericPoint Y ∈ L.U J := (genericPoint_specializes y).mem_open (L.U J).isOpen hJ
  have hu := (Y.mem_basicOpen _ _ hη).1 ((Cartier.mem_nonzeroLocus_iff s _ hη).1 hs)
  have h0 : Y.presheaf.germ _ y hJ (s.f J) ≠ 0 := fun h => by
    have : s.f J = 0 := germ_injective_of_isIntegral Y y hJ (h.trans (map_zero _).symm)
    rw [this, map_zero] at hu
    exact not_isUnit_zero hu
  exact (IsRegular.of_ne_zero h0).left.isSMulRegular
end GlobalTheory.RatDegZeros
