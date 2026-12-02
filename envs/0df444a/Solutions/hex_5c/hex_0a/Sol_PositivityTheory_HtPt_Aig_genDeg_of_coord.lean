-- Prove2me | solution 1 for PositivityTheory.HtPt.Aig.genDeg_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:10:31.732972+00:00
-- url     : https://prove2.me/submissions/56b8489b-e5f5-4dee-8d82-de43b6ebc663

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_05.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCoordFibreDeg
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_55.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCoordRatioDeg
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_95.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_AigGen
import Theorems.hex_80.hex_a9.Thm_PositivityTheory_HtPt_Aig_coordFibreDeg
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_33.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Inter_AdjoinIndepRelfinrank_proof_7213b4826484
import Theorems.hex_9f.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFibreMultiHomogeneous_proof_7a2ef7a4ee08
import Theorems.hex_7c.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartRankAdjoin_proof_6c9e7d5dfa01
import Theorems.hex_40.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartScalingIndep_proof_ef1da2e4d158
import Theorems.hex_a0.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Inter_FinrankAdjoinRange_proof_0c9eb8015d67
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_9e.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_4a.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Targets_CoordFibreDeg_proof_94d3b068d2b3
import Theorems.hex_73.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Targets_CoordRatioDeg_proof_5e608c5ce409
import Theorems.hex_db.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Targets_FibreMultiHomog_proof_211e61af11a8
import Theorems.hex_12.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Targets_GenFibreChartDeg_proof_66ceb0eb0f3f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Aig
namespace PositivityTheory.HtPt.Aig
theorem _root_.solution (hPF : PFCoordStatement) (hFD : FibreDimStatement) : GenDegStatement := by
  intro I hI K _ ι _ K' _ ι' _ κ v P' d G J L L' hv hP' hP hJ hL hLL'
  obtain ⟨Ω, _, y, hy, -⟩ :=
    GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists.proof K' ι' P' d hP'
  subst hy
  have : CharZero Ω := by
    refine charZero_of_inj_zero fun n hn => ?_
    have hz : ((n : ℤ) : Ω) = 0 := by exact_mod_cast hn
    have hmem : (C (n : ℤ) : MRing ι') ∈ mCoordIdeal y := by
      simp only [mCoordIdeal, RingHom.mem_ker, mConeMap, eq_intCast]
      rw [map_intCast, ← map_intCast (C : Ω →+* MvPolynomial K' Ω), hz, map_zero]
    have h2 : (n : ℤ) ∈ (mCoordIdeal y).comap (C : ℤ →+* MRing ι') := hmem
    rw [hP'.2.2.1] at h2
    exact_mod_cast (Ideal.mem_bot).1 h2
  have hV : IsProjVarF (fibreIdeal κ G) 0 := hFD K ι K' ι' κ v (mCoordIdeal y) d 0 G hv hP' hP
  choose i hi using hV.1.2.2
  have h0 := hJ.1 (fibreIdeal κ G) Fin.elim0 i hV hi
  rw [hPF I hI K ι K' ι' κ v Ω y d L L' hv hP' hP hL hLL', h0,
    coordFibreDeg K ι K' ι' κ v Ω y d G i hv hP' hP hi, Int.cast_natCast]
end PositivityTheory.HtPt.Aig
