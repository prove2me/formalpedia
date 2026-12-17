-- Prove2me | solution 1 for GlobalTheory.QFChart.lowBase_smul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:07:58.989915+00:00
-- url     : https://prove2.me/submissions/f752e1d0-b98f-4568-b54e-60879c54087f

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteTautologicalChartOfSeparation
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_cc.hex_3d.Thm_P2M_GlobalTheory_LowChart_c__add_167f2c04ebf2
import Theorems.hex_2b.hex_a4.Thm_P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.QFChart
open GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : InvFun ℤ}
namespace GlobalTheory.QFChart
theorem _root_.solution (B : LowBase ζ n) (k : ℕ) (i : Fin B.T.r) :
    (B.T.c₀ ((k : ℤ) • Pi.single i 1)).left ≫ B.β = B.u ≫ (LowChart.coord B.F i).left ≫ (𝟙 B.F.univ.A ^ k).left := by
  have e : B.T.c₀ ((k : ℤ) • Pi.single i 1) = B.T.c₀ (Pi.single i 1) ^ k := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_smul, B.T.c₀_zero, pow_zero]
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, B.T.c₀_add, ih, pow_succ]
  have e₁ := map_pow (pushHom B.cart (𝟙_ _)) (B.T.c₀ (Pi.single i 1)) k
  have e₂ : pushHom B.cart (𝟙_ _) (B.T.c₀ (Pi.single i 1)) ^ k =
      pushHom B.cart (𝟙_ _) (B.T.c₀ (Pi.single i 1)) ≫ (𝟙 B.F.univ.A ^ k) := by
    rw [MonObj.comp_pow, Category.comp_id]
  rw [e, ← Category.assoc, ← B.coord]
  exact congrArg (fun q => q.left) (e₁.trans e₂)
end GlobalTheory.QFChart
