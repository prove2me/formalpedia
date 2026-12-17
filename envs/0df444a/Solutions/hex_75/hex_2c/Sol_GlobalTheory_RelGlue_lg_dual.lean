-- Prove2me | solution 1 for GlobalTheory.RelGlue.lg_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:18:31.452656+00:00
-- url     : https://prove2.me/submissions/7ceef4d4-278f-46fa-bc02-3d032d4cb0b3

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_6e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBaseStatement
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBoundsStatement
import Definitions.hex_33.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantEmbeddingCoverStatement
import Definitions.hex_49.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtPStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegularStatement
import Definitions.hex_51.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartMinorDecompositionStatement
import Definitions.hex_a9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformStatement
import Definitions.hex_0d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformInverseStatement
import Definitions.hex_75.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelationFlagsDualAdeles
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_05.hex_49.Thm_GlobalTheory_ConstLat_CramerFrame_MaxFun_valAt_ne_zero
import Theorems.hex_7e.hex_8b.Thm_GlobalTheory_ConstLat_RelFlag_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_9d.hex_9f.Thm_GlobalTheory_LineNorm_Neg_valAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_a3.hex_a8.Thm_GlobalTheory_SmallInduced_valAt_mul
import Theorems.hex_d1.hex_05.Thm_GlobalTheory_SmallInduced_valAt_ne_zero
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_8e.hex_e7.Thm_GlobalTheory_TrueGeo_InducedIsom_valAt_ne_zero
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_TrueGeo_Res_valAt_mul
import Theorems.hex_bd.hex_13.Thm_GlobalTheory_TrueGeo_Res_valAt_ne_zero
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_79.hex_d6.Thm_GlobalTheory_ZH_TestMap_ne_zero_iff
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_89.hex_26.Thm_P2M_GlobalTheory_Mean4O_Cover_unitAt___f69abc2dea53
import Theorems.hex_e2.hex_7d.Thm_P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelGlue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.RelGlue
theorem _root_.solution {C : CxSt F} {g : ℕ} {A B : Fin g → Adl C Y} {p : ℕ} (hAB : DualAt A B p) (V : Cover Y)
    {v : HeightOneSpectrum (𝓞 F)} (hv : resP v = p) (e : Ext v) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ V.G)
    (hz : z ≫ V.π = y.1) (l : Fin g) (c : V.G.functionFieldˣ)
    (hu : UnitAt (below z) (V.φ (genAt (A l.rev).D (below y.1)) * c))
    (hlg : (A l.rev).lg v e y = Real.log (e.w (valAt z (V.φ (genAt (A l.rev).D (below y.1)) * (c : V.G.functionField))))) :
    (B l).lg v e y =
      Real.log (e.w (valAt z (V.φ (genAt (B l).D (below y.1)) * ((c⁻¹ : V.G.functionFieldˣ) : V.G.functionField)))) := by
  have hπ : V.π (below z) = below y.1 := by rw [← hz]; rfl
  have hu' : UnitAt (V.π (below z)) (genAt (B l).D (below y.1) * genAt (A l.rev).D (below y.1)) := by
    rw [hπ]; exact hAB.1 l _
  have n1 : e.w (valAt y.1 (genAt (B l).D (below y.1) * genAt (A l.rev).D (below y.1))) ≠ 0 :=
    (AbsoluteValue.ne_zero_iff e.w).2 (SmallSec.valAt_ne_zero (hAB.1 l _))
  have n2 : e.w (valAt z (V.φ (genAt (A l.rev).D (below y.1)) * (c : V.G.functionField))) ≠ 0 :=
    (AbsoluteValue.ne_zero_iff e.w).2 (SmallSec.valAt_ne_zero hu)
  have key : V.φ (genAt (B l).D (below y.1)) * ((c⁻¹ : V.G.functionFieldˣ) : V.G.functionField) =
      V.φ (genAt (B l).D (below y.1) * genAt (A l.rev).D (below y.1)) *
        (V.φ (genAt (A l.rev).D (below y.1)) * c)⁻¹ := by
    have h0 : V.φ (genAt (A l.rev).D (below y.1) : Y.Fn) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
    have h0' : ((c : V.G.functionFieldˣ) : V.G.functionField) ≠ 0 := Units.ne_zero _
    rw [map_mul, Units.val_inv_eq_inv_val]; field_simp
  rw [key, SmallSec.valAt_mul (V.unitAt_φ hu').regAt hu.inv.regAt, GlobalTheory.LineNorm.Neg.valAt_inv hu,
    V.valAt_φ z hu'.regAt, hz, map_mul, map_inv₀, Real.log_mul n1 (inv_ne_zero n2), Real.log_inv, ← hlg, hAB.2 l v hv]
  ring
end GlobalTheory.RelGlue
