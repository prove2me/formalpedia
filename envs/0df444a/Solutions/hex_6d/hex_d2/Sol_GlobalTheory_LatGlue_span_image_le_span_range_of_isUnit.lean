-- Prove2me | solution 1 for GlobalTheory.LatGlue.span_image_le_span_range_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:36:46.699208+00:00
-- url     : https://prove2.me/submissions/893e870f-7b36-40e8-99c0-e30dcb6d33bd

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffineStatement
import Definitions.hex_81.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasisStatement
import Definitions.hex_ed.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmodulesGlueFinite
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_Weight_StrictPos_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory.QCoh GlobalTheory.PerfdLat GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory.LB (resG_resG)
open GlobalTheory GlobalTheory.LatGlue
namespace GlobalTheory.LatGlue
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {h : ℕ}
    (P : Submodule R (Fin h → R)) (g : R) (hg : IsUnit (σ g)) (b : Fin h → Fin h → R)
    (hb : ∀ u ∈ P, ∃ n : ℕ, g ^ n • u ∈ Submodule.span R (Set.range b)) :
    Submodule.span S (piMap σ (Fin h) '' (P : Set (Fin h → R))) ≤
      Submodule.span S (Set.range fun l => piMap σ (Fin h) (b l)) := by
  rw [Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨n, hn⟩ := hb u hu
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hn
  have h1 : σ g ^ n • piMap σ (Fin h) u ∈ Submodule.span S (Set.range fun l => piMap σ (Fin h) (b l)) := by
    rw [← map_pow, ← LinearMap.map_smulₛₗ, ← ha, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact (Submodule.smul_mem_iff_of_isUnit _ (hg.pow n)).1 h1
end GlobalTheory.LatGlue
