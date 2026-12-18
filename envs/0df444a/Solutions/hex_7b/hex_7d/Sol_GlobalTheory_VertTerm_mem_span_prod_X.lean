-- Prove2me | solution 1 for GlobalTheory.VertTerm.mem_span_prod_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T06:58:30.722818+00:00
-- url     : https://prove2.me/submissions/f523e1c7-de1e-4cd9-882b-23a42e91c9ec

import Mathlib
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousEvIdxQ
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_6f.hex_60.Thm_GlobalTheory_MatchParts_exists_rep
import Theorems.hex_f7.hex_48.Thm_GlobalTheory_NormFam_CoeffsHom_prod
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_PointUnif_IsExp_exists_rep
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_74.hex_33.Thm_GlobalTheory_Reg_SecGlue_exists_rep
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_ThetaRational_exists_rep
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_UU_Weight_exists_rep
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_0c.hex_50.Thm_GlobalTheory_WeightPoint_exists_rep
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_ZJ_KerSubgroup_exists_rep
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertTerm
open GlobalTheory.PairTerm GlobalTheory.TrivFlag
namespace GlobalTheory.VertTerm
theorem _root_.solution {ι : Type} {d : ℕ} {g : MvPolynomial ι ℚ} (hg : g.IsHomogeneous d) :
    g ∈ Submodule.span ℚ (Set.range fun ν : Fin d → ι => ∏ i, (X (ν i) : MvPolynomial ι ℚ)) := by
  classical
  rw [g.as_sum]
  refine Submodule.sum_mem _ fun u hu => ?_
  have h1 : u.degree = d := by
    have := hg (mem_support_iff.1 hu)
    rw [Finsupp.degree_eq_weight_one]; exact this
  have e₁ : (monomial u (g.coeff u) : MvPolynomial ι ℚ) = g.coeff u • monomial u 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e₁]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have e₂ : (monomial u 1 : MvPolynomial ι ℚ) = ((Finsupp.toMultiset u).map X).prod := by
    rw [monomial_eq, C_1, one_mul, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
  have e₃ : Multiset.card (Finsupp.toMultiset u) = d := by
    rw [Finsupp.card_toMultiset, ← h1]; rfl
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Finsupp.toMultiset u)
  rw [e₂, ← hl]
  rw [← hl] at e₃
  obtain rfl : l.length = d := e₃
  refine ⟨l.get, ?_⟩
  change _ = (Multiset.map X (l : Multiset ι)).prod
  rw [Multiset.map_coe, Multiset.prod_coe]
  beta_reduce
  rw [← List.prod_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl
end GlobalTheory.VertTerm
