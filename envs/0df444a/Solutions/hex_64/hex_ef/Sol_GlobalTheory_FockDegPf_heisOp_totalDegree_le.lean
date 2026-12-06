-- Prove2me | solution 1 for GlobalTheory.FockDegPf.heisOp_totalDegree_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:08.572306+00:00
-- url     : https://prove2.me/submissions/0084e8fc-30b5-4bf9-a801-7d150b5ad5d3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplicationStatement
import Definitions.hex_bb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExists
import Theorems.hex_61.hex_28.Thm_GlobalTheory_FockDegPf_totalDegree_pderiv_le_of
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical
open GlobalTheory GlobalTheory.FockDegPf
open GlobalTheory.RealLift.PolRangePf GlobalTheory.KFixIrr
namespace GlobalTheory.FockDegPf
theorem _root_.solution {P Q R S : ℕ} (c : Matrix (Ix P Q) (Ix R S) ℂ) (g : Formalism.BasicNotions.TH.Pol P Q R S) :
    (heisOp c g).totalDegree ≤ g.totalDegree + 1 := by
  let N := MvPolynomial.restrictTotalDegree (Ln P Q R S) ℂ (g.totalDegree + 1)
  have hr : ∀ l, raiB l g ∈ N := fun l => by
    rw [MvPolynomial.mem_restrictTotalDegree]
    unfold raiB
    split_ifs
    · rw [LinearMap.mulLeft_apply]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]; omega
    · rw [LinearMap.neg_apply, MvPolynomial.totalDegree_neg]
      exact (totalDegree_pderiv_le_of _ g).trans (Nat.le_succ _)
  have hl : ∀ l, lowB l g ∈ N := fun l => by
    rw [MvPolynomial.mem_restrictTotalDegree]
    unfold lowB
    split_ifs
    · exact (totalDegree_pderiv_le_of _ g).trans (Nat.le_succ _)
    · rw [LinearMap.mulLeft_apply]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]; omega
  have : heisOp c g ∈ N := by
    unfold heisOp
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    refine N.smul_mem _ (N.sum_mem fun l _ => ?_)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    exact N.sub_mem (N.smul_mem _ (hr l)) (N.smul_mem _ (hl l))
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 this
end GlobalTheory.FockDegPf
