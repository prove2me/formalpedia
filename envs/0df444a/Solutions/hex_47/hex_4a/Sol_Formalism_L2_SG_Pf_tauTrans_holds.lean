-- Prove2me | solution 1 for Formalism.L2.SG.Pf.tauTrans_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:51:40.435451+00:00
-- url     : https://prove2.me/submissions/4e51c77f-8dcc-4e33-8db1-4c97f487caa2

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Theorems.hex_e1.hex_39.Thm_Formalism_L2_SG_Pf_f_pos
import Theorems.hex_d1.hex_ad.Thm_Formalism_L2_SG_Pf_opn_ge_one
import Theorems.hex_ee.hex_27.Thm_Formalism_L2_SG_Pf_normGeOne_holds
import Theorems.hex_b2.hex_76.Thm_Formalism_L2_SG_Pf_sum_sq_mulVec_le
import Theorems.hex_09.hex_79.Thm_Formalism_L2_SG_Pf_size_subOfEq_le_pl
import Theorems.hex_a9.hex_1b.Thm_Formalism_L2_SG_Pf_Tau_size_nonneg
import Theorems.hex_09.hex_0d.Thm_Formalism_L2_SG_Pf_Tau_t5
import Theorems.hex_26.hex_08.Thm_Formalism_L2_SG_Pf_reduction_theory
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_dd.hex_70.Thm_P2M_Formalism_L2_SG_Pf_Tau_coordV_mul__ca6cbbb5d9f0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
open LitS.Size
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : TauTrans I := by
  intro hn x g
  set x' := x * ((g, 1) : I.GA) with hx'
  have hlat : latSet I x = latSet I x' := by
    have h2 : x'.2 = x.2 := by rw [hx']; exact mul_one x.2
    unfold latSet
    rw [h2]
  have hY : ∀ v u, coordV I x v u = uMat (g v) *ᵥ coordV I x' v u := fun v u => Tau.coordV_mul' I x g 1 v u
  have hc : ∀ v, 1 ≤ WuDecay.opn (uMat (g v)) ^ 2 := fun v => one_le_pow₀ (opn_ge_one hn (I.ε v) (g v))
  have hb : ∀ v (w : Fin I.n → ℂ), ∑ i, ‖(uMat (g v) *ᵥ w) i‖ ^ 2 ≤
      WuDecay.opn (uMat (g v)) ^ 2 * ∑ i, ‖w i‖ ^ 2 := fun v w => sum_sq_mulVec_le _ w
  have hN1 := normGeOne_holds I hn g
  have hN0 : 0 ≤ normI I g := le_trans zero_le_one hN1
  set P := normI I g ^ ((1 : ℝ) / (I.f : ℝ)) with hP
  have hf : 0 < (I.f : ℝ) := f_pos I
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by positivity)
  have hprodc : (∏ v, WuDecay.opn (uMat (g v)) ^ 2) ^ ((1 : ℝ) / (2 * (I.f : ℝ))) = P := by
    rw [Finset.prod_pow, hP]
    change (normI I g ^ 2) ^ ((1 : ℝ) / (2 * (I.f : ℝ))) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    push_cast
    field_simp

  have hsz : ∀ s' : Sub I x', size I (Tau.subOfEq I hlat s') ≤ P * size I s' := fun s' => by
    have := size_subOfEq_le_pl I hlat (fun v => uMat (g v)) hY _ hc hb s'
    rwa [hprodc] at this

  have hne' : Nonempty (Sub I x') := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have hpos := ((reduction_theory I hn).2 x').1
    unfold LitS.Size.tau1 at hpos
    rw [Real.iInf_of_isEmpty] at hpos
    norm_num at hpos
  have hbdd : BddBelow (Set.range fun s : Sub I x => size I s) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Tau.size_nonneg I Tau.t5 s⟩
  have hinf : (⨅ s : Sub I x, size I s) ≤ P * ⨅ s' : Sub I x', size I s' := by
    have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
    rw [← div_le_iff₀' hPpos]
    refine le_ciInf fun s' => ?_
    rw [div_le_iff₀' hPpos]
    exact (ciInf_le hbdd _).trans (hsz s')
  unfold LitS.Size.tau1
  set a := ⨅ s' : Sub I x', size I s'
  calc min (1 / 2) (⨅ s : Sub I x, size I s) ≤ min (1 / 2) (P * a) := min_le_min le_rfl hinf
    _ ≤ min (1 / 2) a * P := by
        rcases le_total a (1 / 2) with h | h
        · rw [min_eq_right h, mul_comm]; exact min_le_right _ _
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (by nlinarith)
end Formalism.L2.SG.Pf
