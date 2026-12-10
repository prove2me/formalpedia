-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tg_stdPoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:13:00.771343+00:00
-- url     : https://prove2.me/submissions/54415755-ad0c-4c10-8a56-35309119ff36

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Theorems.hex_4a.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgStdX_at
import Theorems.hex_d8.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_ioD_Z
import Theorems.hex_e3.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_variable_last_eq_top_end
import Theorems.hex_57.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_ioD_xi
import Theorems.hex_7c.hex_d2.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_pow_ite_zero_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_4a.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_prod_uTop
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
variable (O : Type) [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h2 : 2 ≤ numSeg X.TT) (L : LvDat C0 CE1 CE2 mu X β) (j : Fin (numSeg X.TT)) :
    L.stdPoly O j = segMon O X j (tgStdX h2 L) := by
  have hz : ∀ i c, tgStdX h2 L ((topOdd X j i, true), c) = tgStdE L ⟨j, some i⟩ true c :=
    fun i c => tgStdX_at h2 L ⟨j, some i⟩ true c
  have hy : ∀ i c, tgStdX h2 L ((topOdd X j i, false), c) = tgStdE L ⟨j, some i⟩ false c :=
    fun i c => tgStdX_at h2 L ⟨j, some i⟩ false c
  have hx : ∀ c, tgStdX h2 L ((topEnd X j, true), c) = tgStdE L ⟨j, none⟩ true c :=
    fun c => tgStdX_at h2 L ⟨j, none⟩ true c
  have hx' : ∀ c, tgStdX h2 L ((topEnd X j, false), c) = tgStdE L ⟨j, none⟩ false c :=
    fun c => tgStdX_at h2 L ⟨j, none⟩ false c
  unfold segMon LvDat.stdPoly
  simp only [hz, hy, hx, hx', tgStdE, map_mul, map_prod, map_pow, ioD_variable_last_eq_top_end, tg_ioD_xi]
  have e1 : ∏ l : Fin (BDk C0 CE1 CE2 mu X β j).T.t,
      (ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t
        (Fin.castSucc l)))) ^ (BDk C0 CE1 CE2 mu X β j).T.z l =
      ∏ i : Fin (segS X.TT j), if (X.seg C0 CE1 CE2 j).sigma ≤ i.val then
        ((MvPolynomial.X ((topOdd X j i, true), 0) : RHH O X) ^ (X.seg C0 CE1 CE2 j).P X.p i) ^
          (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i - (β j).o i) else 1 := by
    rw [← tg_prod_uTop (X.seg C0 CE1 CE2 j) (fun i => ((MvPolynomial.X ((topOdd X j i, true), 0) : RHH O X) ^
      (X.seg C0 CE1 CE2 j).P X.p i) ^ (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i - (β j).o i))]
    refine Finset.prod_congr rfl fun l _ => ?_
    exact congrArg (fun y => y ^ (BDk C0 CE1 CE2 mu X β j).T.z l) (tg_ioD_Z (mu := mu) (β := β) O j l)
  rw [e1]
  have e2 : ∏ c : Fin (X.m + 1), ((MvPolynomial.X ((topEnd X j, true), c) : RHH O X) ^
        (if c = 0 then segAPlus X.TT X.aT j - (β j).oPlus else 0) *
      MvPolynomial.X ((topEnd X j, false), c) ^ (Fin.cases 0 (L.γ j) c : ℕ)) =
      MvPolynomial.X ((topEnd X j, true), 0) ^ (segAPlus X.TT X.aT j - (β j).oPlus) *
        ∏ c : Fin X.m, MvPolynomial.X ((topEnd X j, false), c.succ) ^ L.γ j c := by
    rw [Finset.prod_mul_distrib, prod_pow_ite_zero_eq (fun c => (MvPolynomial.X ((topEnd X j, true), c) : RHH O X)),
      Fin.prod_univ_succ]
    simp
  rw [e2]
  have e3 : ∀ i : Fin (segS X.TT j), ∏ c : Fin (X.m + 1),
      ((MvPolynomial.X ((topOdd X j i, true), c) : RHH O X) ^ ((β j).rz i c + (if c = 0 then (X.seg C0 CE1 CE2 j).P X.p i *
        (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i -
          (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (β j).w i else (β j).o i)) else 0)) *
      MvPolynomial.X ((topOdd X j i, false), c) ^ ((β j).ry i c + (if c = 0 then (X.seg C0 CE1 CE2 j).P X.p i *
        (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (β j).sg i else 0) else 0))) =
      (∏ c : Fin (X.m + 1), ((MvPolynomial.X ((topOdd X j i, true), c) : RHH O X) ^ (β j).rz i c *
        MvPolynomial.X ((topOdd X j i, false), c) ^ (β j).ry i c)) *
      ((if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then
        (MvPolynomial.X ((topOdd X j i, true), 0) : RHH O X) ^ ((X.seg C0 CE1 CE2 j).P X.p i *
            (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i - (β j).w i)) *
          MvPolynomial.X ((topOdd X j i, false), 0) ^ ((X.seg C0 CE1 CE2 j).P X.p i * (β j).sg i) else 1) *
       (if (X.seg C0 CE1 CE2 j).sigma ≤ i.val then
        ((MvPolynomial.X ((topOdd X j i, true), 0) : RHH O X) ^ (X.seg C0 CE1 CE2 j).P X.p i) ^
          (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i - (β j).o i) else 1)) := by
    intro i
    simp only [pow_add]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_pow_ite_zero_eq (fun c => (MvPolynomial.X ((topOdd X j i, true), c) : RHH O X)),
      prod_pow_ite_zero_eq (fun c => (MvPolynomial.X ((topOdd X j i, false), c) : RHH O X)), Finset.prod_mul_distrib]
    by_cases hi : (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma
    · rw [if_pos hi, if_pos hi, if_pos hi, if_neg (by omega)]
      ring
    · rw [if_neg hi, if_neg hi, if_neg hi, if_pos (by omega), mul_zero, pow_zero, ← pow_mul]
      ring
  rw [Finset.prod_congr rfl fun i _ => e3 i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  unfold digitMon sTopMon
  show _ * _ * (_ * MvPolynomial.X ((topEnd X j, true), 0) ^ (segAPlus X.TT X.aT j - (β j).oPlus) * _) = _
  ring
end Formalism.MainNotions.ColumnSystems.Pf
