-- Prove2me | solution 1 for Formalism.MainNotions.HereditaryPositivity.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:27:50.054839+00:00
-- url     : https://prove2.me/submissions/a9420298-af59-424f-9481-74afa2298544

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Formalism Formalism.MainNotions
open Filter Topology
namespace Formalism.MainNotions
namespace HereditaryPositivity
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Ks : ℕ) (C₀ Cg : ℝ) (hC : 0 ≤ C₀) (hbr : HereditaryPositivity.EnergyBridge D Ks C₀ Cg)
    (h : RadialRuleConsequences.Conclusion1 D Cg C₀) : HereditaryPositivity.Conclusion1 D Ks C₀ Cg := by
  intro k0 X hS χ hχ w hA hL
  have hlim : ∀ v, Tendsto (fun ε : ℝ => RadialRuleConsequences.energy (X.B v) (X.μsec v) (X.I v) (w v)
      (RadialRuleConsequences.cutF (X.B v).z (X.B v).z' χ ε (X.f v))) (𝓝[>] 0)
      (𝓝 ((S.brkW (X.B v).lam ((w v).map Prod.snd) : ℂ) * (X.B v).beta (X.μsec v) (X.f v) (X.f v))) := by
    intro v
    obtain ⟨hK, hv⟩ := hS
    obtain ⟨e1, e2, e3, e4, ⟨_, _, hab, _⟩, e6, _, _, _, e10, e11, e12, e13, e14, _, _⟩ := hv v
    refine h k0 X.hk (X.B v) (X.μsec v) (X.I v) (S.GramWordSpace.NN D Ks) (X.f v) χ (w v) ⟨e1, e2, e3, e4, e6⟩ e10 e11 e13
      ?_ ?_ e14 hχ (hA v) (hL v)
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · have hI : sSup (X.I v) - sInf (X.I v) = X.b v - X.a v := by
        simp [S.GramWordSpace.Dat.I, csSup_Icc hab, csInf_Icc hab]
      rw [hI]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hC) e12
      have : (0 : ℝ) ≤ ((S.GramWordSpace.NN D Ks : ℕ) : ℝ) ^ 3 := by positivity
      linarith
  have hprod := tendsto_finsetProd Finset.univ (fun v _ => hlim v)
  have htgt : ((X.brk w : ℝ) : ℂ) * X.jn2 =
      ∏ v, ((S.brkW (X.B v).lam ((w v).map Prod.snd) : ℂ) * (X.B v).beta (X.μsec v) (X.f v) (X.f v)) := by
    unfold S.GramWordSpace.Dat.brk S.GramWordSpace.Dat.jn2
    rw [Finset.prod_mul_distrib]
    push_cast
    rfl
  rw [htgt]
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold S.GramWordSpace.Dat.energy
  exact (Finset.prod_congr rfl (fun v _ => hbr k0 X hS χ hχ w hA hL ε hε v)).symm
end HereditaryPositivity
end Formalism.MainNotions
