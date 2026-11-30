-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.biadditive_second_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:01.131311+00:00
-- url     : https://prove2.me/submissions/1015d4fd-25d4-45aa-9c79-73af5f12d84d

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_91.hex_c5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_subst_pair
import Theorems.hex_1a.hex_85.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_subst_swap
import Theorems.hex_35.hex_e6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_equiv_zero_of_integralExp
import Theorems.hex_27.hex_51.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integralExp_param_of_equiv_zero
import Theorems.hex_8e.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integralExp_rename
import Theorems.hex_55.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_param_substitution_pair
import Theorems.hex_3b.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_cX
import Theorems.hex_b4.hex_96.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_eX
import Theorems.hex_78.hex_83.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_inParam_add
import Theorems.hex_cb.hex_de.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_law_const
import Theorems.hex_bd.hex_c6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_log_law
import Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_sub
import Theorems.hex_8d.hex_ba.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_hasSubst
import Theorems.hex_81.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {F be : MvPowerSeries (Fin 2) (K0 p)} (hF : IsLawOfLog p F) (h : BeProp p be) :
    Formalism.InvariantFactorPaths.G7.Simeq (d1 F (swap2 (inParam p be))) 0 := by
  have h1 := integralExp_param_of_equiv_zero p h.add2
  rw [th_inParam_sub, th_inParam_sub,
    param_substitution_pair be _ _ (MvPowerSeries.X 0) (MvPowerSeries.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2] F) (sx_cX 0)
      (by rw [map_add, sx_cX, sx_cX, add_zero]) (sx_cX 0) (sx_law_const hF _ _ (sx_cX 1) (sx_cX 2)) (sx_eX 0)
      (by rw [sx_log_law hF _ _ (sx_cX 1) (sx_cX 2), sx_inParam_add, sx_eX, sx_eX]),
    param_substitution_pair be _ _ (MvPowerSeries.X 0) (MvPowerSeries.X 1) (sx_cX 0) (sx_cX 1) (sx_cX 0) (sx_cX 1) (sx_eX 0) (sx_eX 1),
    param_substitution_pair be _ _ (MvPowerSeries.X 0) (MvPowerSeries.X 2) (sx_cX 0) (sx_cX 2) (sx_cX 0) (sx_cX 2) (sx_eX 0) (sx_eX 2)]
    at h1
  have h2 := integralExp_rename p (![2, 0, 1] : Fin 3 → Fin 3) h1
  have hb : MvPowerSeries.HasSubst (fun k : Fin 3 =>
      (MvPowerSeries.X ((![2, 0, 1] : Fin 3 → Fin 3) k) : MvPowerSeries (Fin 3) (K0 p))) := th_ren_hasSubst _
  rw [th_ren_sub, th_ren_sub] at h2
  unfold ren at h2
  rw [sx_subst_pair hb (sx_cX 0) (sx_law_const hF _ _ (sx_cX 1) (sx_cX 2)),
    sx_subst_pair hb (sx_cX 1) (sx_cX 2), sx_subst_pair hb (sx_cX 0) (sx_cX 1), sx_subst_pair hb (sx_cX 0) (sx_cX 2),
    MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb] at h2
  refine equiv_zero_of_integralExp p ?_
  unfold d1 in3
  rw [sx_subst_swap (sx_law_const hF _ _ (sx_cX 0) (sx_cX 1)) (sx_cX 2), sx_subst_swap (sx_cX 0) (sx_cX 2),
    sx_subst_swap (sx_cX 1) (sx_cX 2)]
  exact h2
end Formalism.MainNotions.FormalGroupSystem.Pf
