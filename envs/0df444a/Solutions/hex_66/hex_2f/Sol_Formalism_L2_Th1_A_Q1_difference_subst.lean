-- Prove2me | solution 1 for Formalism.L2.Th1.A.Q1.difference_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:55:45.749059+00:00
-- url     : https://prove2.me/submissions/55973685-53fa-447f-a496-967f45e63b38

import Definitions.hex_3c.hex_a5.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementQ
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_f0.hex_fd.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DifferenceLinearCoeff
import Theorems.hex_5c.hex_44.Thm_Formalism_L2_Th1_A_Q1_X_cc
import Theorems.hex_3c.hex_c7.Thm_Formalism_ELL_FormalGroupPointsHom_hasSubst2
import Theorems.hex_70.hex_81.Thm_Formalism_ELL_WeierstrassSubstitution_mvsubst_psubst
import Theorems.hex_21.hex_28.Thm_Formalism_L2_Th1_A_CubeR_hasSubst2
import Theorems.hex_bc.hex_4b.Thm_Formalism_L2_Th1_A_CubeR_iSer_subst_cc
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.Q1
open CubeR
local notation "cc" => MvPowerSeries.constantCoeff
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace Formalism.L2.Th1.A.Q1
theorem _root_.solution {τ : Type*} {p q : MvPowerSeries τ R} (hp : cc p = 0) (hq : cc q = 0) :
    (diff2 W).subst ![p, q]
      = MvPowerSeries.subst (![p, (iSer W).subst q] : Fin 2 → MvPowerSeries τ R) (fgl W) := by
  have hs := hasSubst2 hp hq
  unfold diff2
  rw [MvPowerSeries.subst_comp_subst_apply
    (hasSubst2 (X_cc 0) (iSer_subst_cc W (X_cc 1))) hs]
  congr 1
  funext i
  fin_cases i
  · simp [MvPowerSeries.subst_X hs]
  · simp [Fgl2.mvsubst_psubst (HasSubst.X 1) hs, MvPowerSeries.subst_X hs]
end Formalism.L2.Th1.A.Q1
