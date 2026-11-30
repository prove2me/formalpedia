-- Prove2me | solution 1 for CompanionTheory.D.Inhab.TypeHW.res_capRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:32:06.49205+00:00
-- url     : https://prove2.me/submissions/dcf72653-225a-4bcf-a3f6-2fc52130bd56

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Theorems.hex_1f.hex_ba.Thm_CompanionTheory_D_Inhab_TypeHW_res_coe
import Theorems.hex_d2.hex_e2.Thm_CompanionTheory_D_Inhab_TypeHW_res_isRepW
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_88.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx8_dRep_intertwine
import Theorems.hex_08.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_InU
import Theorems.hex_fd.hex_07.Thm_Formalism_FourierDecayAlt_P_Qx8_qmF_intertwine
import Theorems.hex_5a.hex_00.Thm_Formalism_FourierDecayAlt_P_Qx8_rep_hasDeriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeHW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
namespace CompanionTheory.D.Inhab.TypeHW
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {S : Submodule ℂ W} {π : Mx k r → (W →L[ℂ] W)}
    (hπ : IsRepW k r z π) (hS : ∀ h ∈ UWset k r z, ∀ v ∈ S, π h v ∈ S) {m : ℕ}
    {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} (hB : IsFrameOf k r [z] Bs) (w : ℂ) (v : S) :
    ((capRep k r (res S π) Bs w v : S) : W) = capRep k r π Bs w v := by
  have hR := res_isRepW hπ hS
  unfold capRep
  refine Qx8.qmF_intertwine _ _ S.subtype ?_ _ _ _ v
  intro a b v
  have hU := Qx8.frame_InU hB (z := z) (by simp) a b
  show S.subtypeL (dRep (res S π) _ v + Complex.I • dRep (res S π) _ v) =
    dRep π _ (S.subtypeL v) + Complex.I • dRep π _ (S.subtypeL v)
  rw [map_add, map_smul]
  congr 1
  · exact Qx8.dRep_intertwine S.subtypeL (Qx8.rep_hasDeriv hR.1 hR.2 hU.1 v) fun t => res_coe (hS _ (hU.1 t)) v
  · congr 1
    exact Qx8.dRep_intertwine S.subtypeL (Qx8.rep_hasDeriv hR.1 hR.2 hU.2 v) fun t => res_coe (hS _ (hU.2 t)) v
end CompanionTheory.D.Inhab.TypeHW
