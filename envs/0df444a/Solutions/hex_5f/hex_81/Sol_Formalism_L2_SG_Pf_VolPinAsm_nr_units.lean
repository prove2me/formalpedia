-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.nr_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:35:51.43757+00:00
-- url     : https://prove2.me/submissions/e8943db3-b459-4dad-9cfb-22bb4395f1bf

import Mathlib
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_ae.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValG
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Theorems.hex_61.hex_b2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_det
import Theorems.hex_5a.hex_ac.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_ptMat_det
import Theorems.hex_aa.hex_f0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sgnM_sq
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_7d.hex_d9.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_zhatOM_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} {t : Formalism.L2.SG.TermDef.Term D u u' F0 what₂}
    {w : Point D.host.E (D.R.rS + 1)} {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} {L U : MatR D}
    (hN : NormRep t w F' L U) :
    IsUnit L.det ∧ IsUnit (Zhat F0 F'.fl).det ∧ Zhat F0 F'.fl * sgnM D.R.rS = L * ptMat w * U := by
  obtain ⟨_, _, hL, hU, hZ⟩ := hN
  have hZ1 : Zhat F0 F'.fl * sgnM D.R.rS = L * ptMat w * U := by rw [← zhatOM_eq]; exact hZ
  refine ⟨by rw [lo_det hL]; exact isUnit_one, ?_, hZ1⟩
  have hZe : Zhat F0 F'.fl = L * ptMat w * U * sgnM D.R.rS := by
    rw [← hZ1, Matrix.mul_assoc, sgnM_sq, Matrix.mul_one]
  rw [isUnit_iff_ne_zero, hZe, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, lo_det hL, up_det hU, one_mul,
    mul_one]
  refine mul_ne_zero (ptMat_det w) ?_
  intro h0
  have := congrArg Matrix.det (sgnM_sq (K := D.host.E) (r := D.R.rS))
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this
end Formalism.L2.SG.Pf.VolPinAsm
