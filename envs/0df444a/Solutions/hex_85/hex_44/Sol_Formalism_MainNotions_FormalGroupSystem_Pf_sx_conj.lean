-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:28.35323+00:00
-- url     : https://prove2.me/submissions/9defb161-7aeb-450c-bc0d-a4abb88882fc

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_b0.hex_79.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_root
import Theorems.hex_46.hex_73.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_lgF_subst_C_mul
import Theorems.hex_55.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_param_substitution_pair
import Theorems.hex_3b.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_cX
import Theorems.hex_b4.hex_96.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_eX
import Theorems.hex_85.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_inParam_C_mul
import Theorems.hex_39.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_inParam_X
import Theorems.hex_fb.hex_90.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_logF_eq
import Theorems.hex_bf.hex_2b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_simeq_of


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
theorem _root_.solution {be : MvPowerSeries (Fin 2) (K0 p)} (h : BeProp p be) (ζ : K0 p) (hζ : ζ ^ (p ^ 2 - 1) = 1) :
    Formalism.InvariantFactorPaths.G7.Simeq (MvPowerSeries.subst ![MvPowerSeries.C ζ * (MvPowerSeries.X 0 :
                MvPowerSeries (Fin 2) (K0 p)), MvPowerSeries.X 1] (inParam p be))
              (MvPowerSeries.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (K0 p)),
                MvPowerSeries.C (ζ ^ p) * MvPowerSeries.X 1] (inParam p be)) := by
  obtain ⟨w, hw, hw2, hwp⟩ := sx_root ζ hζ
  have hζp : (ζ ^ p) ^ (p ^ 2 - 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hc : ∀ (z : K0 p) (i : Fin 2), MvPowerSeries.constantCoeff
      (MvPowerSeries.C z * (MvPowerSeries.X i : MvPowerSeries (Fin 2) (K0 p))) = 0 := by
    intro z i; rw [map_mul, sx_cX, mul_zero]
  have hl : ∀ (z : K0 p) (i : Fin 2), z ^ (p ^ 2 - 1) = 1 →
      PowerSeries.subst (MvPowerSeries.C z * (MvPowerSeries.X i : MvPowerSeries (Fin 2) (K0 p))) (logF p) =
        inParam p (MvPowerSeries.C z * MvPowerSeries.X i) := by
    intro z i hz
    rw [sx_inParam_C_mul, sx_inParam_X, sx_logF_eq,
      Formalism.InvariantFactorPaths.G7.FormalGroupLaws.lgF_subst_C_mul hz hp.out.two_le _ (sx_cX i)]
    unfold sx_lX
    rw [sx_logF_eq]
  have h0 := h.conj w hw2
  have h1 : Simeq p (sub2 p be (MvPowerSeries.C ζ * MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 2) (K0 p))
      (sub2 p be (MvPowerSeries.X 0) (MvPowerSeries.C (ζ ^ p) * MvPowerSeries.X 1)) := by
    rw [← hwp, ← hw]
    exact h0
  have h2 := sx_simeq_of p h1
  rw [param_substitution_pair be _ _ (MvPowerSeries.C ζ * MvPowerSeries.X 0) (MvPowerSeries.X 1) (hc ζ 0) (sx_cX 1) (hc ζ 0) (sx_cX 1)
      (hl ζ 0 hζ) (sx_eX 1),
    param_substitution_pair be _ _ (MvPowerSeries.X 0) (MvPowerSeries.C (ζ ^ p) * MvPowerSeries.X 1) (sx_cX 0) (hc _ 1) (sx_cX 0) (hc _ 1)
      (sx_eX 0) (hl _ 1 hζp)] at h2
  exact h2
end Formalism.MainNotions.FormalGroupSystem.Pf
