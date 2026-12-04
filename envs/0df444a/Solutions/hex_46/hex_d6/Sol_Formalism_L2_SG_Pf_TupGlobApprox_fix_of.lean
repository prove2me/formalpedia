-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.fix_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:00:56.643486+00:00
-- url     : https://prove2.me/submissions/4a13a4c0-4195-4950-b6a7-cfde49f113bc

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_0f.hex_13.Thm_Formalism_DoubleCosetMeasures_P_Phase_mono_mul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_24.hex_28.Thm_Formalism_L2_SG_Pf_PCount_isUp_inv
import Theorems.hex_68.hex_2c.Thm_Formalism_L2_SG_Pf_ProdEApprox_fix_cOf
import Theorems.hex_4d.hex_f6.Thm_Formalism_L2_SG_Pf_ProdEApprox_fix_pat
import Theorems.hex_af.hex_fc.Thm_Formalism_L2_SG_Pf_ProdEApprox_mono_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_56.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_up__a51701399162


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K]
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {σ : Fin n → Fin n} (hσ : ∀ a, σ (σ a) = a) {ν : Fin n → K} (hν : ∀ a, IsUnit (ν a))
    {z w : Matrix (Fin n) (Fin n) K} (hw : IsUp w) (h : z * mono σ ν * w = mono σ ν) :
    (∀ i j, σ j < σ i → z i j = 0) ∧ cOf σ ν z * w = 1 ∧ w * cOf σ ν z = 1 := by
  have hdw : IsUnit w.det := by rw [det_up' hw]; exact isUnit_one
  have e1 : z * mono σ ν = mono σ ν * w⁻¹ := by
    calc z * mono σ ν = z * mono σ ν * (w * w⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdw, Matrix.mul_one]
      _ = mono σ ν * w⁻¹ := by rw [← Matrix.mul_assoc, h]
  have hwi := isUp_inv hw
  have hpat := fix_pat hσ ν hν (fun i j hij => hwi.2 j i hij) e1
  have e2 : cOf σ ν z = w⁻¹ := by
    have e3 : mono σ ν * cOf σ ν z = mono σ ν * w⁻¹ := by rw [← fix_cOf hσ ν hν z, e1]
    ext a b
    have := congrFun (congrFun e3 (σ a)) b
    rw [mono_mul, mono_mul, hσ] at this
    exact (hν (σ a)).mul_left_cancel this
  refine ⟨hpat, ?_, ?_⟩
  · rw [e2, Matrix.nonsing_inv_mul _ hdw]
  · rw [e2, Matrix.mul_nonsing_inv _ hdw]
end Formalism.L2.SG.Pf.TupGlobApprox
