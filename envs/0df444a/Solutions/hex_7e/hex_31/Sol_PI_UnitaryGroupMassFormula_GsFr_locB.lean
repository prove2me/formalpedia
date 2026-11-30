-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.locB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:40:33.036736+00:00
-- url     : https://prove2.me/submissions/ce80bfa1-06d7-4403-9410-110fbc8fd850

import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Theorems.hex_67.hex_99.Thm_PI_UnitaryGroupMassFormula_GsFr_locB_core
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_ea.hex_08.Thm_PI_UnitaryGroupMassFormula_GsFr_bvec_eI_mid
import Theorems.hex_ff.hex_07.Thm_PI_UnitaryGroupMassFormula_GsFr_bvec_esI_mid
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct
import Theorems.hex_d4.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_out_wb
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm
import Theorems.hex_c0.hex_06.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_fix
import Theorems.hex_02.hex_6a.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_mulVec
import Theorems.hex_da.hex_27.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution : LocB := by
  intro k r z z' hk hr hz hz' D0 g₀ hg₀ hG₀
  have Wz' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z'
  by_cases h : (herm (Hpk k r) D0.nu' (omS k r z z' g₀)).re ≤ 0
  · exact locB_core hz hz' D0.nu' D0.nu' 1 D0.nu'_unit D0.nu'_mem Wz'.one_mem (one_mulVec _) hg₀ hG₀ h
  · have hS : qr (Hpk k r) D0.nu' (1 / 2) ∈ UWset k r z' := by
      refine ⟨qr_uh _ hH_ct _ (by norm_num) (by rw [D0.nu'_unit, star_div₀, star_one, star_ofNat]; norm_num),
        fun a => ⟨qr_fix _ _ (herm_out_wb (bvec_eI_mid a) D0.nu'_mem.1),
          qr_fix _ _ (herm_out_wb (bvec_esI_mid a) D0.nu'_mem.1)⟩, qr_fix _ _ ?_⟩
      rw [hm_symm _ hH_ct D0.nu' z', D0.nu'_mem.2, star_zero]
    refine locB_core hz hz' D0.nu' ((-1 : ℂ) • D0.nu') (qr (Hpk k r) D0.nu' (1 / 2)) ?_ ?_ hS ?_ hg₀ hG₀ ?_
    · rw [hm_smul_l, hm_smul_r, D0.nu'_unit]; norm_num
    · exact ⟨fun i hi => by simp [D0.nu'_mem.1 i hi], by rw [hm_smul_l, D0.nu'_mem.2, mul_zero]⟩
    · rw [qr_mulVec, D0.nu'_unit]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [hm_smul_l, neg_one_mul, Complex.neg_re]
      linarith [not_le.1 h]
end PI.UnitaryGroupMassFormula.GsFr
