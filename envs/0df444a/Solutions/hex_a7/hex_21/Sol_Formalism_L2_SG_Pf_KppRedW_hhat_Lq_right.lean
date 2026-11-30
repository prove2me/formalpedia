-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppRedW.hhat_Lq_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:43:25.410469+00:00
-- url     : https://prove2.me/submissions/0b2d8db7-a228-47af-8927-fa3623580736

import Mathlib
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Theorems.hex_f5.hex_51.Thm_Formalism_L2_SG_Pf_KppRedW_iE_mem
import Theorems.hex_fc.hex_6c.Thm_Formalism_L2_SG_Pf_KppRedW_Wq_mul
import Theorems.hex_07.hex_0e.Thm_P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241
import Theorems.hex_61.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_iE_int
import Theorems.hex_b1.hex_de.Thm_PIW_AdelClassFin_DictGen_iv_mem
import Theorems.hex_76.hex_7d.Thm_PIW_AdelClassFin_dual_hat_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppRedW
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA
variable (I : AutInst)
variable (w : HeightOneSpectrum (𝓞 I.E))
variable {I w}
namespace Formalism.L2.SG.Pf.KppRedW
theorem _root_.solution {u : Fin I.n → I.E ⊗[I.F] Af I.F} (hu : u ∈ I.Lf) {v : Fin I.n → I.E ⊗[I.F] Af I.F}
    (hv : v ∈ Lq I w) : hhat I u v ∈ Wq I w := by
  have hgen : ∀ l ∈ wLat0 I w, hhat I u (iv I l) ∈ Wq I w := by
    intro l hl
    unfold wLat0 at hl
    induction hl using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, y, hy, rfl⟩ := hz
      rw [DictLat.iv_smulE, DictLat.hhat_smul_right]
      exact Wq_mul' (iE_mem ha) (dual_hat_integral I u hu _ (DictLat.iv_mem I hy))
    | zero => rw [DictLat.iv_zero, DictLat.hhat_zero_right]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [DictLat.iv_add, DictLat.hhat_add_right]; exact add_mem hz hz'
    | smul o z _ hz =>
      rw [DictLat.iv_smulO, DictLat.hhat_smul_right]
      exact Wq_mul hz (iE_int I o)
  unfold Lq lamAf at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hz
    exact hgen l hl
  | zero => rw [DictLat.hhat_zero_right]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [DictLat.hhat_add_right]; exact add_mem hz hz'
  | smul r z _ hz =>
    show hhat I u ((r : I.E ⊗[I.F] Af I.F) • z) ∈ Wq I w
    rw [DictLat.hhat_smul_right]
    exact Wq_mul hz r.2
end Formalism.L2.SG.Pf.KppRedW
