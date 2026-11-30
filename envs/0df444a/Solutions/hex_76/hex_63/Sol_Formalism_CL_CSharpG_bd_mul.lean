-- Prove2me | solution 1 for Formalism.CL.CSharpG.bd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:24:28.137113+00:00
-- url     : https://prove2.me/submissions/7e2d1ec2-0e43-4599-bd99-37c2120b4c19

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_53.hex_01.Thm_Formalism_CL_CSharpG_p_pos
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution {α c d : ℝ} {f g : PowerSeries ℚ_[p]} (hf : Bd p α c f) (hg : Bd p α d g) :
    Bd p α (c + d) (f * g) := by
  intro b
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rp_pos _).le
  intro x hx
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ (p:ℝ) ^ (α * x.1 + c) * (p:ℝ) ^ (α * x.2 + d) :=
        mul_le_mul (hf _) (hg _) (norm_nonneg _) (rp_pos _).le
    _ = (p:ℝ) ^ (α * b + (c + d)) := by
        rw [← Real.rpow_add p_pos, ← hx]; congr 1; push_cast; ring
end Formalism.CL.CSharpG
