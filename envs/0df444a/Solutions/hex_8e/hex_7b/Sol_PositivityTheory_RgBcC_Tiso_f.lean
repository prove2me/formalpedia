-- Prove2me | solution 1 for PositivityTheory.RgBcC.Tiso_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:14:53.097679+00:00
-- url     : https://prove2.me/submissions/1d02d61d-ee1c-43d4-8e02-6260f4b98a52

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Theorems.hex_6a.hex_48.Thm_PositivityTheory_RgBcC_U_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_77.hex_97.Thm_GlobalTheory_Published_AnalyticOnUJ_clm
import Theorems.hex_47.hex_99.Thm_P2M_PositivityTheory_RgBcC_clm_mul__fb50ba1f2db3
import Theorems.hex_68.hex_7f.Thm_P2M_PositivityTheory_RgBcC_clm_one__be359d22d1ea
import Theorems.hex_2d.hex_9a.Thm_PositivityTheory_RgBcC_cjL_apply
import Theorems.hex_ba.hex_87.Thm_PositivityTheory_RgBcC_frame_zero_apply
import Theorems.hex_fd.hex_7c.Thm_PositivityTheory_RgBcC_lefT_apply
import Theorems.hex_6e.hex_4e.Thm_PositivityTheory_RgBcC_swap_rhoW_k



-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {lam : Fin n → ℤ}
namespace PositivityTheory.RgBcC
theorem _root_.solution (hu : IsUnit (sqQ lam)) (hA : Avg) (hS : SwapLaws) (v : EV n lam) : ‖lefT n lam v‖ = ‖v‖ := by
  set U := (1 : Matrix (Finset (Md n)) (Finset (Md n)) ℂ) ⊗ₖ swapJ lam
  have hU := U_mem (lam := lam) hS
  have hc : ∀ k : Matrix.unitaryGroup (Fin n) ℂ, U * fr0 lam k.1 = fr0 lam k.1 * U := by
    intro k
    rw [frame_zero_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, swap_rhoW_k hu hS k]
  have hcomm := (hA n lam).2.2.2.2 U hU hc
  have e : lefT n lam = clm lam U := by
    rw [lefT_apply, cjL_apply, ← hcomm, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  rw [e]
  apply ContinuousLinearMap.norm_map_of_mem_unitary
  rw [Unitary.mem_iff]
  have hs : star (clm lam U) = clm lam (star U) := (map_star _ U).symm
  rw [hs, ← clm_mul', ← clm_mul', Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU, clm_one']
  exact ⟨rfl, rfl⟩
end PositivityTheory.RgBcC