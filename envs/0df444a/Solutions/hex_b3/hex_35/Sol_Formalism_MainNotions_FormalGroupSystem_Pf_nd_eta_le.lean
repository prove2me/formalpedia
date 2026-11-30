-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nd_eta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:58.619877+00:00
-- url     : https://prove2.me/submissions/a91c910d-31f8-4d7a-9852-ebf8692bdbe3

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_3d.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_k_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hS : Formalism.MainNotions.SizesAt L) : L.etaSz ≤ L.sc.a := by
  unfold Formalism.MainNotions.SizesAt at hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hE, -⟩ := hS
  unfold Formalism.MainNotions.SizeEta at hE
  have h2 := hE.2.1
  have hx : (1 : ℝ) ≤ L.sc.x := nd_x_ge
  have hb : 0 ≤ L.sc.b := by unfold Scale.b; exact (Real.exp_pos _).le
  have ht : (1 : ℝ) ≤ (D.R.t : ℝ) := by
    have := D.R.rank_add_five_le
    have h : 1 ≤ D.R.t := by omega
    exact_mod_cast h
  have hf : (1 : ℝ) ≤ (D.R.f : ℝ) := by
    have := D.R.two_le_m
    have := D.R.m_le_f
    have h : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; omega
    exact_mod_cast h
  have hk : (1 : ℝ) ≤ (D.R.k : ℝ) := by have := nd_k_ge (D := D); linarith
  have hd : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hf) (one_le_pow₀ hk)
  calc L.etaSz ≤ _ := h2
    _ ≤ L.sc.b := div_le_self hb hd
    _ ≤ L.sc.a := by unfold Scale.a; exact le_mul_of_one_le_left hb hx
end Formalism.MainNotions.FormalGroupSystem.Pf
