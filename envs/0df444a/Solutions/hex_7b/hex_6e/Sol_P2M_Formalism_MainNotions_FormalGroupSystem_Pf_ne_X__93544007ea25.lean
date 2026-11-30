-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FormalGroupSystem_Pf_ne_X__93544007ea25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:02.90813+00:00
-- url     : https://prove2.me/submissions/a42cda97-0d53-4c7f-8452-6accaaece715

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Theorems.hex_73.hex_42.Thm_Formalism_BasicNotions_Scale_x_pos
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
theorem _root_.solution (hS : Formalism.MainNotions.SizesAt L) (hk : D.R.k ≤ Formalism.MainNotions.G.rG L.sc) : L.sc.X' ≤ ne_CX := by
  have hx := L.sc.one_lt_alt
  have he := L.sc.eps_pos
  have he2 := L.sc.eps_lt
  have hK := hS.2.2.1.1
  have h1 : L.sc.x ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps - Formalism.MainNotions.szTh L) :=
    Real.self_le_rpow_of_one_le hx.le (by unfold Formalism.MainNotions.szTh; linarith)
  have h2 : (D.R.k : ℝ) ≤ (Formalism.MainNotions.G.rG L.sc : ℝ) := by exact_mod_cast hk
  have h3 : (Formalism.MainNotions.G.rG L.sc : ℝ) ≤ 8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps + 2 := by
    unfold Formalism.MainNotions.G.rG Formalism.MainNotions.G.KG
    have := Nat.ceil_lt_add_one (a := 8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps)
      (div_nonneg (by unfold Formalism.MainNotions.G.hG; linarith) he.le)
    push_cast
    linarith
  have h4 : L.sc.x * L.sc.eps ≤ 34 := by
    have h5 : L.sc.x ≤ 8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps + 2 := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 he.le
    have h7 : (8 * (Formalism.MainNotions.G.hG L.sc + 2) / L.sc.eps + 2) * L.sc.eps = 8 * (Formalism.MainNotions.G.hG L.sc + 2) + 2 * L.sc.eps := by
      field_simp
    rw [h7] at h6
    unfold Formalism.MainNotions.G.hG at h6
    linarith
  unfold Scale.X' ne_CX
  apply Real.exp_le_exp.2
  rw [Real.rpow_def_of_pos L.sc.x_pos]
  apply Real.exp_le_exp.2
  have h8 : Real.log L.sc.x ≤ L.sc.x := by
    have := Real.log_le_sub_one_of_pos L.sc.x_pos
    linarith
  have h9 := mul_le_mul_of_nonneg_right h8 (by linarith : (0 : ℝ) ≤ L.sc.eps / 3)
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
