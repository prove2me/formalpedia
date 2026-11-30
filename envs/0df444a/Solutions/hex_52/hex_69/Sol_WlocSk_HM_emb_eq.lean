-- Prove2me | solution 1 for WlocSk.HM.emb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:27:23.614264+00:00
-- url     : https://prove2.me/submissions/39e28edb-7123-4b60-b9ea-48eb47a279cf

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_3a.hex_c0.Thm_WlocSk_HM_wI_midx
import Theorems.hex_eb.hex_a1.Thm_WlocSk_HM_emb_out_col
import Theorems.hex_b9.hex_84.Thm_WlocSk_HM_emb_out_row
import Theorems.hex_1d.hex_b9.Thm_WlocSk_HM_emb_mid
import Theorems.hex_65.hex_77.Thm_WlocSk_HM_Em_mul_mid
import Theorems.hex_ec.hex_fd.Thm_WlocSk_HM_Em_mul_out
import Theorems.hex_4f.hex_09.Thm_WlocSk_HM_mul_EmT_mid
import Theorems.hex_ed.hex_50.Thm_WlocSk_HM_mul_EmT_out
import Theorems.hex_86.hex_9c.Thm_Formalism_FourierDecayAlt_P_B2x3_Em_mul_mid
import Theorems.hex_51.hex_86.Thm_Formalism_FourierDecayAlt_P_B2x3_Em_mul_out
import Theorems.hex_4c.hex_43.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mid
import Theorems.hex_0f.hex_c6.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_out_col
import Theorems.hex_f2.hex_31.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_out_row
import Theorems.hex_c0.hex_65.Thm_Formalism_FourierDecayAlt_P_B2x3_mul_EmT_mid
import Theorems.hex_c2.hex_37.Thm_Formalism_FourierDecayAlt_P_B2x3_mul_EmT_out
import Theorems.hex_12.hex_2c.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_midx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    embWb k r μ = Em k r * μ * (Em k r)ᵀ + (1 - Em k r * (Em k r)ᵀ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  by_cases hj : mid k r j
  · rw [mul_EmT_mid _ j i hj, mul_EmT_mid _ j i hj]
    by_cases hi : mid k r i
    · rw [Em_mul_mid _ i _ hi, emb_mid μ i j hi hj]
      have : Em k r i (midx hj) = if i = j then 1 else 0 := by rw [Em, wI_midx hj]
      rw [this, sub_self, add_zero]
    · rw [Em_mul_out _ i _ hi, emb_out_row μ i j hi]
      have : Em k r i (midx hj) = if i = j then 1 else 0 := by rw [Em, wI_midx hj]
      rw [this, sub_self, add_zero, if_neg (fun h => hi (by rw [h]; exact hj))]
  · rw [mul_EmT_out _ j i hj, mul_EmT_out _ j i hj, emb_out_col μ i j hj]
    ring
end WlocSk.HM
