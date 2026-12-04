-- Prove2me | solution 1 for Formalism.L2.Col.nd_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:51.219164+00:00
-- url     : https://prove2.me/submissions/dc53981d-27de-49b0-a333-eedb4facbb7a

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_49.hex_12.Thm_Formalism_L2_Col_exampleParameter_weight_bounds
import Theorems.hex_5c.hex_a8.Thm_Formalism_L2_Col_ndX_f
import Theorems.hex_2f.hex_98.Thm_Formalism_L2_Col_ndPr_alt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_34.Thm_Formalism_L2_Col_spread_shiftW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
namespace Formalism.L2.Col
theorem _root_.solution : Sizes ndPr ndW 100 where
  g_big := by
    rw [ndX_f]
    exact Fin.forall_fin_two.2 ⟨(by norm_num : 2 * 1 * 8 < 29 - 1), (by norm_num : 2 * 1 * 8 < 37 - 1)⟩
  T_gt := by
    intro u
    rw [ndPr_alt]
    norm_num
  a_gt := by
    rw [ndX_f]
    have h2 : Examples₂.R0.N Examples₂.R0.m = 40 := rfl
    rw [h2]
    norm_num
  spread_le := by
    intro u j hj τ
    unfold Wts.lamTrue
    rw [spread_shiftW]
    have key : (Examples₂.lamOf Examples₂.hc0 j).spread ≤ 200 := by
      have hN : ((Examples₂.R0.N j : ℕ) : ℤ) ≤ 40 := by
        have h1 : Examples₂.R0.N j ≤ Examples₂.R0.N Examples₂.R0.m := Examples₂.N_mono hj
        have h2 : Examples₂.R0.N Examples₂.R0.m = 40 := rfl
        rw [h2] at h1
        exact_mod_cast h1
      unfold DomWeight.spread
      split_ifs with h
      · have h1 := (exampleParameter_weight_bounds j hj ⟨0, h⟩).2
        have h2 := (exampleParameter_weight_bounds j hj ⟨Examples₂.R0.N j - 1, by omega⟩).1
        linarith
      · norm_num
    have key' : ((ndW.lamN u j τ).spread : ℝ) ≤ 200 := by exact_mod_cast key
    linarith
end Formalism.L2.Col
