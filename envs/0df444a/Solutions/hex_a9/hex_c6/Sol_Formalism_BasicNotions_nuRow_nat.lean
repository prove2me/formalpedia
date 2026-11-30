-- Prove2me | solution 1 for Formalism.BasicNotions.nuRow_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:28:17.383204+00:00
-- url     : https://prove2.me/submissions/a2d9c147-20a3-4260-b5c2-ee9d01879c7a

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_11.hex_d2.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_int
import Theorems.hex_fc.hex_a9.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_pos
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
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r : ℕ) (hr : r < D.R.N i) :
    ∃ n : ℕ, 1 ≤ n ∧ DV.nuRow D u (i + 1) τ r = n := by
  obtain ⟨z, hz⟩ := RowWeightLemmas.nuRow_int D u i hi τ r hr
  have hpos := RowWeightLemmas.nuRow_pos D u i hi τ r hr
  rw [hz] at hpos
  have hz0 : 0 < z := by exact_mod_cast hpos
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hz]
  have : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by rw [Int.toNat_of_nonneg hz0.le]
  exact_mod_cast this.symm
end Formalism.BasicNotions
