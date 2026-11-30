-- Prove2me | solution 1 for GlobalTheory.CycRoots.assoc_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:10.526896+00:00
-- url     : https://prove2.me/submissions/898237c0-0307-4ec9-9080-d8f83ffc4a5a

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_CycRoots_lvl_eq_prod
import Theorems.hex_5c.hex_8f.Thm_GlobalTheory_CycRoots_assoc_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots
namespace GlobalTheory.CycRoots
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] (ζ : O)
    (hζ : IsPrimitiveRoot ζ l) : Associated ((ζ - 1) ^ (l - 1)) (l : O) := by
  have h := congrArg constantCoeff (lvl_eq_prod ζ hζ)
  have h1 : constantCoeff (lvl l O 0) = (l : O) := by simp [lvl]
  rw [h1, map_prod] at h
  rw [h]
  have : (ζ - 1) ^ (l - 1) = ∏ _b ∈ (Finset.univ : Finset (ZMod l)).erase 0, (ζ - 1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [this]
  refine Associated.prod _ _ _ fun b hb => ?_
  rw [map_sub, constantCoeff_X, constantCoeff_C, zero_sub]
  exact (assoc_val ζ hζ b (Finset.ne_of_mem_erase hb)).neg_right
end GlobalTheory.CycRoots
