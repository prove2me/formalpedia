-- Prove2me | solution 1 for GlobalTheory.EZ.TotSq.dH_comp_dV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:14.577706+00:00
-- url     : https://prove2.me/submissions/da4dec8a-87be-4be4-9d54-475f1425920d

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDT
import Theorems.hex_f2.hex_ba.Thm_GlobalTheory_EZ_TotSq_bop_comp
import Theorems.hex_54.hex_5d.Thm_GlobalTheory_EZ_TotSq_idc_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.TotSq
namespace GlobalTheory.EZ.TotSq
theorem _root_.solution (c d : ℕ) :
    dH (c + 1) (d + 1) c (d + 1) ≫ dV c (d + 1) c d = dV (c + 1) (d + 1) (c + 1) d ≫ dH (c + 1) d c d := by
  unfold dH dV
  rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, bop_comp, smul_smul,
    idc_self, Category.id_comp, Category.comp_id]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end GlobalTheory.EZ.TotSq
