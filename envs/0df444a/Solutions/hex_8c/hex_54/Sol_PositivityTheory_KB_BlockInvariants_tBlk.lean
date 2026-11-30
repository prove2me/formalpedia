-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.tBlk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:37.247014+00:00
-- url     : https://prove2.me/submissions/86938e23-9797-4c26-80b1-1bf48e05a44b

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport
import Theorems.hex_53.hex_6a.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_mat_one
import Theorems.hex_ea.hex_8d.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_kr_map
import Theorems.hex_8f.hex_78.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_kr_conjTranspose
import Theorems.hex_41.hex_df.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_kr_mul
import Theorems.hex_c7.hex_29.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_coe_emb_inv
import Theorems.hex_2e.hex_69.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_coe_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open BlockSumPreservesCone
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : TBlk := by
  intro L _ _ d n γ
  apply HS_ext
  intro w
  show mat (actL (emb L (d * n) (psi (𝓞 L) d n γ)) (one L (d * n)).1) w =
    kr d (mat (actL (emb L n γ) (one L n).1) w)
  rw [mat_actL, mat_actL, coe_emb_inv, coe_emb_inv, ← map_inv, coe_psi, kr_map, mat_one, mat_one,
    kr_conjTranspose]
  simp only [Matrix.mul_one]
  rw [kr_mul]
end PositivityTheory.KB.BlockInvariants
