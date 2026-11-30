-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.pStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:50:26.21426+00:00
-- url     : https://prove2.me/submissions/cd068e92-13c8-437d-8302-702b5a122a6f

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport
import Theorems.hex_77.hex_79.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_mat_padL
import Theorems.hex_b2.hex_ee.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_mat_eL
import Theorems.hex_a4.hex_aa.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_eq
import Theorems.hex_fa.hex_ad.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_conjTranspose
import Theorems.hex_47.hex_be.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_mul
import Theorems.hex_41.hex_57.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_coe_stab
import Theorems.hex_f8.hex_12.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_compCLM_comp
import Theorems.hex_6e.hex_e1.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_posDef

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
theorem _root_.solution : PStab := by
  intro L _ _ n N q hnN ω hω g h hh
  let g' : Gp L N := fun w => stab ℂ n N hnN (g w)
  have hg' : ∀ w, (((g' w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      padMat ℂ (((g w)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := fun w => by
    show (((stab ℂ n N hnN (g w))⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [← map_inv, coe_stab]
  have hpadM : ∀ Y : Matrix (Fin n) (Fin n) ℂ, (padM Y : Matrix (Fin N) (Fin N) ℂ) =
      padMat ℂ Y - padMat ℂ (0 : Matrix (Fin n) (Fin n) ℂ) := fun Y => by
    rw [padMat_eq Y, add_sub_cancel_right]
  have hJ : padL n N (actL g h) + eL n N = actL g' (padL n N h + eL n N) := HS_ext fun w => by
    rw [mat_add, mat_actL, mat_add, mat_padL, mat_padL, mat_eL, mat_actL, hg', ← padMat_eq (mat h w),
      padMat_conjTranspose, ← padMat_mul hnN, ← padMat_mul hnN, ← padMat_eq]
  have hP : (padL n N).comp (actL g) = (actL g').comp (padL (L := L) n N) := by
    ext1 Y
    apply HS_ext
    intro w
    simp only [ContinuousLinearMap.comp_apply]
    rw [mat_padL, mat_actL, mat_actL, mat_padL, hg', hpadM, hpadM, Matrix.mul_sub, Matrix.sub_mul,
      padMat_conjTranspose, ← padMat_mul hnN, ← padMat_mul hnN, ← padMat_mul hnN, ← padMat_mul hnN,
      Matrix.mul_zero, Matrix.zero_mul]
  have hpos : padL n N h + eL n N ∈ Pos L N := fun w => by
    rw [mat_add, mat_padL, mat_eL, ← padMat_eq]
    exact padMat_posDef hnN (hh w)
  show ((ω (padL n N (actL g h) + eL n N)).compContinuousLinearMap (padL n N)).compContinuousLinearMap
      (actL g) = (ω (padL n N h + eL n N)).compContinuousLinearMap (padL n N)
  rw [hJ, compCLM_comp, hP, ← compCLM_comp, hω g' _ hpos]
end PositivityTheory.KB.BlockInvariants
