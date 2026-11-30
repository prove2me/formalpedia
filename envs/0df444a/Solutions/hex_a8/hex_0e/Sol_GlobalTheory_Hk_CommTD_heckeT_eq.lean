-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.heckeT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:17.653101+00:00
-- url     : https://prove2.me/submissions/ef2408de-b732-4f59-b07e-ee92a5f00553

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_2d.hex_06.Thm_GlobalTheory_Hk_CommTD_repG_none
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_Hk_CommTD_slash_diag
import Theorems.hex_38.hex_f9.Thm_GlobalTheory_Hk_CommTD_slash_tri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {q : ℕ} (hq : 0 < q) (k : ℤ) (w : SL(2, ℤ)) (g : ℍ → ℂ) :
    heckeT k q w g = ∑ x : Option (Fin q), g ∣[k] repG hq w x := by
  rw [Fintype.sum_option, heckeT, repG_none, SlashAction.slash_mul, ← SL_slash, slash_diag, add_comm]
  congr 1
  funext z
  rw [Finset.sum_apply]
  simp only [slash_tri]
  rw [uOp, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun b : ℕ => g (ofComplex (((z : ℂ) + b) / q)))]
end GlobalTheory.Hk.CommTD
