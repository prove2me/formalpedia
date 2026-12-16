-- Prove2me | solution 2 for GlobalTheory.FlagEmb.GradedNorm.mem_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:18:12.069585+00:00
-- url     : https://prove2.me/submissions/44296d6d-4cbe-4273-b4de-4fda71717495

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.GradedNorm
open Matrix
namespace GlobalTheory.FlagEmb.GradedNorm
theorem _root_.solution {C : Type} [Field C] (W : ValuationSubring C) {m n : ℕ} (ι : Fin n → Fin m)
    (u : Matrix (Fin m) (Fin n) C) (huW : ∀ i j, u i j ∈ W)
    (hu0 : ∀ i j : Fin n, i < j → u (ι i) j = 0) (hu1 : ∀ i, u (ι i) i = 1) (y : Fin n → C)
    (hy : ∀ s, (u *ᵥ y) s ∈ W) (i : Fin n) : y i ∈ W := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h1 : y i = (u *ᵥ y) (ι i) - ∑ j ∈ Finset.univ.erase i, u (ι i) j * y j := by
      rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu1]
      ring
    rw [h1]
    refine W.toSubring.sub_mem (hy _) (W.toSubring.sum_mem fun j hj => ?_)
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · exact W.toSubring.mul_mem (huW _ _) (ih j h)
    · rw [hu0 _ _ h, zero_mul]
      exact W.toSubring.zero_mem
end GlobalTheory.FlagEmb.GradedNorm
