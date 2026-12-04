-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.htInf_colGL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:19:00.619603+00:00
-- url     : https://prove2.me/submissions/42321a77-b62b-4783-b8a1-556ef4a966ea

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslate
import Theorems.hex_99.hex_f9.Thm_GlobalTheory_JSW_MirCinf_compGL_colGL
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_0d.hex_c5.Thm_GlobalTheory_JSW_htGL_colGL_le
import Theorems.hex_15.hex_7a.Thm_GlobalTheory_JSW_htGL_pos
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.JSW.MirCinf
theorem _root_.solution (r : ℕ) (ξ : Fin n → Cinf E) :
    htInf (colGL r ξ) ≤ (1 + 2 * (n : ℝ) ^ 2 * (1 + ‖ξ‖)) ^ Fintype.card (InfinitePlace E) := by
  unfold htInf
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun w _ => (htGL_pos _).le) fun w _ => ?_
  change htGL (compGL w (colGL r ξ)) ≤ _
  rw [compGL_colGL]
  refine (htGL_colGL_le r _).trans ?_
  have : ‖(fun i => ξ i w : Fin n → ℂ)‖ ≤ ‖ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2 fun i => (norm_le_pi_norm (ξ i) w).trans (norm_le_pi_norm ξ i)
  have h0 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by positivity
  nlinarith
end GlobalTheory.JSW.MirCinf
