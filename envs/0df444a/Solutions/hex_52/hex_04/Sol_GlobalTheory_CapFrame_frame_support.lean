-- Prove2me | solution 1 for GlobalTheory.CapFrame.frame_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:59:08.187169+00:00
-- url     : https://prove2.me/submissions/dd3e120f-c176-4b49-906e-6c930aaf42aa

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_CapFrame_conj_single_apply
import Theorems.hex_df.hex_db.Thm_GlobalTheory_CapFrame_frame_ne_zero
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_CapFrame_frame_inv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (hg : PI.UpqRep.IsFrameW k r z g) (a b : Fin (2 * r + k + 1)) (hab : a < b)
    (h : ¬ (r ≤ a.val ∧ b.val ≤ r + k)) (i j : Fin (2 * r + k + 1))
    (hij : ¬ (i < j ∧ ¬ (r ≤ i.val ∧ j.val ≤ r + k))) :
    (g * Matrix.single a b (1 : ℂ) * g⁻¹) i j = 0 := by
  rw [conj_single_apply]
  by_contra hc
  have h1 := frame_ne_zero hg (left_ne_zero_of_mul hc)
  have h2 := frame_inv_ne_zero hg (right_ne_zero_of_mul hc)
  rw [Fin.lt_def] at hab hij
  omega
end GlobalTheory.CapFrame
