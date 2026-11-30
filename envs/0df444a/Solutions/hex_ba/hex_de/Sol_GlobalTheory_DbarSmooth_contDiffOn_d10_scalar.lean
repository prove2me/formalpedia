-- Prove2me | solution 1 for GlobalTheory.DbarSmooth.contDiffOn_d10_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:26:58.499983+00:00
-- url     : https://prove2.me/submissions/3571badf-ae00-4224-b7e5-c480b2d2593e

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DbarSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.DbarSmooth
theorem _root_.solution {U : Set (Pt E g)} (hU : IsOpen U) {f : Pt E g → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (v : Pt E g) : ContDiffOn ℝ ∞ (fun Q => d10 f Q v) U := by
  have hd : ContDiffOn ℝ ∞ (fun Q => fderiv ℝ f Q) U := hf.fderiv_of_isOpen hU (by simp)
  unfold d10
  exact ((hd.clm_apply contDiffOn_const).sub
    ((hd.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul _
end GlobalTheory.DbarSmooth
