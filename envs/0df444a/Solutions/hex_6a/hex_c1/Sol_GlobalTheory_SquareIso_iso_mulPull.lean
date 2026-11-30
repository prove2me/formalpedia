-- Prove2me | solution 1 for GlobalTheory.SquareIso.iso_mulPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:09.725643+00:00
-- url     : https://prove2.me/submissions/e58ddacf-25db-4dfe-8a43-9c0c3d11d049

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_d5.hex_9b.Thm_GlobalTheory_SquareIso_transl_mulN
import Theorems.hex_8e.hex_82.Thm_GlobalTheory_SquareIso_mulN_mem
import Theorems.hex_12.hex_62.Thm_GlobalTheory_SquareIso_differentiable_mulN
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable {B U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
  {j₁ j₂ j₃ j₁' j₂' : Fl g → Pt E g → ℂ} {φ ψ : Pt E g → ℂ}
namespace GlobalTheory.SquareIso
theorem _root_.solution (n : ℤ) (h : IsBundleIso B τ (stdLat g) j₁ j₂ φ) :
    IsBundleIso B τ (stdLat g) (mulPullFactor n j₁) (mulPullFactor n j₂)
      (fun P => φ (mulN n P)) := by
  refine ⟨h.1.comp (differentiable_mulN n).differentiableOn fun P hP => mulN_mem n hP,
    fun P hP => h.2.1 _ (mulN_mem n hP), fun l hl P hP => ?_⟩
  simp only [mulPullFactor]
  rw [← transl_mulN]
  exact h.2.2 _ (Submodule.smul_mem _ n hl) _ (mulN_mem n hP)
end GlobalTheory.SquareIso
