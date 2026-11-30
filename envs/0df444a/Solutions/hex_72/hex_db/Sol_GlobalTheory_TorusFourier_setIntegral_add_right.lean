-- Prove2me | solution 1 for GlobalTheory.TorusFourier.setIntegral_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:35:02.971159+00:00
-- url     : https://prove2.me/submissions/d1583189-ffeb-448a-843f-546208c92167

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution {Γ : AddSubgroup W} [Countable Γ] {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) {g : W → ℂ} (hg : ∀ l ∈ Γ, ∀ x, g (x + l) = g x)
    (a : W) : ∫ x in D, g (x + a) ∂μ = ∫ x in D, g x ∂μ := by
  have h1 := hD.setIntegral_eq (hD.vadd_of_comm a) (f := g) fun l x => by
    have := hg l l.2 x
    rw [add_comm] at this
    exact this
  rw [h1]
  have h2 := (measurePreserving_vadd a μ).setIntegral_image_emb
    (measurableEmbedding_const_vadd a) g D
  rw [show a +ᵥ D = (fun x => a +ᵥ x) '' D from rfl, h2]
  simp only [vadd_eq_add, add_comm]
end GlobalTheory.TorusFourier
