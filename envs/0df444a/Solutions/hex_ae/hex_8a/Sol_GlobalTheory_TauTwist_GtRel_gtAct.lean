-- Prove2me | solution 1 for GlobalTheory.TauTwist.GtRel.gtAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:29.912078+00:00
-- url     : https://prove2.me/submissions/47c3b1f3-712e-4822-a424-cbd69f91e3d6

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {ψ : PsiFam D} {hψ : ∀ χ, (ψ χ).IsGen}
  {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
open GlobalTheory.TauTwist.GtRel
variable {g g₁ g₂ g₃ : GtPtF D F} {g' g₁' g₂' g₃' : GtPtF (withPsi D ψ hψ) F} {a a₁ a₂ a₃ : D.X → Fˣ}
namespace GlobalTheory.TauTwist.GtRel
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] [Module O D.X] {oa : D.OAct O} {oa' : (withPsi D ψ hψ).OAct O}
    (ho : oa'.onB = oa.onB) {x : O} (h₁ : GtRel g₁ g₁' a₁) (h₂ : GtRel g₂ g₂' a₂) (ha : ∀ χ, a₂ χ = a₁ (star x • χ))
    (h : GtAct oa x g₁ g₂) : GtAct oa' x g₁' g₂' := by
  obtain ⟨B, c₁, c₂⟩ := oa'
  obtain rfl : B = oa.onB := ho
  refine ⟨h₂.1.trans (h.1.trans (congrArg (· ≫ oa.onB.act x) h₁.1.symm)), fun u hu u₀ χ =>
    corr_of_val D.P.isLB fun y J hJ => ?_⟩
  have e := (val_mul hJ _ _ _).symm.trans (val_corr hJ (h.2 u hu u₀ χ) (𝟙 _))
  rw [val_pull hJ] at e
  refine (val_mul hJ _ _ _).trans ((congrArg₂ (· * ·) (h₁.val _ _ hJ) (val_pull hJ _ _ _)).trans
    (Eq.trans ?_ (h₂.val χ _ hJ).symm))
  rw [ha, h₁.1, _root_.mul_assoc]
  exact congrArg _ e
end GlobalTheory.TauTwist.GtRel
