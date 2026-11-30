-- Prove2me | solution 1 for GlobalTheory.TauTwist.QkRel.qkAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:31:19.104783+00:00
-- url     : https://prove2.me/submissions/1100439f-dcbf-4673-8fdf-d8c840b377ad

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Theorems.hex_ae.hex_8a.Thm_GlobalTheory_TauTwist_GtRel_gtAct
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv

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
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ} {k : ℕ}
  {r : D.X → D.X → Fˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y)) (hr : IsRootForm O k t r)
open GlobalTheory.TauTwist.QkRel
variable {p₁ p₂ p₃ : QkPt D F k} {p₁' p₂' p₃' : QkPt (withPsi D ψ hψ) F k}
include hw ht hq hr
namespace GlobalTheory.TauTwist.QkRel
theorem _root_.solution {oa : D.OAct O} {oa' : (withPsi D ψ hψ).OAct O} (ho : oa'.onB = oa.onB) {x : O} (h₁ : QkRel r p₁ p₁')
    (h₂ : QkRel r p₂ p₂') (h : QkAct oa x p₁ p₂) : QkAct oa' x p₁' p₂' := by
  obtain ⟨q, hy, hg, he⟩ := h
  have e := qkRel_qkScale (hψ := hψ) hw ht hq hr q
  refine ⟨_, hy.trans (congrArg (x • ·) h₁.1).symm, h₁.2.gtAct ho e.2 (fun χ => ?_) hg, equiv hw ht hq hr e h₂ he⟩
  rw [hy, hr.1.bal]
end GlobalTheory.TauTwist.QkRel
