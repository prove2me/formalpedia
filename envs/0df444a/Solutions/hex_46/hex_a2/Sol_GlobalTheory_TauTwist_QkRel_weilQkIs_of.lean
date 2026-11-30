-- Prove2me | solution 1 for GlobalTheory.TauTwist.QkRel.weilQkIs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:24:43.641511+00:00
-- url     : https://prove2.me/submissions/d0203d6d-c5ae-4306-beca-9f9d4d0ac35f

import Mathlib
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Definitions.hex_f5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PhiRelFamScale
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_TauTwist_phiRel_famScale
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen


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
  {O : Type} [CommRing O] [StarRing O] [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ} {k : ℕ}
  {r : D.X → D.X → Fˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y)) (hr : IsRootForm O k t r)
include hw ht hq hr
namespace GlobalTheory.TauTwist
namespace QkRel
theorem _root_.solution {p q : QkPt D F k} {p' q' : QkPt (withPsi D ψ hψ) F k} (hp : QkRel r p p') (hq' : QkRel r q q')
    {ζ : F} (h : WeilQkIs (withPsi D ψ hψ) F k p' q' ζ) : WeilQkIs D F k p q ζ := by
  obtain rfl := (qkRel_qkScale hw ht hq hr p).unique hp
  obtain rfl := (qkRel_qkScale hw ht hq hr q).unique hq'
  intro v v' hv hv' s s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄ α j
  have e := h _ _ (scaleGen_isGen _ _ hv) (scaleGen_isGen _ _ hv') _ _ _ _ _ (phiRel_famScale hw ht hq hr q v' h₁)
    (phiRel_famScale hw ht hq hr p v h₂) (phiRel_famScale hw ht hq hr p v h₃) (phiRel_famScale hw ht hq hr q v' h₄) α j
  exact (Units.mul_right_inj _).1 (e.trans (mul_left_comm _ _ _))
end QkRel
end GlobalTheory.TauTwist
