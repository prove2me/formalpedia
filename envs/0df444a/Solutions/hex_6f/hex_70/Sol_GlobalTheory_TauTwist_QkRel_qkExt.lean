-- Prove2me | solution 1 for GlobalTheory.TauTwist.QkRel.qkExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:43:53.418536+00:00
-- url     : https://prove2.me/submissions/5bd53ccb-66a5-4e72-aed4-5e8e245c4cb2

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Theorems.hex_b1.hex_56.Thm_GlobalTheory_TauTwist_unitAt_spMap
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
namespace GlobalTheory.TauTwist
namespace QkRel
theorem _root_.solution {k : ℕ} {F' : Type} [Field F'] [Algebra (FractionRing R) F'] {f : F →+* F'} {r : D.X → D.X → Fˣ}
    {r' : D.X → D.X → F'ˣ} (hr : ∀ y x, r' y x = Units.map f.toMonoidHom (r y x)) {p : QkPt D F k} {q : QkPt D F' k}
    {p' : QkPt (withPsi D ψ hψ) F k} {q' : QkPt (withPsi D ψ hψ) F' k} (hp : QkRel r p p') (hq : QkRel r' q q')
    (h : QkExt f p q) : QkExt f p' q' := by
  refine ⟨hq.1.trans (h.1.trans hp.1.symm), ?_, fun χ => corr_of_val D.P.isLB fun y J hJ => ?_⟩
  · rw [hq.2.1, hp.2.1]; exact h.2.1
  · refine (hq.2.val χ _ hJ).trans (Eq.trans (congrArg₂ (· * ·) ?_ ((val_corr hJ (h.2.2 χ) _).trans (val_pull hJ _ _ _)))
      ((val_pull hJ _ _ _).trans (hp.2.val χ _ hJ)).symm)
    rw [hr, h.1]
    exact (unitAt_spMap _ f y _).symm
end QkRel
end GlobalTheory.TauTwist
