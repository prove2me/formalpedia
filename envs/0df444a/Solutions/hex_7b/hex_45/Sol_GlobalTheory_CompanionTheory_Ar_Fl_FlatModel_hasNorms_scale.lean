-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.hasNorms_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:12.874208+00:00
-- url     : https://prove2.me/submissions/f1b32e20-399a-4a57-ad90-c17ba8d8eb6e

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Theorems.hex_af.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_baseOf_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}
namespace GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
theorem _root_.solution (ha : a ≠ 0) (hl : IsLineFn U τ φ) {N : LogNorms c.F} (h : HasNorms U τ φ N) :
    HasNorms U τ (scale a φ)
      ⟨fun s => (LogNorms.ofElt a).inf s + N.inf s, fun p κ => (LogNorms.ofElt a).fin p κ + N.fin p κ⟩ := by
  refine ⟨fun s y v w Γ Δ h1 h2 h3 => ?_, fun p κ V K _ _ _ _ _ _ j β y v w T tK m m' h1 h2 h3 h4 h5 => ?_⟩
  · have := h.1 s y v w Γ Δ h1 h2 h3
    simp only [scale, baseOf_eq h1.1, norm_mul, LogNorms.ofElt]
    rw [Real.log_mul (norm_ne_zero_iff.2 ((map_ne_zero _).2 ha)) (norm_ne_zero_iff.2 (hl.ne _ s y v w h1))]
    linarith
  · have := h.2 p κ V K j β y v w T tK m m' h1 h2 h3 h4 h5
    simp only [scale, baseOf_eq h3.1, map_mul, norm_mul, LogNorms.ofElt]
    rw [Real.log_mul (norm_ne_zero_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 ha)))
      (norm_ne_zero_iff.2 ((map_ne_zero _).2 (hl.ne _ β y v w h3))), this, ← h2]
    simp only [RingHom.comp_apply]
    ring
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
