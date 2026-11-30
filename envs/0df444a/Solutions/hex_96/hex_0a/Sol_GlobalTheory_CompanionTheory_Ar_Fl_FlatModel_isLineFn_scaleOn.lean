-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isLineFn_scaleOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:52.005988+00:00
-- url     : https://prove2.me/submissions/b37b7458-c0d1-42d8-8203-2d3219764b2a

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Theorems.hex_af.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_baseOf_eq
import Theorems.hex_b6.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_range_spMap_comp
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
theorem _root_.solution (Z : Set (Xo.XF c)) (ha : a ≠ 0) (h : IsLineFn U τ φ) : IsLineFn U τ (scaleOn Z a φ) where
  ne F _ β y v w hf := by
    refine mul_ne_zero ?_ (h.ne F β y v w hf)
    split_ifs
    exacts [(map_ne_zero _).2 ha, one_ne_zero]
  chg F _ β y v w v' w' A B h1 h2 h3 h4 := by
    simp only [scaleOn, _root_.mul_assoc, h.chg F β y v w v' w' A B h1 h2 h3 h4]
  nat F F' _ _ f β y v w y' v' w' h1 h2 h3 h4 := by
    have hb : baseOf y' = f.comp β := baseOf_eq (by
      rw [h2, Category.assoc, h1.1, ← Spec.map_comp]; rfl)
    have hr : Set.range y' = Set.range y := by rw [h2, range_spMap_comp]
    simp only [scaleOn, h.nat F F' f β y v w y' v' w' h1 h2 h3 h4, hb, baseOf_eq h1.1, map_mul,
      RingHom.comp_apply]
    split_ifs with p q q
    · rfl
    · exact absurd (hr ▸ p) q
    · exact absurd (hr ▸ q) p
    · simp
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
