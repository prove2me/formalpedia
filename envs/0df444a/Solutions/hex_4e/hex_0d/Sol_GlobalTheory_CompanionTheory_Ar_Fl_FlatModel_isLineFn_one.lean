-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isLineFn_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:31:19.964255+00:00
-- url     : https://prove2.me/submissions/5a7f7f69-3939-48a8-b69e-63a72e4b4fee

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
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
theorem _root_.solution (hp : D.p = 0) (hq : D.q = 0) : IsLineFn U τ (fun _ _ _ _ _ => 1) where
  ne _ _ _ _ _ _ _ := one_ne_zero
  chg F _ β y v w v' w' A B _ _ _ _ := by
    have : IsEmpty (Fin D.p) := by rw [hp]; infer_instance
    have : IsEmpty (Fin D.q) := by rw [hq]; infer_instance
    simp [Matrix.det_isEmpty]
  nat _ _ _ _ f _ _ _ _ _ _ _ _ _ _ _ := (map_one f).symm
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
