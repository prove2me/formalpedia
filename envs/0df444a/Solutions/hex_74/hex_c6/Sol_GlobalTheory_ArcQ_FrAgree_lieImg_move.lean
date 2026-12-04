-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrAgree.lieImg_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:25.560868+00:00
-- url     : https://prove2.me/submissions/00ebef1f-44b9-4a9a-9838-38ce6ddc0145

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_c4.hex_3a.Thm_GlobalTheory_ArcQ_FrAgree_isLocalRing_thick
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} {a : ArcIn Dw l (RingHom.id c.F) k bF}
  {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'}
  {χ : Sp (PowerSeries k) ⟶ Y.X} {χ' : Sp (PowerSeries k) ⟶ Y'.X} {W : Wit Y (a.restrict β) χ}
  {W' : Wit Y' (a.restrict β') χ'} {ψ : W.t.G ≅ W'.t.G}
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution (hA : W.Agree W' ψ) (ν : GtPt a.D₀ (epsR k)) (v : epsR (PowerSeries k) ⟶ W.t.G)
    (h : LieImg W ν v) : LieImg W' ν (v ≫ ψ.hom) := by
  obtain ⟨-, -, -, he, wL, -, -, hlev⟩ := hA
  intro n ρ κ vn h₁ h₂ h₃ h₄ hb hf x
  have := isLocalRing_thick k n
  let ψn := (Over.pullback (thick (PowerSeries k) (Ideal.span {PowerSeries.X}) n)).mapIso ψ
  have e₁ : (vn ≫ ψn.inv.left) ≫ ψn.hom.left = vn := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  have e₂ : ψn.inv.left ≫ (fstG (Ideal.span {PowerSeries.X}) n W.t.G).left =
      (fstG (Ideal.span {PowerSeries.X}) n W'.t.G).left ≫ ψ.inv.left := pullback.lift_fst _ _ _
  have a := h n ρ κ (vn ≫ ψn.inv.left) h₁ h₂ h₃ h₄ (by rw [Category.assoc, Over.w ψn.inv]; exact hb) (by
    rw [Category.assoc, e₂, ← Category.assoc, hf, Category.assoc, ← Over.comp_left, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]) x
  have b := ((hlev n ψn.hom.left rfl).2 _ (vn ≫ ψn.inv.left)).1 x _ (LB.pullGen _ _ _ (ν.s x) (spMap κ))
    (pullGen_isGen _ _ _ _ (ν.isGen x) _) a
  rw [e₁] at b
  exact b
end GlobalTheory.ArcQ.FrAgree
