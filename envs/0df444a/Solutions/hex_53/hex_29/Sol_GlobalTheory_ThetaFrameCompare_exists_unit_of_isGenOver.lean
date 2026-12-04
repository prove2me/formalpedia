-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.exists_unit_of_isGenOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:30:38.183651+00:00
-- url     : https://prove2.me/submissions/9c9c6ca5-6d01-45f2-a584-325b0e1d4c4f

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution {V : Type} [CommRing V] {G : SAB H (Sp V)} {θ θ₀ : LB.Sec G.PP.L}
    (h : IsGenOver G θ) (h₀ : IsGenOver G θ₀) :
    ∃ u : Vˣ, ∀ i, θ.f i = resG G.G.left le_top (G.G.hom.appTop.hom (toΓ V (u : V))) * θ₀.f i := by
  obtain ⟨a, ha, -⟩ := h₀ θ
  obtain ⟨b, hb, -⟩ := h θ₀
  have h1 : b * a = 1 := (h₀ θ₀).unique
    (fun i => by rw [map_mul, map_mul, map_mul, _root_.mul_assoc, ← ha i, ← hb i])
    (fun i => by rw [map_one, map_one, map_one, _root_.one_mul])
  exact ⟨⟨a, b, (_root_.mul_comm a b).trans h1, h1⟩, ha⟩
end GlobalTheory.ThetaFrameCompare
