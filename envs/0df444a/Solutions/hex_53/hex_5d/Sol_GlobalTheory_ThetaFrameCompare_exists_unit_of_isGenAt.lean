-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.exists_unit_of_isGenAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:15.400638+00:00
-- url     : https://prove2.me/submissions/d0fb02b3-b40b-4c1f-98a3-68c9af4b52f6

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_3b.hex_33.Thm_GlobalTheory_ThetaFrameCompare_scal_mul
import Theorems.hex_24.hex_30.Thm_GlobalTheory_ThetaFrameCompare_scal_one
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
theorem _root_.solution {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {s s₀ : LB.Sec (PPx x)}
    (hs : IsGenAt x s) (h₀ : IsGenAt x s₀) : ∃ u : Sˣ, ∀ i, s.f i = scal x (u : S) i * s₀.f i := by
  obtain ⟨a, ha, -⟩ := h₀ s
  obtain ⟨b, hb, -⟩ := hs s₀
  have h1 : b * a = 1 := (h₀ s₀).unique
    (fun i => by rw [scal_mul, _root_.mul_assoc, ← ha i, ← hb i]) (fun i => by rw [scal_one, _root_.one_mul])
  exact ⟨⟨a, b, (_root_.mul_comm a b).trans h1, h1⟩, ha⟩
end GlobalTheory.ThetaFrameCompare
