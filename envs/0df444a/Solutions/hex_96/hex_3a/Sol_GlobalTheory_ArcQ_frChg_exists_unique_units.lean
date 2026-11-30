-- Prove2me | solution 1 for GlobalTheory.ArcQ.frChg_exists_unique_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:10:54.804291+00:00
-- url     : https://prove2.me/submissions/44dd67a7-1027-4ba5-a3e1-43a425928a6e

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_2b.hex_47.Thm_GlobalTheory_Frames_existsUnique_frChg
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_Frames_frChg_exists_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
namespace GlobalTheory.ArcQ
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (S : Type) [CommRing S] [Algebra c.F S] (g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) (s : S) (y : FrPt Xo c S), ((∀ τ, IsUnit (g τ).det) → IsUnit s → ∃ y', FrChg g s y y') ∧ (∀ y' y'', FrChg g s y y' → FrChg g s y y'' → y' = y'') ∧ (∀ y', FrChg g s y y' → (∀ τ, IsUnit (g τ).det) ∧ IsUnit s) ∧ ∀ y' : FrPt Xo c S, y'.x = y.x → ∃ (g' : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) (s' : S), FrChg g' s' y y' := by
  intro E _ _ _ H Dw l Xo c S _ _ g s y
  have hunit : ∀ y', FrChg g s y y' → (∀ τ, IsUnit (g τ).det) ∧ IsUnit s := by
    intro y' h
    obtain ⟨h1, h2⟩ := GlobalTheory.Frames.frChg_exists_unique E H Dw l Xo c S y y'
    obtain ⟨g', a, hg', h'⟩ := h1 h.1
    obtain ⟨e1, e2⟩ := h2 g g' s a h h'
    subst e1 e2
    exact ⟨hg', a.isUnit⟩
  refine ⟨fun hg hs => ?_, fun y' y'' h' h'' => ?_, hunit, fun y' hx => ?_⟩
  · obtain ⟨a, rfl⟩ := hs
    exact (GlobalTheory.Frames.existsUnique_frChg E H Dw l Xo c S y g a hg).exists
  · obtain ⟨hg, a, rfl⟩ := hunit y' h'
    exact (GlobalTheory.Frames.existsUnique_frChg E H Dw l Xo c S y g a hg).unique h' h''
  · obtain ⟨g', a, -, h⟩ := (GlobalTheory.Frames.frChg_exists_unique E H Dw l Xo c S y y').1 hx
    exact ⟨g', a, h⟩
end GlobalTheory.ArcQ
