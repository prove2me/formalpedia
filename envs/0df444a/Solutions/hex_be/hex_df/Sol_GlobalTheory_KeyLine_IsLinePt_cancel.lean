-- Prove2me | solution 1 for GlobalTheory.KeyLine.IsLinePt.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:52:20.847656+00:00
-- url     : https://prove2.me/submissions/b419aaed-303b-4d4c-9967-ab308a0f6600

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_a0.hex_c3.Thm_GlobalTheory_KeyLine_secVia_iff_onLine
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_KeyLine_keyVia_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyLine
variable {K R R' : Type} [CommRing K] [CommRing R] [CommRing R'] {n : ℕ}
variable {x : KeyIn K} (s₀ s₁ : Fin x.P.g → RR x n)
variable {s₀ s₁} {f : K →+* R} {τ : R} {y : KeyIn R} {s : Fin y.P.g → RR y n} {g : R →+* R'} {y' : KeyIn R'}
  {s' : Fin y'.P.g → RR y' n}
namespace GlobalTheory.KeyLine
namespace IsLinePt
theorem _root_.solution (h : IsLinePt s₀ s₁ f τ y s) (h' : IsLinePt s₀ s₁ (g.comp f) (g τ) y' s') :
    ∃ φ w, ∃ hg : y'.P.g = y.P.g, KeyVia y' y g φ w ∧ ∀ i, SecVia y' y φ w (s' i) (s (i.cast hg)) := by
  obtain ⟨φ, w, hg, H, hs⟩ := h
  obtain ⟨φ'', w'', hg'', H'', hs''⟩ := h'
  obtain ⟨φ', w', H', -, hv⟩ := keyVia_cancel H H''
  refine ⟨φ', w', hg''.trans hg.symm, H', fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hl⟩ := hs (i.cast (hg''.trans hg.symm))
  obtain ⟨a', b', ha', hb', hl'⟩ := hs'' i
  exact (secVia_iff_onLine H' (hv _ _ _ _ ha ha') (hv _ _ _ _ hb hb') hl).2 hl'
end IsLinePt
end GlobalTheory.KeyLine
