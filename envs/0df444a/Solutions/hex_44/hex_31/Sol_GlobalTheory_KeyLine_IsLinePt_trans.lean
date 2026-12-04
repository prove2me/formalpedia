-- Prove2me | solution 1 for GlobalTheory.KeyLine.IsLinePt.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:06:15.257661+00:00
-- url     : https://prove2.me/submissions/d28b340e-6125-403a-9c96-89090c3afb5f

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
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_26.hex_83.Thm_GlobalTheory_KaFiniteUnit_keyVia_trans
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_a5.hex_d2.Thm_GlobalTheory_KeyLine_keyVia_trans
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution (h : IsLinePt s₀ s₁ f τ y s) {φ' w'} (hg' : y'.P.g = y.P.g) (H' : KeyVia y' y g φ' w')
    (hs' : ∀ i, SecVia y' y φ' w' (s' i) (s (i.cast hg'))) : IsLinePt s₀ s₁ (g.comp f) (g τ) y' s' := by
  obtain ⟨φ, w, hg, H, hs⟩ := h
  obtain ⟨w'', H'', hv⟩ := keyVia_trans H H'
  refine ⟨φ' ≫ φ, w'', hg'.trans hg, H'', fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hl⟩ := hs (i.cast hg')
  obtain ⟨a', ha'⟩ := (((KeyVia.main _ _ y y' g).2 φ' w' H').1 n a).exists
  obtain ⟨b', hb'⟩ := (((KeyVia.main _ _ y y' g).2 φ' w' H').1 n b).exists
  exact ⟨a', b', hv _ _ _ _ ha ha', hv _ _ _ _ hb hb', (secVia_iff_onLine H' ha' hb' hl).1 (hs' i)⟩
end IsLinePt
end GlobalTheory.KeyLine
