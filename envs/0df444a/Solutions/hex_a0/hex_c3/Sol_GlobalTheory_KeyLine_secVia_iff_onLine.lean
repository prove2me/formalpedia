-- Prove2me | solution 1 for GlobalTheory.KeyLine.secVia_iff_onLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:23.550364+00:00
-- url     : https://prove2.me/submissions/e3dcbf3a-3b67-480d-b6b1-5b8a600e6874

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
import Theorems.hex_a4.hex_9c.Thm_GlobalTheory_KeyLine_via_lineFn
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_4b.hex_b6.Thm_GlobalTheory_KeyLine_keyVia_isPullback
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique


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
namespace GlobalTheory.KeyLine
theorem _root_.solution {y : KeyIn R} {y' : KeyIn R'} {g : R →+* R'} {φ w} (H : KeyVia y' y g φ w) {τ : R}
    {a b s : RR y n} {a' b' s' : RR y' n} (ha : SecVia y' y φ w a' a) (hb : SecVia y' y φ w b' b)
    (hs : OnLine y τ a b s) : SecVia y' y φ w s' s ↔ OnLine y' (g τ) a' b' s' := by
  have e := via_lineFn (L := y.P.L) (L' := y'.P.L) (w := w) (l := n) (a := a.f) (b := b.f) (a' := a'.f) (b' := b'.f)
    g y.P.A.hom y'.P.A.hom (keyVia_isPullback H).w ha hb τ
  have e' : KeyVia.Via (L := y.P.L) (L' := y'.P.L) w n (lineFn (L := y'.P.L) y'.P.A.hom (g τ) a'.f b'.f) s.f :=
    (congrArg (KeyVia.Via (L := y.P.L) (L' := y'.P.L) w n _) hs).mpr e
  constructor
  · intro h
    exact KeyVia.Via.unique (L := y.P.L) (L' := y'.P.L) (w := w) (l := n) (a := s.f) (a' := s'.f) y.P.isLB h e'
  · intro h
    exact (congrArg (fun q => KeyVia.Via (L := y.P.L) (L' := y'.P.L) w n q s.f) h).mpr e'
end GlobalTheory.KeyLine
