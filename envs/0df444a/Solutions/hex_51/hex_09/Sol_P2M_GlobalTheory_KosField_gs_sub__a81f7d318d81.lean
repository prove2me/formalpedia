-- Prove2me | solution 1 for P2M_GlobalTheory_KosField_gs_sub__a81f7d318d81
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:12:52.761496+00:00
-- url     : https://prove2.me/submissions/162e9dc2-d64f-4d7b-9e2b-9df13c679963

import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CubeCutRegularSequence
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsMaximalOfFinitePrimes
import Definitions.hex_3a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulExactOfRegular
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
import Definitions.hex_25.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemSpanOfForallGermMemSpan
import Definitions.hex_75.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RingKrullDimLocalizationQuotientLe
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Mathlib
import Mathlib.Tactic
import Theorems.hex_05.hex_16.Thm_P2M_GlobalTheory_AmpleSpan_gs_sub__06afbcf890e6
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.KosField
variable {X : Scheme.{0}} {L : LB X} {n l l' : ℤ} {V W : X.Opens}
variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {κ : Type} (D : κ → X.Opens)
theorem _root_.solution (y : X) (hy : y ∈ V) (a b : Γ(X, V)) :
    gs (𝟙 X) y V (a - b) = gs (𝟙 X) y V a - gs (𝟙 X) y V b  := by
  first
    | (rw [ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_eq _ y V hy, ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_eq _ y V hy, ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_eq _ y V hy]; simp only [map_sub]; done)
    | (rw [ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_eq _ y V hy, ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_eq _ y V hy, ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_eq _ y V hy, map_sub, map_sub]; done)
    | (unfold gs; rw [dif_pos hy, dif_pos hy, dif_pos hy, map_sub, map_sub]; done)
    | (unfold gs; rw [dif_pos hy, dif_pos hy, dif_pos hy]; simp only [map_sub]; done)
    | (unfold gs; rw [dif_pos hy, dif_pos hy, dif_pos hy]; exact (map_sub ((CommRingCat.Hom.hom (Y.presheaf.germ _ y hy)).comp (CommRingCat.Hom.hom ((𝟙 X : X ⟶ X).app V))) a b))



