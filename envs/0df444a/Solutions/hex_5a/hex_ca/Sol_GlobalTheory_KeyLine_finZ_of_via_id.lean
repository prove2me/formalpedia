-- Prove2me | solution 1 for GlobalTheory.KeyLine.finZ_of_via_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:03:38.93096+00:00
-- url     : https://prove2.me/submissions/7db02d50-c416-4f4d-a214-0b07abbf4f87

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
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_40.hex_07.Thm_GlobalTheory_KeyKa_EtBaseChange_mem_nonzeroLocus_via
import Theorems.hex_4b.hex_b6.Thm_GlobalTheory_KeyLine_keyVia_isPullback
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {z : KeyIn K} {φ w} (hg : z.P.g = x.P.g) (H : KeyVia z x (RingHom.id K) φ w)
    {r : Fin x.P.g → RR x n} {r' : Fin z.P.g → RR z n} (hs : ∀ i, SecVia z x φ w (r' i) (r (i.cast hg)))
    (h : FinZ x r) : FinZ z r' := by
  have hp := keyVia_isPullback H
  haveI : IsIso (spMap (RingHom.id K)) := by
    have : spMap (RingHom.id K) = 𝟙 _ := Spec.map_id _
    rw [this]
    infer_instance
  haveI : IsIso φ := hp.isIso_fst_of_isIso
  refine Set.Finite.of_finite_image (f := φ) (h.subset ?_) φ.homeomorph.injective.injOn
  rintro _ ⟨p, hp, rfl⟩ i hi
  exact hp (i.cast hg.symm) (EtBaseChange.mem_nonzeroLocus_via (hs _) p hi)
end GlobalTheory.KeyLine
