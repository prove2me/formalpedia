-- Prove2me | solution 1 for GlobalTheory.KeyLine.finite_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:33.079985+00:00
-- url     : https://prove2.me/submissions/754f9ec7-1bc8-49b5-a5d3-4627d66852dd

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
import Theorems.hex_75.hex_da.Thm_GlobalTheory_KeyLine_mem_nonzeroLocus_of_via
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_KaLift_mem_nonzeroLocus_of_via
import Theorems.hex_40.hex_48.Thm_GlobalTheory_KeyKa_ClosedApprox_mem_nonzeroLocus_of_via
import Theorems.hex_4b.hex_b6.Thm_GlobalTheory_KeyLine_keyVia_isPullback
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
theorem _root_.solution {O k : Type} [CommRing O] [IsLocalRing O] [Field k] {r : O →+* k}
    (hr : RingHom.ker r = IsLocalRing.maximalIdeal O) {z : KeyIn O} {zk : KeyIn k} {φ w} (hg : zk.P.g = z.P.g)
    (H : KeyVia zk z r φ w) {t : Fin z.P.g → RR z n} {tk : Fin zk.P.g → RR zk n}
    (hs : ∀ i, SecVia zk z φ w (tk i) (t (i.cast hg))) (h : FinZ zk tk) :
    {p : z.P.A.left | z.P.A.hom p = IsLocalRing.closedPoint O ∧ ∀ i, p ∉ Out.nonzeroLocus (t i)}.Finite := by
  refine (h.image φ).subset ?_
  rintro p ⟨hp, hz⟩
  have e : spMap r (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint O := by
    apply PrimeSpectrum.ext
    change Ideal.comap r (IsLocalRing.maximalIdeal k) = IsLocalRing.maximalIdeal O
    rw [IsLocalRing.maximalIdeal_eq_bot, ← hr, RingHom.ker_eq_comap_bot]
  obtain ⟨q, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (keyVia_isPullback H) p (IsLocalRing.closedPoint k)
    (hp.trans e.symm)
  exact ⟨q, fun i hi => hz _ (mem_nonzeroLocus_of_via (hs i) q hi), rfl⟩
end GlobalTheory.KeyLine
