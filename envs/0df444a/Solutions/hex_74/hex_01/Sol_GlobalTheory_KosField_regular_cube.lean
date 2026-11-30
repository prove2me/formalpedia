-- Prove2me | solution 1 for GlobalTheory.KosField.regular_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:32.473071+00:00
-- url     : https://prove2.me/submissions/8e4119e5-024e-4162-a914-a74c9205ebbf

import Mathlib
import Definitions.hex_25.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemSpanOfForallGermMemSpan
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsMaximalOfFinitePrimes
import Definitions.hex_3a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulExactOfRegular
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CubeCutRegularSequence
import Definitions.hex_75.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RingKrullDimLocalizationQuotientLe
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
import Theorems.hex_34.hex_1f.Thm_GlobalTheory_KosField_regular_step
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_KosField_ch_mulPw
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_KosField_sum_mulPw_iff
import Theorems.hex_cc.hex_0a.Thm_GlobalTheory_KosField_mem_mulCube_iff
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
namespace GlobalTheory.KosField
theorem _root_.solution (hL : L.IsLB) {g : ℕ} (s : Fin g → LB.Sec (pw L n)) (T : Finset κ) (k : L.ι)
    (h : ⨅ i ∈ T, D i ≤ L.U k)
    (hreg : RingTheory.Sequence.IsWeaklyRegular Γ(X, ⨅ i ∈ T, D i) (List.ofFn fun i => rs X h (sf (s i) k)))
    (i : Fin g) (l l' : ℤ) (y : (secCube f (pw L l) D).obj T) (e : l' = l + n)
    (hy : ((mulCube f D (s i) l l').app T).hom y ∈
      (⨆ (j : Fin g) (_ : (j : ℕ) < i), LinearMap.range ((mulCube f D (s j) l l').app T).hom)) :
    y ∈ ⨆ (j : Fin g) (_ : (j : ℕ) < i), LinearMap.range ((mulCube f D (s j) (l - n) l).app T).hom := by
  obtain ⟨r, hr⟩ := (sum_mulPw_iff hL k h _ s e _).1
    ((mem_mulCube_iff f D (fun j : Fin g => (j : ℕ) < i) s T (mulPw (s i) l l' _ y)).1 hy)
  replace hr := (ch_mulPw hL k h (s i) e y).symm.trans hr
  exact (mem_mulCube_iff f D (fun j : Fin g => (j : ℕ) < i) s T y).2
    ((sum_mulPw_iff hL k h _ s (sub_add_cancel l n).symm y).2 (regular_step _ hreg i _ r hr))
end GlobalTheory.KosField
