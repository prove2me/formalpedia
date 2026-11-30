-- Prove2me | solution 1 for PositivityTheory.Xgn.lattice_chart_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:49:58.228778+00:00
-- url     : https://prove2.me/submissions/18790822-57f2-4c47-bd8f-37955acc7bfe

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembership
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
import Theorems.hex_9a.hex_87.Thm_PositivityTheory_Xgn_LatticeChartPoints_int_le
import Theorems.hex_ee.hex_31.Thm_PositivityTheory_Xgn_LatticeChartPoints_reg
import Theorems.hex_42.hex_7f.Thm_PositivityTheory_Xgn_LatticeChartPoints_point_of_prime
import Theorems.hex_77.hex_9d.Thm_PositivityTheory_Xgn_LatticeChartPoints_basic_nbhd
import Theorems.hex_70.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Num_mem_chartRing_atPrime_iff
import Theorems.hex_52.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_chart_point_of_prime
import Theorems.hex_cc.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_regAt_iff_exists_chart_fraction
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory.Xgn.LatticeChartPoints
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (mseg y) → ∀ (A : Type) [CommRing A] [Algebra A Ω], HasConstants ℤ A y → ∀ (m : Ideal A) [m.IsPrime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (c : ∀ k, J k), mseg y c ≠ 0 → (∀ a ∈ chartRing O (mseg y) c, ∀ q : Cpt ξ, InChart ξ (mseg y) c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → a ∈ regAt ξ q) ∧ (∀ P : Ideal (chartRing O (mseg y) c), P.IsPrime → ∃ q : Cpt ξ, InChart ξ (mseg y) c q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) ∧ ∀ s : chartRing O (mseg y) c, s ∉ P ↔ unitAt ξ q (s : Ω)) ∧ (∀ q : Cpt ξ, InChart ξ (mseg y) c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → ∀ a ∈ regAt ξ q, ∃ s ∈ chartRing O (mseg y) c, unitAt ξ q s ∧ s * a ∈ chartRing O (mseg y) c) ∧ (∀ q : Cpt ξ, InChart ξ (mseg y) c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → ∀ U : X.Opens, q.1 ∈ U → ∃ g ∈ chartRing O (mseg y) c, unitAt ξ q g ∧ ∀ q' : Cpt ξ, InChart ξ (mseg y) c q' → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q') → unitAt ξ q' g → q'.1 ∈ U) := by
  intro X Ω _ ξ K _ _ J _ y T A _ _ hA m _ O _ _ _ _ _ _ _ c hc
  refine ⟨fun a ha q hq hO => reg O (mseg y) c a ha q hq hO, fun P hP => ?_, fun q hq _ a ha => ?_,
    fun q hq _ U hU => ?_⟩
  · exact point_of_prime (InChart ξ (mseg y) c) A m O (Algebra.adjoin ℤ (Set.range fun j => mseg y j / mseg y c)) _
      (fun a ha => int_le O _ ha)
      (fun I hI => (chart_point_of_prime X Ω ξ ℤ _ (mseg y) T c hc I hI).exists)
      (fun a ha => (T.ring c hc a).1 ha) (hA c hc)
      (fun t ht => (mem_chartRing_atPrime_iff K J Ω y A hA m O c hc t).1 ht) P hP
  · obtain ⟨s, hs, hu, hsa⟩ := (regAt_iff_exists_chart_fraction X Ω ξ ℤ _ (mseg y) T c q hq a).1 ha
    exact ⟨s, int_le O _ hs, hu, int_le O _ hsa⟩
  · obtain ⟨g, hg, hu, h⟩ := basic_nbhd (mseg y) T c hc q hq U hU
    exact ⟨g, int_le O _ hg, hu, fun q' hq' _ hu' => h q' hq' hu'⟩
end PositivityTheory.Xgn
