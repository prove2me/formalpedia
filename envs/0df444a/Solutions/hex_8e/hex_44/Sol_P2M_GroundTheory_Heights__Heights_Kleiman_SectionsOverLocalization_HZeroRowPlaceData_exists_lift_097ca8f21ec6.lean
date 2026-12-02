-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_exists_lift_097ca8f21ec6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:14:21.114389+00:00
-- url     : https://prove2.me/submissions/f727c9b8-0288-4866-adb4-84a1502151d7

import Mathlib
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_e4.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_aeval_prod_X_71704aa0493c
import Theorems.hex_b4.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_evMap_mk_b4fe69791d4f
import Theorems.hex_cf.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_exists_of_mem_chartRing_7080d8a097b7
import Theorems.hex_db.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_mul_e057f8be9a20
import Theorems.hex_51.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_isMultiHomog_prod_X_4583905acc3b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc mIdealOver
  chartRingOver quotPart secOver GlobalSectionsComparisonStatement)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
theorem _root_.solution {I : ∀ k, Finset (ι k)} (hI : Good y I) {c : ∀ k, ι k} (hcI : ∀ k, c k ∈ I k) (n : K → ℤ)
    {s : Ω} (hs : s * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ chartRingOver S y c) :
    ∃ w ∈ locPart ι (quotPart S (mIdealOver S y)) (cellMon S I) n, evMap y I w = s := by
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => hI k (c k) (hcI k)
  obtain ⟨b, h, hh, he⟩ := exists_of_mem_chartRing y c hc hs
  let e : K → ℕ := fun k => (n k).toNat
  let a : K → ℕ := fun k => b k + (-n k).toNat
  have hmem : ∀ f : K → ℕ, ∏ k, (X ⟨k, c k⟩ : MRingOver S ι) ^ f k ∈ cellMon S I := fun f =>
    Submonoid.prod_mem _ fun k _ => Submonoid.pow_mem _ (Submonoid.subset_closure
      (show (X ⟨k, c k⟩ : MRingOver S ι) ∈ {f | ∃ k, ∃ i ∈ I k, f = X ⟨k, i⟩} from ⟨k, c k, hcI k, rfl⟩)) _
  refine ⟨LocalizedModule.mk (Ideal.Quotient.mk _ (h * ∏ k, X ⟨k, c k⟩ ^ e k)) ⟨_, hmem a⟩,
    Submodule.subset_span ⟨_, ⟨_, hmem a⟩, a, isMultiHomog_prod_X c a, ?_, rfl⟩, ?_⟩
  · apply Submodule.subset_span
    refine ⟨_, ⟨fun k => ?_, ?_⟩, rfl⟩
    · show 0 ≤ n k + ((b k + (-n k).toNat : ℕ) : ℤ)
      omega
    · convert isMultiHomog_mul hh (isMultiHomog_prod_X (S := S) c e) using 1
      funext k
      simp only [Pi.add_apply, e, a]
      push_cast
      omega
  · have hPb : ∏ k, y ⟨k, c k⟩ ^ b k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
    have hPe : ∏ k, y ⟨k, c k⟩ ^ e k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
    have hPn : ∏ k, y ⟨k, c k⟩ ^ (-n k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
    have hA : ∏ k, y ⟨k, c k⟩ ^ a k =
        (∏ k, y ⟨k, c k⟩ ^ b k) * (∏ k, y ⟨k, c k⟩ ^ e k) * ∏ k, y ⟨k, c k⟩ ^ (-n k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc k), ← zpow_add₀ (hc k)]
      congr 1
      simp only [a, e]
      push_cast
      omega
    have hh' : s * (∏ k, y ⟨k, c k⟩ ^ (-n k)) * ∏ k, y ⟨k, c k⟩ ^ b k = aeval y h := (eq_div_iff hPb).mp he
    rw [evMap_mk y hI, map_mul, aeval_prod_X, aeval_prod_X, hA, ← hh']
    field_simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
