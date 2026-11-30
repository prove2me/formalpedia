-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.eff_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:53:08.549851+00:00
-- url     : https://prove2.me/submissions/0b00c269-e4ca-4793-884c-f16daf047871

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_48.hex_7b.Def_Development_WeilBound_CoreStatements_FlagImmersions_PointsIntegralSectionSnoc
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_c9.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionRecursion
import Theorems.hex_ba.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_len_le_of_rel
import Theorems.hex_85.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_y_ne_of_not_mem
import Theorems.hex_ed.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_not_mem_of_aeval_ne
import Theorems.hex_20.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_chart_rel
import Theorems.hex_82.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_exists_rep
import Theorems.hex_39.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_deg_tensor
import Theorems.hex_b4.hex_e6.Thm_PositivityTheory_HtPt_Gf_exists_rep
import Theorems.hex_04.hex_a8.Thm_PositivityTheory_HtPt_Gf_mon_not_mem
import Theorems.hex_ee.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_sqMetric
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
import Theorems.hex_26.hex_f8.Thm_RootFieldNumerics_points_integral_section_snoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Top.EffLat PositivityTheory.HtPt.Gf
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ReciprocityTheory.ChartRestriction.G.Geo.DivSuppArithStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (e : ℕ) (L : Fin e → HermLine ι) (A : HermLine ι) (s : Ω), IsArithVar (mCoordIdeal y) (e + 2) → Birational y → (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm A → s ≠ 0 → s ∈ chartLat y A.a 1 → (∀ W, IsArithVar W (e + 1) → mCoordIdeal y ≤ W → 0 ≤ ptsIntegral W (fun j z => Real.log ((L j).h z)) (fun _ => 1)) → 0 ≤ ptsIntegral (mCoordIdeal y) (fun j z => Real.log (((Fin.snoc L A : Fin (e + 1) → HermLine ι) j).h z)) (fun _ => 1) := by
  classical
  intro II hII hD K _ ι _ Ω _ y e L A s hP hbir hL hA hs0 hs hnef
  haveI hPp : (mCoordIdeal y).IsPrime := hP.2.1.1
  choose c0 hc0 using hP.2.1.2.2
  have hy0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0 := fun k => y_ne_of_not_mem (hc0 k)
  obtain ⟨g, h, dg, dh, hg, hh, hd, hhne, e1⟩ := exists_rep hbir hy0 A.a s
  have hgne : aeval y g ≠ 0 := by
    rw [e1]
    exact mul_ne_zero hs0 hhne
  have hgP := not_mem_of_aeval_ne hgne
  have hhP := not_mem_of_aeval_ne hhne
  have hHs : IsSmoothHerm (HermLine.sqMetric (ι := ι) dh) := isSmoothHerm_sqMetric dh
  have hGs := isSmoothHerm_tensor hA hHs
  have secH : IsSectionOn (mCoordIdeal y) (HermLine.sqMetric (ι := ι) dh) h :=
    ⟨dh, fun _ => rfl, hh, hhP⟩
  have secG : IsSectionOn (mCoordIdeal y) (A.tensor (HermLine.sqMetric (ι := ι) dh)) g := by
    refine ⟨dg, fun k => ?_, hg, hgP⟩
    have : (A.tensor (HermLine.sqMetric (ι := ι) dh)).a k = A.a k + dh k := rfl
    rw [this, hd k]
    ring
  have cutG := RootFieldNumerics.points_integral_section_snoc II hII hD K ι (mCoordIdeal y) e L _ g hP hL hGs secG
  have cutH := RootFieldNumerics.points_integral_section_snoc II hII hD K ι (mCoordIdeal y) e L _ h hP hL hHs secH
  have hadd := deg_tensor II hII (mCoordIdeal y) e L A _ hP hL hA hHs
  have hfin : ∀ f : MRing ι, ({W | W ∈ divSupp (mCoordIdeal y) f ∧ IsHorizontal W}).Finite :=
    fun f => (divSupp_finite _ f).subset fun W hW => hW.1
  have hInn : ∀ W, W ∈ divSupp (mCoordIdeal y) g → IsHorizontal W →
      0 ≤ ptsIntegral W (fun j z => Real.log ((L j).h z)) (fun _ => 1) := fun W hW hh' =>
    hnef W ((hD K ι _ (e + 1) _ g W hP secG hW).1 hh') (le_sup_left.trans hW.1.1.2)
  have hkey : ∀ W, W ∈ divSupp (mCoordIdeal y) h → IsHorizontal W →
      W ∈ divSupp (mCoordIdeal y) g ∧
        multAt (mCoordIdeal y ⊔ Ideal.span {h}) W ≤ multAt (mCoordIdeal y ⊔ Ideal.span {g}) W := by
    intro W hW _
    obtain ⟨hWmin, hWrel⟩ := hW
    have hrel' := hWrel
    choose c hcW using hWrel
    have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hWmin.1.2
    have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => y_ne_of_not_mem fun h' => hcW k (hPW h')
    have hsc : s * ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * A.a k)) ∈ chartRingZ y c := hs c hyc
    obtain ⟨u, r, hrel⟩ := chart_rel hyc hsc hg hh hd e1
    haveI hWp : W.IsPrime := hWmin.1.1
    obtain ⟨hm, hle⟩ := len_le_of_rel hgP (mon_not_mem hWp hcW u) hrel hWmin
    refine ⟨⟨hm, hrel'⟩, ?_⟩
    unfold multAt
    rw [dif_pos hWp, dif_pos hWp]
    exact hle
  have cmp : (∑ᶠ (W) (_ : W ∈ divSupp (mCoordIdeal y) h ∧ IsHorizontal W),
        (multAt (mCoordIdeal y ⊔ Ideal.span {h}) W : ℝ) *
          ptsIntegral W (fun j z => Real.log ((L j).h z)) (fun _ => 1)) ≤
      ∑ᶠ (W) (_ : W ∈ divSupp (mCoordIdeal y) g ∧ IsHorizontal W),
        (multAt (mCoordIdeal y ⊔ Ideal.span {g}) W : ℝ) *
          ptsIntegral W (fun j z => Real.log ((L j).h z)) (fun _ => 1) := by
    change (∑ᶠ W ∈ {W | W ∈ divSupp (mCoordIdeal y) h ∧ IsHorizontal W}, _) ≤
      ∑ᶠ W ∈ {W | W ∈ divSupp (mCoordIdeal y) g ∧ IsHorizontal W}, _
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin h), finsum_mem_eq_finite_toFinset_sum _ (hfin g)]
    refine (Finset.sum_le_sum fun W hW => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun W hW => ?_) fun W hW _ => ?_)
    · rw [Set.Finite.mem_toFinset] at hW
      have h2 := hkey W hW.1 hW.2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h2.2) (hInn W h2.1 hW.2)
    · rw [Set.Finite.mem_toFinset] at hW ⊢
      exact ⟨(hkey W hW.1 hW.2).1, hW.2⟩
    · rw [Set.Finite.mem_toFinset] at hW
      exact mul_nonneg (Nat.cast_nonneg _) (hInn W hW.1 hW.2)
  rw [cutG, cutH] at hadd
  linarith
end GlobalTheory.CompanionTheory.Ar.Top
