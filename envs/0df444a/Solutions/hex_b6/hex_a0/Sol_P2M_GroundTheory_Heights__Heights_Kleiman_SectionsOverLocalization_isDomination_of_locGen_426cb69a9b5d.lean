-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_of_locGen_426cb69a9b5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:36.775003+00:00
-- url     : https://prove2.me/submissions/76b9f497-5436-4018-aa80-ed9acda8cc51

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_78.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_subset_span_62479923ab8a
import Theorems.hex_6c.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mul_eq_one_of_le_a82d2ffb7297
import Theorems.hex_ee.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_chartRing_6e2e5345f2b8
import Theorems.hex_a7.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_loc_ac79ec87c94e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω} (h : LocGen S x x') :
    Kleiman.IsDomination S x x' := by
  refine ⟨fun I => ?_⟩
  obtain ⟨i', hi'I⟩ := I.2.1
  have hi' : x' i' ≠ 0 := (Kleiman.mem_support x').mp (I.2.2 hi'I)
  have hA := chartRingOver_oneBlock_eq_chartRing (S := S) x' (fun _ => i') hi'
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Submodule (Kleiman.chartRing S x' (Kleiman.singleChart hi')) Ω,
      Submodule.span _ (Set.range x) * Q₁ = 1 := by
    refine exists_inv_of_loc _ x fun P hP => ?_
    have := hP
    let φ := Subalgebra.equivOfEq _ _ hA
    obtain ⟨i, hi, hdiv⟩ := h (fun _ => i') hi' (P.comap φ) inferInstance
    refine ⟨i, hi, fun a => ?_⟩
    obtain ⟨u, v, hv, huv⟩ := mem_locIn.mp (hdiv a)
    exact mem_locIn.mpr ⟨φ u, φ v, hv, huv⟩
  have hle : Kleiman.chartRing S x' (Kleiman.singleChart hi') ≤ Kleiman.chartRing S x' I :=
    Kleiman.chartRing_mono (Finset.singleton_subset_iff.mpr hi'I)
  refine ⟨Submodule.span _ (Q₁ : Set Ω), ?_⟩
  have h1 := mul_eq_one_of_le hle _ Q₁ hQ₁
  have hspan : Submodule.span (Kleiman.chartRing S x' I)
      (Submodule.span (Kleiman.chartRing S x' (Kleiman.singleChart hi')) (Set.range x) : Set Ω) =
      Submodule.span (Kleiman.chartRing S x' I) (Set.range x) := by
    apply le_antisymm
    · rw [Submodule.span_le]; exact span_subset_span hle _
    · exact Submodule.span_mono Submodule.subset_span
  rw [hspan] at h1
  exact h1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
