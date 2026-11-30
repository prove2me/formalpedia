-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_main_d0debb30ec33
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:06.671329+00:00
-- url     : https://prove2.me/submissions/acd1c0d1-cfc5-4c06-acb0-cf09ec6937bc

import Mathlib
import Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
import Theorems.hex_78.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_chartRes_surjective_353a2beed5a9
import Theorems.hex_4c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7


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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
variable (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
variable (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
include hc
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
theorem _root_.solution (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0)
    (P : Ideal (chartRingOver S (modVec S y c p) c₁)) [P.IsPrime] :
    locIn (chartRingOver S y c₁) (P.comap (chartRes y c p hc c₁ hv)) ≤
        locIn (chartRingOver S y c) p ∧
      Subring.closure (resImage S y c p
          (locIn (chartRingOver S y c₁) (P.comap (chartRes y c p hc c₁ hv)))) =
        locIn (chartRingOver S (modVec S y c p) c₁) P := by
  have hA := chart_le y c p hc c₁ hv
  have hqp : (P.comap (chartRes y c p hc c₁ hv)).IsPrime := Ideal.comap_isPrime _ _
  have hqb : ∀ b : chartRingOver S y c₁, b ∉ P.comap (chartRes y c p hc c₁ hv) →
      resMap y c p ⟨b, hA b b.2⟩ ≠ 0 := by
    intro b hb h0
    apply hb
    show chartRes y c p hc c₁ hv b ∈ P
    have : chartRes y c p hc c₁ hv b = 0 := Subtype.ext h0
    rw [this]
    exact P.zero_mem
  have hz : locIn (chartRingOver S y c₁) (P.comap (chartRes y c p hc c₁ hv)) ≤
      locIn (chartRingOver S y c) p := by
    intro u hu
    obtain ⟨a, b, hb, rfl⟩ := (mem_locIn_chart_iff y c₁ _).mp hu
    rw [div_eq_mul_inv]
    exact mul_mem (hA a a.2) (inv_mem_of_resMap_ne_zero y c p (hA b b.2) (hqb b hb))
  refine ⟨hz, ?_⟩
  rw [resImage_eq y c p _ hz]
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro _ ⟨u, huz, rfl⟩
    obtain ⟨a, b, hb, hu⟩ := (mem_locIn_chart_iff y c₁ _).mp huz
    have hb0 := coe_ne_zero_of_notMem y c₁ _ hb
    rw [resMap_div y c p ⟨a, hA a a.2⟩ u ⟨b, hA b b.2⟩
      (by rw [hu]; exact div_mul_cancel₀ _ hb0) (hqb b hb)]
    exact Subring.subset_closure ⟨chartRes y c p hc c₁ hv a, chartRes y c p hc c₁ hv b, hb, rfl⟩
  · show Subring.closure _ ≤ _
    rw [Subring.closure_le]
    rintro _ ⟨a', b', hb', rfl⟩
    obtain ⟨a, rfl⟩ := chartRes_surjective y c p hc c₁ hv a'
    obtain ⟨b, rfl⟩ := chartRes_surjective y c p hc c₁ hv b'
    have hb : b ∉ P.comap (chartRes y c p hc c₁ hv) := hb'
    have hmem : (a : Ω) / b ∈ locIn (chartRingOver S y c₁) (P.comap (chartRes y c p hc c₁ hv)) :=
      (mem_locIn_chart_iff y c₁ _).mpr ⟨a, b, hb, rfl⟩
    have hb0 := coe_ne_zero_of_notMem y c₁ _ hb
    apply Subring.subset_closure
    refine ⟨⟨_, hz hmem⟩, hmem, ?_⟩
    exact (resMap_div y c p ⟨a, hA a a.2⟩ ⟨_, hz hmem⟩ ⟨b, hA b b.2⟩
      (div_mul_cancel₀ _ hb0) (hqb b hb)).symm
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
