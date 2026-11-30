-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_zero_iff_9d241324e3c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:35:06.835519+00:00
-- url     : https://prove2.me/submissions/4aafd6c1-b168-48fc-be7e-278163fe9421

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Theorems.hex_f8.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_48eecaa66085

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
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
noncomputable section
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
  (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [hp : p.IsPrime]
open IndefiniteRowSideFullHecke.Kleiman2 (ResField residue resImage)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (u : locIn (chartRingOver S y c) p) : resMap y c p u = 0 ↔ ¬ IsUnit u := by
  obtain ⟨a, b, hb, hu⟩ := exists_rep y c p u
  constructor
  · intro h hu'
    exact (hu'.map (resMap y c p)).ne_zero h
  · intro h
    by_contra h0
    apply h
    rw [resMap_eq y c p u hb hu] at h0
    have ha : a ∉ p := fun ha => h0 (by rw [(resq_eq_zero_iff y c p a).mpr ha, zero_div])
    have ha0 := coe_ne_zero_of_notMem y c p ha
    have hb0 := coe_ne_zero_of_notMem y c p hb
    refine IsUnit.of_mul_eq_one ⟨(b : Ω) / a, (mem_locIn_chart_iff y c p).mpr ⟨b, a, ha, rfl⟩⟩ ?_
    apply Subtype.ext
    rw [Subring.coe_mul, hu, Subring.coe_one, div_mul_div_comm, mul_comm (a : Ω),
      div_self (mul_ne_zero hb0 ha0)]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
