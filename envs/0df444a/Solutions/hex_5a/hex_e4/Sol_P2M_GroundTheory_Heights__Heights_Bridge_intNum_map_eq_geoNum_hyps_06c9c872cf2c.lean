-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_hyps_06c9c872cf2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:47.787815+00:00
-- url     : https://prove2.me/submissions/d45ae692-e686-48f7-bd81-1c271efa1175

import Mathlib
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_2d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntNumPoint
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Bridge
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers ReciprocityTheory.ChartRestriction.G
noncomputable section
open GeoNum
namespace GroundTheory.Heights₂.Heights.Bridge
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : ℕ) :
    Geo.IsMultiProjPrime (RingHom.ker (red (ι := fun _ : Unit => Fin (D + 1)) p)) ∧
      (C (p : ℤ) : Geo.MRing (fun _ : Unit => Fin (D + 1))) ∈
        RingHom.ker (red (ι := fun _ : Unit => Fin (D + 1)) p) ∧
      ringKrullDim (Geo.MRing (fun _ : Unit => Fin (D + 1)) ⧸
          RingHom.ker (red (ι := fun _ : Unit => Fin (D + 1)) p)) =
        ((D + Fintype.card Unit : ℕ) : WithBot ℕ∞) := by
  refine ⟨⟨RingHom.ker_isPrime _, ⟨{C (p : ℤ)}, ?_, ker_red p⟩, fun k => ⟨0, ?_⟩⟩, ?_, ?_⟩
  · rintro _ rfl
    refine ⟨0, fun m hm k => ?_⟩
    have : m = 0 := by
      have h1 := MvPolynomial.mem_support_iff.mp hm
      rw [coeff_C] at h1
      by_contra hne
      exact h1 (if_neg (Ne.symm hne))
    subst this
    simp
  · rw [RingHom.mem_ker, map_X]
    exact X_ne_zero _
  · rw [RingHom.mem_ker, map_C]
    simp
  · rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (red_surjective p)),
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    have hc : Nat.card ((_ : Unit) × Fin (D + 1)) = D + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp
    rw [hc, Fintype.card_unit]
end GroundTheory.Heights₂.Heights.Bridge
