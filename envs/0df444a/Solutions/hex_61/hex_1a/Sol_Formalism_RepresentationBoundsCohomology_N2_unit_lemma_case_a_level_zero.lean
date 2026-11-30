-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.unit_lemma_case_a_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:03:42.720675+00:00
-- url     : https://prove2.me/submissions/88a054a8-768c-42ff-9fa1-dda2343f23d2

import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_a9.hex_d3.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Window
import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Theorems.hex_e3.hex_42.Thm_Formalism_RepresentationBoundsCohomology_N2_aH_le_eWA
import Theorems.hex_55.hex_19.Thm_Formalism_RepresentationBoundsCohomology_N2_prod_sub_one_dvd
import Theorems.hex_0d.hex_3f.Thm_Formalism_RepresentationBoundsCohomology_N2_GPair_kills_of_dvd
import Theorems.hex_29.hex_6a.Thm_Formalism_RepresentationBoundsCohomology_N2_GPair_kills_pow_of_dvd
import Theorems.hex_52.hex_63.Thm_Formalism_RepresentationBoundsCohomology_N2_mem_span_of_frobenius_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatWA0 := by
  intro ℓ _ hℓ A _ _ G D _ _ _ _ P H hv hK
  set a := (H + (ℓ - 2)) / (ℓ - 1) with ha
  have h1 := mem_span_of_frobenius_mem_span ℓ A G D P a 0 (Nat.zero_le _) hK
  have hdvd : (∏ k ∈ Finset.Ioc 0 a, ((G.u : ℤ_[ℓ]) ^ k - 1)) ∣
      (ℓ : ℤ_[ℓ]) ^ (a + padicValNat ℓ a.factorial) := by
    have h2 := prod_sub_one_dvd ℓ hℓ G.u hv a
    have e : ∏ k ∈ Finset.Ioc 0 a, ((G.u : ℤ_[ℓ]) ^ k - 1) =
        (-1) ^ a * ∏ i ∈ Finset.Icc 1 a, (1 - (G.u : ℤ_[ℓ]) ^ i) := by
      have hI : Finset.Ioc 0 a = Finset.Icc 1 a := by
        ext i
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hI]
      have hneg : ∀ i ∈ Finset.Icc 1 a, ((G.u : ℤ_[ℓ]) ^ i - 1) = -(1 - (G.u : ℤ_[ℓ]) ^ i) :=
        fun i _ => by ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]
    rw [e]
    exact (isUnit_neg_one.pow a).mul_left_dvd.2 h2
  have h3 := P.kills_pow_of_dvd hdvd h1
  simp only [pow_zero, mul_one] at h3
  exact ⟨h3, P.kills_of_dvd (pow_dvd_pow _ (aH_le_eWA ℓ hℓ H)) h3⟩
end Formalism.RepresentationBoundsCohomology.N2
