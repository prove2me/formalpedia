-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HostFieldFacts.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:09.784634+00:00
-- url     : https://prove2.me/submissions/06738a0c-8d0a-4355-9e32-d063c03705c8

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_fd.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostFieldFacts_HostFieldFacts
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_25.hex_6a.Thm_Formalism_FrobeniusOrbits_conjE_mem_hostF_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_9c.hex_b2.Thm_Formalism_HC_HostAx_conjE_mem_hostF_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HostFieldFacts
namespace PI.UnitaryGroupMassFormula.HostFieldFacts
theorem _root_.solution : PI.EtaHostFacts.Conj := by
  intro R H
  have hfix : ∀ x : H.E, x ∈ H.F ↔ H.conj x = x := fun x =>
    H.conjE_mem_hostF_iff x
  have hcc : ∀ (φ : H.E →+* ℂ) (x : H.E), φ (H.conj x) = starRingEnd ℂ (φ x) := fun φ x =>
    H.conjE_apply φ x
  let c : H.E →ₐ[H.F] H.E :=
    { (H.conj : H.E →+* H.E) with
      commutes' := fun a => (hfix _).1 a.2 }
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x
    apply H.φ₀.injective
    show H.φ₀ (H.conj (H.conj x)) = H.φ₀ x
    rw [hcc, hcc]
    simp
  · intro x hx
    exact ⟨⟨x, (hfix x).2 hx⟩, rfl⟩
  · intro φ x
    exact hcc φ x
  · show H.conj H.sqrtMinusD = -H.sqrtMinusD
    have h := H.gal_sqd H.conj
    have hg : H.gal H.conj = R.toFrame.cc := H.gal.apply_symm_apply _
    show H.conj H.sqd = -H.sqd
    rw [h, hg]
    simp [Formalism.HC.Frame.cc, c0]
end PI.UnitaryGroupMassFormula.HostFieldFacts
