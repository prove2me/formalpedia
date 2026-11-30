-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:23:42.392504+00:00
-- url     : https://prove2.me/submissions/c3d4a9e0-493b-42ba-ad5d-5a71abc77c30

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_03.hex_9f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_C
import Theorems.hex_6e.hex_f6.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___C_ec54db3e6389

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
variable {L}
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {c : ZMod n} {j M g sig : ℕ} {z τ : V} (m : O)
    (h : L.IsTr c j M g sig z τ) : L.IsTr c j M g sig (C m • z) (C m • τ) := by
  obtain ⟨hτ, K, v, hv, hz, hf⟩ := h
  refine ⟨Submodule.smul_mem _ _ hτ, K, C m • v, Submodule.smul_mem _ _ hv, ?_, ?_⟩
  · have e : (L.γ c (C m • v) - C m • v) - B.lc ^ K • (C m • z) =
        C m • ((L.γ c v - v) - B.lc ^ K • z) := by
      rw [γ_C]
      (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
    rw [e]
    exact Submodule.smul_mem _ _ hz
  · have e : B.lc ^ K • (C m • τ) - B.lc ^ sig • L.phiIt c j (C m • v) =
        C m • (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v) := by
      rw [phiIt_C]
      (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
    rw [e]
    exact Submodule.smul_mem _ _ hf
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
