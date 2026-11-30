-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts__R_mem_74c6292ba130
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:54:25.934048+00:00
-- url     : https://prove2.me/submissions/e9a2410e-6acf-4e58-9962-a5af6f6a63fd

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le
import Theorems.hex_fb.hex_61.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_sub
import Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204
import Theorems.hex_7a.hex_43.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_01.hex_3b.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pull_b8949da06bdb
import Theorems.hex_c0.hex_cf.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___sm_9f5f925662ef
import Theorems.hex_02.hex_06.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_XM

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
theorem _root_.solution {c : ZMod n} {j M g sig : ℕ} {w τ : V} (hB : B.Good j M g)
    (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i))
    (h7 : ∀ (K : ℕ), ∀ v ∈ L.pull c j, B.lc ^ K • v ∈ sm (B.ff j M g) (L.pull c j) →
      v ∈ sm (B.ff j M g) (L.pull c j))
    (hw : L.Ic c w) (h : L.IsTr c j M g sig (L.γ c w - w) τ) :
    L.γ (c + (j : ZMod n)) (B.lc ^ sig • L.phiIt c j w - τ) - (B.lc ^ sig • L.phiIt c j w - τ)
      ∈ sm (B.ff j M g) (L.pull c j) := by
  obtain ⟨hτ, K, v, hv, hz, hf⟩ := h
  have hw' : L.γ c w - w ∈ sm X (L.N c) := hw
  have e1 : L.γ (c + (j : ZMod n)) (B.lc ^ sig • L.phiIt c j w - τ) -
      (B.lc ^ sig • L.phiIt c j w - τ) =
      B.lc ^ sig • L.phiIt c j (L.γ c w - w) - (L.γ (c + (j : ZMod n)) τ - τ) := by
    simp only [map_sub, γ_lc, γ_phiIt, phiIt_sub]
    (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
  rw [e1]
  have hP : B.lc ^ sig • L.phiIt c j (L.γ c w - w) - (L.γ (c + (j : ZMod n)) τ - τ) ∈
      L.pull c j :=
    sub_mem (Submodule.smul_mem _ _ (phiIt_mem_pull L j (sm_le X _ hw')))
      (sub_mem (γ_pull L h1 hτ) hτ)
  refine h7 K _ hP ?_
  have hA : L.γ (c + (j : ZMod n)) (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v) ∈
      sm (B.ff j M g) (L.pull c j) :=
    γ_sm L hB.2.1 (fun x hx => γ_pull L h1 hx) hf
  have hZ := phiIt_XM L hB.2.2 hz
  have e2 : B.lc ^ K • (B.lc ^ sig • L.phiIt c j (L.γ c w - w) -
      (L.γ (c + (j : ZMod n)) τ - τ)) =
      -(B.lc ^ sig • L.phiIt c j (L.γ c v - v - B.lc ^ K • (L.γ c w - w))) -
        (L.γ (c + (j : ZMod n)) (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v) -
          (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v)) := by
    simp only [phiIt_sub, phiIt_lc, map_sub, γ_lc, γ_phiIt]
    (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
  rw [e2]
  exact sub_mem (neg_mem (Submodule.smul_mem _ _ hZ)) (sub_mem hA hf)
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
