-- Prove2me | solution 1 for PositivityTheory.Xgf.padic_logIdeal_max_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:54.847004+00:00
-- url     : https://prove2.me/submissions/7d01a093-b46d-4cac-827c-a2458c789019

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Theorems.hex_02.hex_ab.Thm_PositivityTheory_Xgf_NI_norm_int_le
import Theorems.hex_37.hex_bd.Thm_PositivityTheory_Xgf_NI_logIdeal_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (p : Nat.Primes) (j : 𝓞 E →+* ℂ_[p]) (I : Ideal (𝓞 E)), Function.Injective j → I ≠ ⊥ → ∃ a ∈ I, a ≠ 0 ∧ (∀ b ∈ I, ‖j b‖ ≤ ‖j a‖) ∧ logIdeal j I = Real.log ‖j a‖ := by
  intro E _ _ p j I hj hI
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact absurd (by rw [← hS, h, Finset.coe_empty, Submodule.span_empty]) hI
    · exact h
  obtain ⟨a, haS, hmax⟩ := S.exists_max_image (fun s => ‖j s‖) hSne
  have haI : a ∈ I := hS ▸ Submodule.subset_span haS
  have hle : ∀ b ∈ I, ‖j b‖ ≤ ‖j a‖ := by
    intro b hb
    rw [← hS] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hmax x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (NI.norm_int_le j r)).trans hx
  have ha0 : a ≠ 0 := by
    intro h0
    apply hI
    rw [Submodule.eq_bot_iff]
    intro b hb
    have := hle b hb
    rw [h0, map_zero, norm_zero] at this
    exact hj (by rw [map_zero]; exact norm_le_zero_iff.1 this)
  exact ⟨a, haI, ha0, hle, NI.logIdeal_eq j I haI hle⟩
end PositivityTheory.Xgf
