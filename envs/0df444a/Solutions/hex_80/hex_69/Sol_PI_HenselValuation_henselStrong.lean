-- Prove2me | solution 1 for PI.HenselValuation.henselStrong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:29.875801+00:00
-- url     : https://prove2.me/submissions/bc8d81ae-a5dd-441d-8d8f-b7132025ccd9

import Mathlib
import Definitions.hex_33.hex_63.Def_Formalism_PeriodIntegrals_Hensel
import Definitions.hex_e5.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselOpenValuation_IsOpenLeVal
import Theorems.hex_61.hex_86.Thm_PI_HenselValuation_isOpen_lt_val
import Theorems.hex_fb.hex_2d.Thm_PI_HenselValuation_continuous_eval
import Theorems.hex_e3.hex_86.Thm_PI_HenselValuation_newton_step
import Theorems.hex_69.hex_59.Thm_PI_HenselValuation_isClosed_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Polynomial Topology
open PI PI.HenselValuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace PI.HenselValuation
theorem _root_.solution : PI.HenselStrong := by
  unfold PI.HenselStrong
  intro F _ _ _ _ f a hfa
  have hc0 : valuation F ((f.derivative.eval a : 𝒪[F]) : F) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hfa
    exact not_lt_zero hfa
  by_contra hno
  have hS := (isClosed_S f a hc0).isCompact
  have step : ∀ b ∈ {b : 𝒪[F] | valuation F ((b - a : 𝒪[F]) : F) <
        valuation F ((f.derivative.eval a : 𝒪[F]) : F) ∧
      valuation F ((f.eval b : 𝒪[F]) : F) ≤ valuation F ((f.eval a : 𝒪[F]) : F)},
      ∃ b' ∈ {b : 𝒪[F] | valuation F ((b - a : 𝒪[F]) : F) <
        valuation F ((f.derivative.eval a : 𝒪[F]) : F) ∧
      valuation F ((f.eval b : 𝒪[F]) : F) ≤ valuation F ((f.eval a : 𝒪[F]) : F)},
        valuation F ((f.eval b' : 𝒪[F]) : F) < valuation F ((f.eval b : 𝒪[F]) : F) := by
    intro b hb
    have hne : f.eval b ≠ 0 := fun h0 => hno ⟨b, h0, hb.1⟩
    obtain ⟨b', h1, h2⟩ := newton_step f a b hb.1 (lt_of_le_of_lt hb.2 hfa) hne
    exact ⟨b', ⟨h1, h2.le.trans hb.2⟩, h2⟩
  obtain ⟨t, htS, htfin, hcov⟩ := hS.elim_finite_subcover_image
    (b := {b : 𝒪[F] | valuation F ((b - a : 𝒪[F]) : F) <
        valuation F ((f.derivative.eval a : 𝒪[F]) : F) ∧
      valuation F ((f.eval b : 𝒪[F]) : F) ≤ valuation F ((f.eval a : 𝒪[F]) : F)})
    (c := fun b => {x : 𝒪[F] | valuation F ((f.eval b : 𝒪[F]) : F) <
      valuation F ((f.eval x : 𝒪[F]) : F)})
    (fun b _ => (isOpen_lt_val _).preimage (continuous_eval f))
    (fun x hx => by
      obtain ⟨x', hx', hlt⟩ := step x hx
      exact Set.mem_biUnion hx' hlt)
  have haS : a ∈ {b : 𝒪[F] | valuation F ((b - a : 𝒪[F]) : F) <
        valuation F ((f.derivative.eval a : 𝒪[F]) : F) ∧
      valuation F ((f.eval b : 𝒪[F]) : F) ≤ valuation F ((f.eval a : 𝒪[F]) : F)} := by
    refine ⟨?_, le_rfl⟩
    have h00 : ((a - a : 𝒪[F]) : F) = 0 := by simp
    rw [h00, Valuation.map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm hc0)
  obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (hcov haS)
  obtain ⟨m, hmt, hmin⟩ := Set.exists_min_image t
    (fun b => valuation F ((f.eval b : 𝒪[F]) : F)) htfin ⟨i, hi⟩
  obtain ⟨j, hjt, hj⟩ := Set.mem_iUnion₂.mp (hcov (htS hmt))
  exact absurd (hmin j hjt) (not_le.mpr hj)
end PI.HenselValuation
