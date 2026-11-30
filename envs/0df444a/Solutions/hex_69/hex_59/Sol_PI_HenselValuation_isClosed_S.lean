-- Prove2me | solution 1 for PI.HenselValuation.isClosed_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:50.680763+00:00
-- url     : https://prove2.me/submissions/c3137ff4-2253-4186-8727-d4846915dd29

import Mathlib
import Definitions.hex_33.hex_63.Def_Formalism_PeriodIntegrals_Hensel
import Definitions.hex_e5.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselOpenValuation_IsOpenLeVal
import Theorems.hex_61.hex_86.Thm_PI_HenselValuation_isOpen_lt_val
import Theorems.hex_8f.hex_c7.Thm_PI_HenselValuation_isOpen_le_val
import Theorems.hex_fb.hex_2d.Thm_PI_HenselValuation_continuous_eval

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
theorem _root_.solution (f : Polynomial 𝒪[F]) (a : 𝒪[F]) (hc0 : valuation F ((f.derivative.eval a : 𝒪[F]) : F) ≠ 0) :
    IsClosed {b : 𝒪[F] | valuation F ((b - a : 𝒪[F]) : F) <
        valuation F ((f.derivative.eval a : 𝒪[F]) : F) ∧
      valuation F ((f.eval b : 𝒪[F]) : F) ≤ valuation F ((f.eval a : 𝒪[F]) : F)} := by
  have hg : Continuous fun b : 𝒪[F] => ((b - a : 𝒪[F]) : F) :=
    continuous_subtype_val.comp (continuous_id.sub continuous_const)
  have h1 : IsClosed {b : 𝒪[F] | valuation F ((b - a : 𝒪[F]) : F) <
      valuation F ((f.derivative.eval a : 𝒪[F]) : F)} := by
    have hc := ((isOpen_le_val hc0).preimage hg).isClosed_compl
    convert hc using 1
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, not_le]
  have h2 : IsClosed {b : 𝒪[F] | valuation F ((f.eval b : 𝒪[F]) : F) ≤
      valuation F ((f.eval a : 𝒪[F]) : F)} := by
    have hc := ((isOpen_lt_val (valuation F ((f.eval a : 𝒪[F]) : F))).preimage
      (continuous_eval f)).isClosed_compl
    convert hc using 1
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, not_lt]
  exact h1.inter h2
end PI.HenselValuation
