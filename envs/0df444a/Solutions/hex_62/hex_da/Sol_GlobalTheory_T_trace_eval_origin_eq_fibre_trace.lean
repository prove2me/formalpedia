-- Prove2me | solution 1 for GlobalTheory.T.trace_eval_origin_eq_fibre_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:42.152462+00:00
-- url     : https://prove2.me/submissions/705c9ecd-67b1-4d17-aa14-8c4e8b002b03

import Mathlib
import Definitions.hex_01.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEvalOriginEqFibreTrace
import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverChartSmoothNormal
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRingStatement
import Definitions.hex_a7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEvalOriginEqFibreTraceStatement
import Theorems.hex_e0.hex_c9.Thm_GlobalTheory_PD_TraceOrigin_ev_eq_trace_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ ev : rA k x {0} →ₐ[k] k, RingHom.ker ev = Ideal.span (Set.range fun j : Fin d => (⟨x j.succ / x 0, Algebra.subset_adjoin ⟨0, Finset.mem_singleton_self 0, j.succ, rfl⟩⟩ : rA k x {0})) → ∀ (h : rB k K x {0}) (a : rA k x {0}), (a : F) = Algebra.trace F K (h : K) → ev a = Algebra.trace k ((rB k K x {0}) ⧸ (Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem k K x j⟩ : (rB k K x {0}))))) (Ideal.Quotient.mk _ h) := by
  first | (exact @GlobalTheory.PD.TraceOrigin.ev_eq_trace_quot) | (exact GlobalTheory.PD.TraceOrigin.ev_eq_trace_quot) | (intros; apply GlobalTheory.PD.TraceOrigin.ev_eq_trace_quot  <;> assumption)
end _root_.GlobalTheory.T
