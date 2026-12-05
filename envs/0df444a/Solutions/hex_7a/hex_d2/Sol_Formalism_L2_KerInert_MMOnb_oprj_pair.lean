-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.oprj_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:08.976988+00:00
-- url     : https://prove2.me/submissions/93fa69ca-926c-4a77-9eda-9ba8511620f6

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_e4.hex_64.Thm_Formalism_L2_KerInert_MMOnb_trace_K_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (D : D7) (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (e : Fin k → D.host.E)
variable (u : Fin k → ℚ)
variable {D e u}
theorem solution {x : D.host.E} (hxo : ∀ i, Algebra.trace D.host.K D.host.E (x * D.host.conj (e i)) = 0) (w : D.host.E) :
    Algebra.trace D.host.K D.host.E (x * D.host.conj w) = Algebra.trace D.host.K D.host.E (x * D.host.conj (oprj D e u w)) := by
  unfold oprj
  rw [map_sub, mul_sub, map_sub, map_sum, Finset.mul_sum, map_sum]
  have h1 : ∀ i, Algebra.trace D.host.K D.host.E (x * D.host.conj ((cf D e u w i : D.host.E) * e i)) = 0 := by
    intro i
    have e1 : x * D.host.conj ((cf D e u w i : D.host.E) * e i) =
        ((G0.cK D (cf D e u w i) : D.host.K) : D.host.E) * (x * D.host.conj (e i)) := by
      rw [map_mul]; show _ = D.host.conj ((cf D e u w i : D.host.E)) * _; ring
    rw [e1, trace_K_mul, hxo i, mul_zero]
  rw [Finset.sum_eq_zero (fun i _ => h1 i), sub_zero]
