-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.expAltE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:43:36.570336+00:00
-- url     : https://prove2.me/submissions/a8e92e2f-bf2b-4c53-a353-6551a89c8bb5

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_4f.hex_11.Thm_Formalism_L2_KerInert_AlgP_rootOfUnity_mem_Qbar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (x y : ℂ) (N : ℕ) (hN : 0 < N) (h : ∃ k : ℤ, (N : ℝ) * altE L x y = k) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE L x y : ℂ)) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
  obtain ⟨k, hk⟩ := h
  have hk' : (N : ℂ) * (altE L x y : ℂ) = (k : ℂ) := by exact_mod_cast hk
  refine rootOfUnity_mem_Qbar (k := 2 * N) (Nat.mul_pos two_pos hN) ?_
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨-k, ?_⟩
  push_cast
  linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * hk'
end Formalism.L2.KerInert.AlgP
