-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.gramLog_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:15:39.896833+00:00
-- url     : https://prove2.me/submissions/796d7d4e-9705-468f-9451-7819a66a8478

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution (N j : ℕ) (g : Matrix (Fin N) (Fin N) ℂ) :
    gramLog (sigForm N j) N g = Real.log ‖g.det‖ := by
  have h : (gramHead (sigForm N j) N g).det = (gramOf (sigForm N j) g).det := by
    rw [← det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (p := fun a : Fin N => (a : ℕ) < N) (fun a => a.2))
      (gramOf (sigForm N j) g)]; rfl
  have h2 : ‖∏ i : Fin N, ((sigForm N j i : ℝ) : ℂ)‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    unfold sigForm; split_ifs <;> simp
  rw [gramLog, h, gramOf, det_mul, det_mul, det_diagonal, det_conjTranspose, norm_mul, norm_mul, h2, norm_star,
    mul_one, ← sq, Real.log_pow]
  push_cast; ring
end GlobalTheory.CompanionTheory.Ar.PB.Model
