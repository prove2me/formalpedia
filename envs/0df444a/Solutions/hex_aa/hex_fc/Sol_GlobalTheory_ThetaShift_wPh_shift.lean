-- Prove2me | solution 1 for GlobalTheory.ThetaShift.wPh_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:32.889138+00:00
-- url     : https://prove2.me/submissions/9b791d0c-228e-4d18-9035-6f1eb128c3b7

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d9.hex_a7.Thm_GlobalTheory_GalThetaSign_exp_int_pi
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_GalThetaSign_wPh_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.ThetaShift
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaShift
theorem _root_.solution (T : Tor D) {p : ℕ} (hp : p.Prime) {x y : VC D N N'} {k : ℕ} {M n : ℤ}
    (hM : (p : ℝ) ^ k * qH D T x = M) (hy : qH D T y = qH D T x + n) :
    wPh D T p y = wPh D T p x * (-1 : ℂ) ^ n := by
  by_cases h2 : p = 2
  · unfold wPh
    rw [if_pos h2, if_pos h2, hy, ← GlobalTheory.GalThetaSign.exp_int_pi, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have hM' : (p : ℝ) ^ k * qH D T y = ((M + ((p ^ k : ℕ) : ℤ) * n : ℤ) : ℝ) := by
      rw [hy, mul_add, hM]
      push_cast
      ring
    rw [GlobalTheory.GalThetaSign.wPh_eq D T x hp h2 hM, GlobalTheory.GalThetaSign.wPh_eq D T y hp h2 hM',
      zpow_add₀ (by norm_num), zpow_mul, zpow_natCast,
      ((hp.odd_of_ne_two h2).pow : Odd (p ^ k)).neg_one_pow]
end GlobalTheory.ThetaShift
