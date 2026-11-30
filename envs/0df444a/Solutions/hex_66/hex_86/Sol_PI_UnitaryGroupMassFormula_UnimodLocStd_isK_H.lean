-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UnimodLocStd.isK_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:27.10589+00:00
-- url     : https://prove2.me/submissions/9101a32f-3301-463b-8ccd-cd7cd0e8acd1

import Definitions.hex_19.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_IsKTheta
import Definitions.hex_97.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_CommOfBounded
import Theorems.hex_58.hex_9a.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_stdH_kappa
import Theorems.hex_ce.hex_39.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_isK_conj
import Theorems.hex_81.hex_46.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_isK_mul
import Theorems.hex_bb.hex_96.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_isK_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable {a : ℕ} {b c : ℤ} {d : ℕ} {ha : 0 < a} {hd : 0 < d} {lam : ℂ} {hlam : lam ≠ 0}
variable {m : Type*} [Fintype m] [DecidableEq m]
namespace PI.UnitaryGroupMassFormula.UnimodLocStd
theorem _root_.solution {e : ℤ} (hn : cmTheta b d * (b - cmTheta b d) = (e : ℂ)) (L : PeriodPair) (hlam : lam ≠ 0)
    {x y : m → ℂ} (hx : IsKv b d lam x) (hy : IsKv b d lam y) :
    ∃ t, IsK b d t ∧ stdH L m x y = kappa L lam * t :=
  ⟨∑ i, (x i / lam) * conj (y i / lam),
    isK_sum hn _ _ fun i _ => isK_mul hn (hx i) (isK_conj (hy i)),
    stdH_kappa L hlam x y⟩
end PI.UnitaryGroupMassFormula.UnimodLocStd
