-- Prove2me | solution 1 for PI.OrbJet.OJ.applyAt0_eq_zero_of_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:45.508244+00:00
-- url     : https://prove2.me/submissions/a4399c13-5f62-4652-b31b-31b77d2a584c

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_fc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ApplyAt0EqZeroOfOrder
import Theorems.hex_c7.hex_ab.Thm_PI_OrbJet_OJ_degree_snd_le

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
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]
namespace PI.OrbJet.OJ
theorem _root_.solution (T : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : MvPolynomial (XZ Lt N0 N1) ℤ)
    (h : (P.totalDegree : ℕ∞) < T.order) : applyAt0 N0 N1 l T P = 0 := by
  rw [applyAt0_eq_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hd : Finsupp.degree (Finsupp.sumFinsuppEquivProdFinsupp μ).2 ≤ P.totalDegree :=
    (degree_snd_le μ).trans (by rw [Finsupp.degree_apply]; exact MvPolynomial.le_totalDegree hμ)
  have : MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 T = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_le_of_lt (by exact_mod_cast hd) h)
  unfold applyTerm
  rw [this, mul_zero, map_zero]
end PI.OrbJet.OJ
