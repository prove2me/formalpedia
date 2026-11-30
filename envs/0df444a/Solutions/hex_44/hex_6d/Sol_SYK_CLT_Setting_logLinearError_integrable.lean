-- Prove2me | solution 1 for SYK.CLT.Setting.logLinearError_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:33.880271+00:00
-- url     : https://prove2.me/submissions/0d1cd442-4197-4e95-bbe6-33437e3261ca

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Theorems.hex_ce.hex_b5.Thm_SYK_CLT_Setting_Y_integrable
public import Theorems.hex_5d.hex_1b.Thm_SYK_CLT_Setting_log_Y_integrable


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    Integrable (S.logLinearError β n)
      (standardGaussianMeasure (S.N n) q) := by
  change Integrable (fun g => S.Y β n g - 1 - Real.log (S.Y β n g)) _
  exact ((S.Y_integrable β n).sub (integrable_const _)).sub
    (S.log_Y_integrable β n)
end Setting
end SYK.CLT
