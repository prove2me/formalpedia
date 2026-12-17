-- Prove2me | solution 1 for ModelDimension.ChowFactor.shiftHom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:23:47.382834+00:00
-- url     : https://prove2.me/submissions/fe7a777e-2196-4693-945e-89103b660b75

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
import Theorems.hex_ef.hex_0d.Thm_ModelDimension_ChowFactor_eval_shiftHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.ChowFactor
noncomputable section
variable {n : ℕ}
namespace ModelDimension.ChowFactor
theorem _root_.solution {x c : Fin n → ℂ} (hc : ∑ j, c j * x j = 1)
    {p : MvPolynomial (Fin n) ℂ} (hp : ∀ u : Fin n → ℂ, ∑ j, u j * x j = 0 → eval u p = 0) :
    shiftHom x c p = 0 := by
  apply MvPolynomial.funext
  intro u
  rw [eval_shiftHom, map_zero]
  apply hp
  have : ∑ j, (u j - c j * ∑ i, u i * x i) * x j =
      ∑ j, u j * x j - (∑ j, c j * x j) * ∑ i, u i * x i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hc]
  ring
end ModelDimension.ChowFactor
