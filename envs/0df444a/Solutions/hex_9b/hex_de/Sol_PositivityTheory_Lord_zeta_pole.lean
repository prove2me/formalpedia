-- Prove2me | solution 1 for PositivityTheory.Lord.zeta_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:23.711476+00:00
-- url     : https://prove2.me/submissions/8fdc5f03-941d-4519-a72b-097fa1f8a6bf

import Definitions.hex_ae.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_InvGammaRZo
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaOrd
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Global_differentiable_sub_one_mul_continuedDedekindZeta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Complex NumberField InfinitePlace
open scoped Real
open PositivityTheory PositivityTheory.Lord
open GroundTheory.Global
namespace PositivityTheory.Lord
theorem _root_.solution (K : Type) [Field K] [NumberField K] :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 1 ∧ A 1 ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * continuedDedekindZeta K s = A s := by
  refine ⟨Function.update (fun s => (s - 1) * continuedDedekindZeta K s) 1 (dedekindZeta_residue K : ℂ),
    (differentiable_sub_one_mul_continuedDedekindZeta K).analyticAt 1, ?_, ?_⟩
  · rw [Function.update_apply, if_pos rfl]
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Function.update_apply, if_neg (show s ≠ 1 from hs)]
end PositivityTheory.Lord
