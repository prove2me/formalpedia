-- Prove2me | solution 1 for CompanionTheory.Lime.T3.abs_rho_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:44:46.045961+00:00
-- url     : https://prove2.me/submissions/50553ace-6068-4b1d-bbf5-55121e851153

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
namespace CompanionTheory.Lime.T3
theorem _root_.solution (a : Fin n) : |rho n a| ≤ n / 2 := by
  unfold rho
  have h1 : ((a : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt a.isLt
  have h2 : (0:ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith
end CompanionTheory.Lime.T3
