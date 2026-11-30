-- Prove2me | solution 1 for CompanionTheory.Lime.T3.re_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:45:15.554154+00:00
-- url     : https://prove2.me/submissions/f73d3604-7cb2-4514-92ce-0869e432eac4

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner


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
theorem _root_.solution (hU : IsInfUnitary ε E) (a b : Fin n) (x : M) :
    RCLike.re (inner ℂ ((E a b * E b a) x) x) = (if ε b = ε a then 1 else -1) * ‖E b a x‖ ^ 2 := by
  rw [Module.End.mul_apply, hU a b, inner_self_eq_norm_sq_to_K]
  unfold adjSign
  by_cases h : ε b = ε a
  · have h' : ε a = ε b := h.symm
    rw [if_pos h', if_pos h, one_mul, one_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  · have h' : ¬ ε a = ε b := fun e => h e.symm
    rw [if_neg h', if_neg h, neg_mul, one_mul, neg_mul, one_mul, map_neg, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
end CompanionTheory.Lime.T3
