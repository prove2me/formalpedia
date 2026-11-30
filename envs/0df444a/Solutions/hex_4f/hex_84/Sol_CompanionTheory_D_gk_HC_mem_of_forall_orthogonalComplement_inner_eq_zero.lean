-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.mem_of_forall_orthogonalComplement_inner_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:30:37.365861+00:00
-- url     : https://prove2.me/submissions/1e41f241-5e57-4cdc-8df1-897ed5bcfda2

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_69.hex_5a.Def_CompanionTheory_AutomorphicTheory_HarishChandraMultiplicity_HCMult
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_28.hex_d2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_GrowthOfBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (T : Submodule ℂ H) [FiniteDimensional ℂ T] {x : H} (h : ∀ y ∈ Tᗮ, ⟪y, x⟫_ℂ = 0) : x ∈ T := by
  rw [← Submodule.orthogonal_orthogonal T]
  exact (Submodule.mem_orthogonal' _ _).2 fun y hy => by rw [← inner_conj_symm, h y hy, map_zero]
end CompanionTheory.D.gk.HC
