-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.monAlong_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:50:30.966283+00:00
-- url     : https://prove2.me/submissions/d4641b6e-1817-4a4f-b293-3959615b5a8d

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_0d.hex_fe.Thm_GlobalTheory_FGDepth_DepthAdd_hasSubst_expAlong
import Theorems.hex_d7.hex_97.Thm_GlobalTheory_DepthField_hasSubst_expAlong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)}
  {κ : Type} [Fintype κ] {d : κ → ℕ} (G : ∀ b, LogFGL v (d b)) {ι : κ → Type}
  [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution (γ₁ γ₂ : (Σ b, Fin (d b)) →₀ ℕ) :
    monAlong G u (γ₁ + γ₂) = monAlong G u γ₁ * monAlong G u γ₂ := by
  unfold monAlong
  rw [← subst_mul (hasSubst_expAlong G u), monomial_mul_monomial, one_mul]
end GlobalTheory.FGDepth.DepthAdd
