-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.monAlong_suppIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:46:49.010994+00:00
-- url     : https://prove2.me/submissions/b180f0fc-bc0a-452c-a809-6cdf7afb1082

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_38.hex_4d.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_mono
import Theorems.hex_dc.hex_e9.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_finsuppProd
import Theorems.hex_1d.hex_6e.Thm_GlobalTheory_FGDepth_DepthAdd_expAlong_suppIn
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
theorem _root_.solution (γ : (Σ b, Fin (d b)) →₀ ℕ) (S : Set κ) (h : ∀ x ∈ γ.support, x.1 ∈ S) :
    SuppIn {y : Σ b, ι b | y.1 ∈ S} (monAlong G u γ) := by
  unfold monAlong
  rw [subst_monomial (hasSubst_expAlong G u), map_one, one_mul]
  refine suppIn_finsuppProd γ _ fun x hx => suppIn_mono ?_ (expAlong_suppIn G u x)
  intro y hy
  show y.1 ∈ S
  rw [show y.1 = x.1 from hy]
  exact h x hx
end GlobalTheory.FGDepth.DepthAdd
