-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_lerp_d7eeeee776ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:30.983363+00:00
-- url     : https://prove2.me/submissions/db79733d-6a6e-42ca-bb49-4ced1d048aae

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
theorem _root_.solution (W₀ W₁ : Weight L) (n : ℕ) (f g : Fin A.n → X → ℂ) (s : ℝ) (x : X) :
    ptInner (W₀.lerp W₁ s) n f g x =
      ptInner W₀ n f g x * ((Real.exp (-(n : ℝ) * s * Weight.diff W₁ W₀ x) : ℝ) : ℂ) := by
  have h : ∀ a b : ℝ, Real.exp (-(n : ℝ) * (a + s * b)) =
      Real.exp (-(n : ℝ) * a) * Real.exp (-(n : ℝ) * s * b) := fun a b ↦ by
    rw [← Real.exp_add]; ring_nf
  simp only [ptInner, Weight.lerp, Weight.diff, h]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
