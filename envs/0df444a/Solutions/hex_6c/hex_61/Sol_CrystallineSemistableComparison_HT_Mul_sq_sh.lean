-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.sq_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:56:29.573721+00:00
-- url     : https://prove2.me/submissions/0956da0d-0707-4a43-a5c0-c5f30273c7e6

import Mathlib
import Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Theorems.hex_04.hex_a1.Thm_CrystallineSemistableComparison_HT_Mul_pull_sqC
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Mul
open Pb
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Φ : PDF R C} {Φ' : PDF R' C'}
  {σ : R →+* R'} (m : SMor Φ Φ' σ) {a₁ b₁ a₂ b₂ a₃ b₃ : IdF Φ.A} {a₁' b₁' a₂' b₂' a₃' b₃' : IdF Φ'.A}
  (h : MulOk a₁ b₁ a₂ b₂ a₃ b₃) (h' : MulOk a₁' b₁' a₂' b₂' a₃' b₃')
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution (c : R) (c' : R') (hc : σ c = c') (h₁ : (idS Φ).LeC c a₁ a₂) (k₁ : (idS Φ).LeC c b₁ b₂) (h₂ : m.Le a₂ a₂')
    (k₂ : m.Le b₂ b₂') (h₃ : m.Le a₁ a₁') (k₃ : m.Le b₁ b₁') (h₄ : (idS Φ').LeC c' a₁' a₂') (k₄ : (idS Φ').LeC c' b₁' b₂')
    (n : ℕ) (x : CH.H (sq a₁ b₁) n) :
    (m.sq h₂ k₂).pull n (((idS Φ).sqC c h₁ k₁).pull n x) = ((idS Φ').sqC c' h₄ k₄).pull n ((m.sq h₃ k₃).pull n x) := by
  have key : ∀ (T : C') (x : sqM a₁ b₁ (m.G.obj T)), (m.sq h₂ k₂).τ T (((idS Φ).sqC c h₁ k₁).τ (m.G.obj T) x) =
      ((idS Φ').sqC c' h₄ k₄).τ T ((m.sq h₃ k₃).τ T x) := by
    intro T x
    obtain ⟨x, hx, rfl⟩ := sq_surj a₁ b₁ x
    refine Subtype.ext (congrArg (Ideal.Quotient.mk _) ?_)
    change m.ρ T (algebraMap R _ c * x) = algebraMap R' _ c' * m.ρ T x
    rw [map_mul, m.comm, hc]
  exact pull_sqC _ _ _ _ n (fun f s => key _ (f (s ⋙ m.G))) x
end CrystallineSemistableComparison.HT.Mul
