-- Prove2me | solution 1 for GlobalTheory.LocM.Cocycle.levComp_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:40.093641+00:00
-- url     : https://prove2.me/submissions/a8269aba-4538-4eaa-b708-41f794bcbc38

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidClosed
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfBaseEq
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_5a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCocycleHolds
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_LevelCover_sec_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.Models (LevComp)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cocycle
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
namespace GlobalTheory.LocM.Cocycle
theorem _root_.solution {l₁ l₂ l₃ : Level H} {B₁ B₂ B₃ : Type} [CommRing B₁] [CommRing B₂] [CommRing B₃]
    {b₁ : Base l₁ B₁} {b₂ : Base l₂ B₂} {b₃ : Base l₃ B₃} {S₁ S₂ S₃ : Scheme.{0}} {s₁ : S₁ ⟶ Sp B₁}
    {s₂ : S₂ ⟶ Sp B₂} {s₃ : S₃ ⟶ Sp B₃} (o₁ : Obj Dw l₁ b₁ s₁) (o₂ : Obj Dw l₂ b₂ s₂) (o₃ : Obj Dw l₃ b₃ s₃)
    (h₁ : l₁.Dvd l₂) (h₂ : l₂.Dvd l₃) {r : S₂ ⟶ S₁} {r' : S₃ ⟶ S₂} (ν : SABMap o₂.t o₁.t r)
    (ν' : SABMap o₃.t o₂.t r') (hν : LevComp o₂ o₁ r ν) (hν' : LevComp o₃ o₂ r' ν') :
    ∃ n : SABMap o₃.t o₁.t (r' ≫ r), n.φ = ν'.φ ≫ ν.φ ∧ LevComp o₃ o₁ (r' ≫ r) n := by
  obtain ⟨n, hn⟩ := LevelCover.sab_comp ν' ν rfl
  have hM₂ : 0 < l₂.M := by have := l₂.three_le; omega
  have eM : l₃.M / l₁.M = l₃.M / l₂.M * (l₂.M / l₁.M) := by
    rw [Nat.div_mul_div_comm h₂.1 h₁.1, mul_comm l₃.M, Nat.mul_div_mul_left _ _ hM₂]
  have eA : l₃.A / l₁.A = l₃.A / l₂.A * (l₂.A / l₁.A) := by
    rw [Nat.div_mul_div_comm h₂.2.2 h₁.2.2, mul_comm l₃.A, Nat.mul_div_mul_left _ _ l₂.A_pos]
  refine ⟨n, hn, fun a => ?_, fun a => ?_⟩
  · rw [eM, pow_mul, hn, ← Category.assoc, LevelCover.sec_pow ν' _ _ (hν'.1 a), Category.assoc, hν.1 a,
      Category.assoc]
  · rw [eA, pow_mul, hn, ← Category.assoc, LevelCover.sec_pow ν' _ _ (hν'.2 a), Category.assoc, hν.2 a,
      Category.assoc]
end GlobalTheory.LocM.Cocycle
