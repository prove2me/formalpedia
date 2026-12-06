-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.res_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:46:49.471744+00:00
-- url     : https://prove2.me/submissions/140eed1b-220b-48d4-9d00-4f64013750ae

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_6f.hex_8a.Thm_CrystallineSemistableComparison_Pb_incl_std
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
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
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
variable {γ q l s 𝒱}
variable {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {n : ℕ} (d : RedIn γ' κ' γ l n)
variable {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* R) (lam : Λ₀ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
namespace CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
theorem _root_.solution (r j : ℕ) (a : A) (z : HG (TS γ q l s {⊤}) r j) :
    ((incl (le_top' γ q l s 𝒱)).sq (incl_std _ (some (r : ℤ)) a) (incl_std _ (some ((r : ℤ) + 1)) a)).pull j
      (redG' (TS γ q l s {⊤}) a r j z) = redG' (TS γ q l s 𝒱) a r j (resG 𝒱 r j z) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun t => ?_))
  obtain ⟨y, hy, e⟩ := sq_surj _ _ (z.1 (t ⋙ (incl (le_top' γ q l s 𝒱)).G))
  change ((incl (le_top' γ q l s 𝒱)).sq (incl_std _ (some (r : ℤ)) a) (incl_std _ (some ((r : ℤ) + 1)) a)).τ _
      ((sqLe (fun _ => le_sup_left) fun _ => le_sup_left).τ _ (z.1 (t ⋙ (incl (le_top' γ q l s 𝒱)).G))) =
    (sqLe (fun _ => le_sup_left) fun _ => le_sup_left).τ _
      (((incl (le_top' γ q l s 𝒱)).sq (incl_fil _ (r : ℤ)) (incl_fil _ ((r : ℤ) + 1))).τ _ (z.1 (t ⋙ (incl (le_top' γ q l s 𝒱)).G)))
  rw [← e]
  rfl
end CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
