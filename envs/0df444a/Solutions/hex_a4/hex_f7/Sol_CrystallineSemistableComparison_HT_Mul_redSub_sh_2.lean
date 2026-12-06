-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.Mul.redSub_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:41.79965+00:00
-- url     : https://prove2.me/submissions/1dc42d41-d578-4f23-89cb-656c55b15970

import Mathlib
import Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Theorems.hex_04.hex_a1.Thm_CrystallineSemistableComparison_HT_Mul_pull_sqC
import Theorems.hex_fd.hex_eb.Thm_CrystallineSemistableComparison_HT_Mul_redSub_val
import Theorems.hex_87.hex_06.Thm_CrystallineSemistableComparison_HT_Mul_redSub_rep
import Theorems.hex_b6.hex_fe.Thm_CrystallineSemistableComparison_HT_Mul_redSub_mk
import Theorems.hex_6b.hex_4a.Thm_CrystallineSemistableComparison_HT_Mul_i_c
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {I : Ideal A} {γ : DividedPowers I}
  {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {l n : ℕ}
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (s : ℕ) (𝒱 : Set X.Opens) (d : RedIn γ' κ' γ l n)
  {Λ : Type} [CommRing Λ] (c : Λ →+* R) (lam : Λ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution {t : Λ} (ht : c t ∈ I') (ht' : lam t ∈ I) {r r' : ℕ} (k : ℕ) (h : r + k = r') (j : ℕ)
    (x : CH.H (B.pdS (nlFun γ' l X q κ') c r).fn j) :
    (redSub q s 𝒱 d c lam hc r').pull j ((pdSh (nlFun γ' l X q κ') c ht k h).pull j x) =
      (shm (TS γ q l s 𝒱) ht' ((l : A) ^ n) k h).pull j ((redSub q s 𝒱 d c lam hc r).pull j x) := by
  have key : ∀ (T : (TS γ q l s 𝒱).FullSubcategory) (x : (B.pdS (nlFun γ' l X q κ') c r).S (redObj T.obj d T.property.1)),
      (redSub q s 𝒱 d c lam hc r').τ T ((pdSh (nlFun γ' l X q κ') c ht k h).τ (redObj T.obj d T.property.1) x) =
        (shm (TS γ q l s 𝒱) ht' ((l : A) ^ n) k h).τ T ((redSub q s 𝒱 d c lam hc r).τ T x) := by
    intro T x
    obtain ⟨y, hy, e⟩ := redSub_rep q s 𝒱 d c r T x
    rw [redSub_mk q s 𝒱 d c lam hc r T x y (Ideal.mem_sup_left hy) e]
    refine Subtype.ext ((redSub_val q s 𝒱 d c lam hc r' T _ (T.obj.i (lam t ^ k) * y) ?_).trans rfl)
    refine Eq.trans (congrArg₂ (fun a b : T.obj.B ⧸ lnT T.obj l n => a * b) (i_c q s 𝒱 d c lam hc T (t ^ k)) e) ?_
    rw [map_pow lam, map_mul]
  exact pull_sqC _ _ _ _ j (fun f s' => key _ (f (s' ⋙ redG q s d 𝒱))) x
end CrystallineSemistableComparison.HT.Mul
