-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.redSub_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:35.882029+00:00
-- url     : https://prove2.me/submissions/8d9507a6-aea9-4132-bbbf-03a7685721c2

import Mathlib
import Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Theorems.hex_6f.hex_28.Thm_CrystallineSemistableComparison_HT_Mul_pair_mk
import Theorems.hex_87.hex_06.Thm_CrystallineSemistableComparison_HT_Mul_redSub_rep
import Theorems.hex_b6.hex_fe.Thm_CrystallineSemistableComparison_HT_Mul_redSub_mk
import Theorems.hex_67.hex_06.Thm_CrystallineSemistableComparison_P_cup_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {r r' u i j : ℕ} (h : r + r' = u) (x : CH.H (B.pdS (nlFun γ' l X q κ') c r).fn i)
    (y : CH.H (B.pdS (nlFun γ' l X q κ') c r').fn j) :
    (redSub q s 𝒱 d c lam hc u).pull (i + j) ((pdPair (nlFun γ' l X q κ') c h).cup rfl x y) =
      (okm (TS γ q l s 𝒱) ((l : A) ^ n) h).pair.cup rfl ((redSub q s 𝒱 d c lam hc r).pull i x) ((redSub q s 𝒱 d c lam hc r').pull j y) := by
  refine CrystallineSemistableComparison.P.cup_pull (pdPair (nlFun γ' l X q κ') c h) (okm (TS γ q l s 𝒱) ((l : A) ^ n) h).pair (redG q s d 𝒱)
    (redSub q s 𝒱 d c lam hc r).τ (redSub q s 𝒱 d c lam hc r').τ (redSub q s 𝒱 d c lam hc u).τ (redSub q s 𝒱 d c lam hc r).nat
    (redSub q s 𝒱 d c lam hc r').nat (redSub q s 𝒱 d c lam hc u).nat (fun T x y => ?_) rfl x y
  obtain ⟨x', hx, e⟩ := redSub_rep q s 𝒱 d c r T x
  obtain ⟨y', hy, e'⟩ := redSub_rep q s 𝒱 d c r' T y
  refine Eq.trans ?_ (congrArg₂ (fun a b => (okm (TS γ q l s 𝒱) ((l : A) ^ n) h).pair.μ T a b)
    (redSub_mk q s 𝒱 d c lam hc r T x x' (Ideal.mem_sup_left hx) e)
    (redSub_mk q s 𝒱 d c lam hc r' T y y' (Ideal.mem_sup_left hy) e')).symm
  refine Eq.trans ?_ (pair_mk (okm (TS γ q l s 𝒱) ((l : A) ^ n) h) T x' y' _ _).symm
  refine redSub_mk q s 𝒱 d c lam hc u T _ (x' * y') _ ?_
  exact (congrArg₂ (fun a b : T.obj.B ⧸ lnT T.obj l n => a * b) e e').trans (map_mul _ _ _).symm
end CrystallineSemistableComparison.HT.Mul
