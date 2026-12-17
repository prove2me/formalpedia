-- Prove2me | solution 1 for GlobalTheory.LevLift.card_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:43:52.238477+00:00
-- url     : https://prove2.me/submissions/d615d3c2-889b-490c-9a15-1bbc8b2bf104

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackSelf
import Definitions.hex_8d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTorsionLift
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_cc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueSymplecticLevelLiftClosedPoint
import Theorems.hex_54.hex_20.Thm_GlobalTheory_FrameBasis_IsBas_card_eq
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_FrameCmp_Cmp_card_eq
import Theorems.hex_72.hex_10.Thm_GlobalTheory_FrameCmp_GeoCmp_card_eq
import Theorems.hex_b8.hex_c4.Thm_GlobalTheory_FrameGen_card_eq
import Theorems.hex_3a.hex_f3.Thm_GlobalTheory_ResultantNorm_card_eq
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.LevLift
variable {G : Type} [CommGroup G] {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} [NeZero n] (f : (J → ℤ) → G)
  (hadd : ∀ a b, f (a + b) = f a * f b) (hker : ∀ a, f a = 1 ↔ ∃ b, a = n • b)
include hadd hker
theorem _root_.solution (htors : ∀ a, f a ^ n = 1) (hsurj : ∀ x : G, x ^ n = 1 → ∃ a, f a = x) :
    Nat.card {x : G // x ^ n = 1} = n ^ Fintype.card J := by
  have hf0 : f 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_mul.mp this
  have hsub : ∀ a b, f (a - b) = f a * (f b)⁻¹ := by
    intro a b; have := hadd (a - b) b; rw [sub_add_cancel] at this; rw [this]; group
  let lift : (J → ZMod n) → (J → ℤ) := fun a j => ((a j).val : ℤ)
  have hL : ∀ a : J → ℤ, f (lift (fun j => (a j : ZMod n))) = f a := by
    intro a
    have h1 : f (lift (fun j => (a j : ZMod n)) - a) = 1 := by
      rw [hker]
      refine ⟨fun j => -(a j / n), funext fun j => ?_⟩
      simp only [lift, Pi.sub_apply, Pi.smul_apply, ZMod.val_intCast, nsmul_eq_mul]
      have := Int.emod_add_mul_ediv (a j) n
      linarith
    rw [hsub] at h1
    exact (mul_inv_eq_one.mp h1)
  let F : (J → ZMod n) → {x : G // x ^ n = 1} := fun a => ⟨f (lift a), htors _⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      have hab' : f (lift a) = f (lift b) := congrArg Subtype.val hab
      have h1 : f (lift a - lift b) = 1 := by rw [hsub, hab', mul_inv_cancel]
      obtain ⟨c, hc⟩ := (hker _).mp h1
      funext j
      have := congrArg (Int.cast : ℤ → ZMod n) (congrFun hc j)
      simp only [lift, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, ZMod.natCast_self, zero_mul] at this
      exact sub_eq_zero.mp this
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hsurj x hx
      exact ⟨fun j => (a j : ZMod n), Subtype.ext (hL a)⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
