-- Prove2me | solution 1 for GlobalTheory.Mass.FiniteClasses.of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:10.736395+00:00
-- url     : https://prove2.me/submissions/977090ed-fc7e-461f-ad74-90f5cd681a79

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}
namespace GlobalTheory.Mass
namespace FiniteClasses
theorem _root_.solution (h : FiniteClasses Γ K') (hle : K' ≤ K) (hi : K'.relIndex K ≠ 0) :
    FiniteClasses Γ K := by
  haveI := h.1
  haveI : Finite (K ⧸ K'.subgroupOf K) := Nat.finite_of_card_ne_zero hi
  refine ⟨Finite.of_surjective (fun c : ClassSet Γ K' => (DoubleCoset.mk Γ K c.out : ClassSet Γ K)) fun c => ?_,
    fun g => ?_⟩
  · induction c using Quotient.inductionOn' with
    | h g =>
      obtain ⟨γ, k, hγ, hk, e⟩ := DoubleCoset.mk_out_eq_mul Γ K' g
      exact ⟨DoubleCoset.mk Γ K' g, ((DoubleCoset.eq Γ K _ _).2 ⟨γ, hγ, k, hle hk, e⟩).symm⟩
  · haveI := h.2 g
    let f : stabAt Γ K g → K ⧸ K'.subgroupOf K := fun x => QuotientGroup.mk ⟨_, x.2⟩
    let s : (K ⧸ K'.subgroupOf K) → stabAt Γ K g := fun q =>
      Classical.epsilon (h := ⟨⟨1, one_mem_stabAt Γ K g⟩⟩) fun x => f x = q
    have hs : ∀ x, f (s (f x)) = f x := fun x => Classical.epsilon_spec (p := fun y => f y = f x) ⟨x, rfl⟩
    have hm : ∀ x : stabAt Γ K g, (s (f x)).1⁻¹ * x.1 ∈ stabAt Γ K' g := fun x => by
      have h1 : (g⁻¹ * ((s (f x)).1 : G) * g)⁻¹ * (g⁻¹ * (x.1 : G) * g) ∈ K' :=
        (QuotientGroup.eq (s := K'.subgroupOf K)).1 (hs x)
      change g⁻¹ * (((s (f x)).1 : G)⁻¹ * (x.1 : G)) * g ∈ K'
      convert h1 using 1
      group
    refine Finite.of_injective (fun x => (f x, (⟨_, hm x⟩ : stabAt Γ K' g))) fun x y e => ?_
    have e1 : f x = f y := congrArg Prod.fst e
    have e2 : (s (f x)).1⁻¹ * x.1 = (s (f y)).1⁻¹ * y.1 := congrArg (fun p => p.2.1) e
    rw [e1] at e2
    exact Subtype.ext (mul_left_cancel e2)
end FiniteClasses
end GlobalTheory.Mass
