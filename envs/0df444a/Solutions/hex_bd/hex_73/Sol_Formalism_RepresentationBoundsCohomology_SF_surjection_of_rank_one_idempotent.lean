-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.surjection_of_rank_one_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:55:20.816791+00:00
-- url     : https://prove2.me/submissions/5aab7109-e4ab-41c4-b136-2a91c86e422b

import Definitions.hex_15.hex_fc.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_SurjectionRankOneIdempotent
import Definitions.hex_50.hex_81.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Normal
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
import Theorems.hex_49.hex_7e.Thm_Formalism_RepresentationBoundsCohomology_SF_rank_one_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.ringDataObjects
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (A : Type) [Ring A]
    (n : Type) [Fintype n] [DecidableEq n] (ρ : A →+* Matrix n n O) (e₁ : A)
    (hsurj : Function.Surjective ρ) (he : e₁ * e₁ = e₁)
    (hrk : ((ρ e₁).map (algebraMap O (FractionRing O))).rank = 1) : SurjectionRankOneIdempotent O A n ρ e₁ := by
  have hE : ρ e₁ * ρ e₁ = ρ e₁ := by rw [← map_mul, he]
  obtain ⟨v, w, hvw, hwv⟩ := rank_one_factor O n (ρ e₁) hE hrk
  have hmap : ∀ i, ∑ j, ρ e₁ i j * v j = v i := fun i => by
    simp only [hvw]
    rw [show ∑ j, v i * w j * v j = v i * ∑ j, w j * v j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hwv, mul_one]
  have hfix : e₁ • (show LatM O O n ρ from v) = (show LatM O O n ρ from v) := by
    funext i
    show ∑ j, ρ e₁ i j • v j = v i
    simpa only [smul_eq_mul] using hmap i
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfix, ?_⟩
  · intro a u x
    funext i
    show (∑ j, ρ a i j • u j) • x = ∑ j, ρ a i j • (u j • x)
    rw [Finset.sum_smul]
    simp only [smul_eq_mul, mul_smul]
  · intro m hm
    refine ⟨∑ j, w j • m j, ?_⟩
    conv_lhs => rw [← hm]
    funext i
    show ∑ j, ρ e₁ i j • m j = v i • ∑ j, w j • m j
    simp only [hvw, mul_smul, Finset.smul_sum]
  · intro a u
    funext i
    show algebraMap O (FractionRing O) (∑ j, ρ a i j • u j) =
      ∑ j, ρ a i j • algebraMap O (FractionRing O) (u j)
    rw [map_sum]
    simp [Algebra.smul_def]
  · intro a u
    funext i
    show (1 : Submodule O (FractionRing O)).mkQ (∑ j, ρ a i j • u j) =
      ∑ j, ρ a i j • (1 : Submodule O (FractionRing O)).mkQ (u j)
    rw [map_sum]
    simp only [map_smul]
  · intro u x
    funext i
    show u i • Submodule.Quotient.mk x = (1 : Submodule O (FractionRing O)).mkQ (x * algebraMap O (FractionRing O) (u i))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_comm]
  · intro u u' h
    funext i
    exact IsFractionRing.injective O (FractionRing O) (congrFun h i)
  · intro q
    choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
    exact ⟨y, funext hy⟩
  · ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have hi : ∀ i, ∃ c : O, algebraMap O (FractionRing O) c = u i := fun i => by
        have h' : (1 : Submodule O (FractionRing O)).mkQ (u i) = 0 := congrFun h i
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at h'
        exact h'
      choose c hc using hi
      exact ⟨c, funext hc⟩
    · rintro ⟨c, rfl⟩
      funext i
      show (1 : Submodule O (FractionRing O)).mkQ (algebraMap O (FractionRing O) (c i)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
      exact ⟨c i, rfl⟩
  · intro u
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O)
      (Finset.univ : Finset n) (fun i => (u i : FractionRing O))
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    choose c hc using fun i => hb i (Finset.mem_univ i)
    exact ⟨c, funext fun i => (hc i).trans rfl⟩
  · intro u
    obtain ⟨c, hc⟩ := hsurj (Matrix.of fun i j => u i * w j)
    refine ⟨c, ?_⟩
    have hms : (c * e₁) • (show LatM O O n ρ from v) = c • e₁ • (show LatM O O n ρ from v) :=
      mul_smul _ _ _
    refine hms.trans ?_
    rw [hfix]
    funext i
    show ∑ j, ρ c i j • v j = u i
    simp only [hc, Matrix.of_apply, smul_eq_mul]
    rw [show ∑ j, u i * w j * v j = u i * ∑ j, w j * v j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hwv, mul_one]
end Formalism.RepresentationBoundsCohomology.SF
