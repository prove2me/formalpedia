-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.localLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:21.76179+00:00
-- url     : https://prove2.me/submissions/43cc295e-950c-4fb2-acaa-b910fd597ce2

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
namespace GlobalTheory.SquareZeroLift
theorem _root_.solution (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (g : R)
    [Algebra.FormallyEtale (Localization.Away g) (TensorProduct R (Localization.Away g) A)]
    (C : Type) [CommRing C] [Algebra R C] (hg : IsUnit (algebraMap R C g)) (J : Ideal C)
    (hJ : J ^ 2 = ⊥) (f : A →ₐ[R] C ⧸ J) :
    ∃! α : A →ₐ[R] C, (Ideal.Quotient.mkₐ R J).comp α = f := by
  haveI : Algebra.FormallyEtale R (Localization.Away g) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
  haveI : Algebra.FormallyEtale R (TensorProduct R (Localization.Away g) A) :=
    Algebra.FormallyEtale.comp R (Localization.Away g) _
  have unit : ∀ (P : Type) [CommRing P] [Algebra R P], IsUnit (algebraMap R P g) →
      ∀ y : Submonoid.powers g, IsUnit ((Algebra.ofId R P) (y : R)) := by
    intro P _ _ h y
    obtain ⟨n, hn⟩ := y.2
    rw [← hn]; simp only [map_pow]; exact h.pow n
  let e : Localization.Away g →ₐ[R] C :=
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (unit C hg)
  have hg' : IsUnit (algebraMap R (C ⧸ J) g) := by
    rw [IsScalarTower.algebraMap_apply R C (C ⧸ J)]; exact hg.map _
  let e' : Localization.Away g →ₐ[R] C ⧸ J :=
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (unit (C ⧸ J) hg')
  let F : TensorProduct R (Localization.Away g) A →ₐ[R] C ⧸ J :=
    Algebra.TensorProduct.lift e' f (fun _ _ => Commute.all _ _)
  have hsurj : Function.Surjective (Ideal.Quotient.mkₐ R J) := Ideal.Quotient.mkₐ_surjective R J
  have hnil : IsNilpotent (RingHom.ker (Ideal.Quotient.mkₐ R J : C →+* C ⧸ J)) := by
    refine ⟨2, ?_⟩
    have : RingHom.ker (Ideal.Quotient.mkₐ R J : C →+* C ⧸ J) = J := by
      ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
    rw [this, hJ]; rfl
  refine ⟨(Algebra.FormallySmooth.liftOfSurjective F _ hsurj hnil).comp
    Algebra.TensorProduct.includeRight, ?_, ?_⟩
  · show (Ideal.Quotient.mkₐ R J).comp ((Algebra.FormallySmooth.liftOfSurjective F _ hsurj hnil).comp
      Algebra.TensorProduct.includeRight) = f
    rw [← AlgHom.comp_assoc, Algebra.FormallySmooth.comp_liftOfSurjective]
    ext a; simp [F]
  · intro α hα
    let E1 : TensorProduct R (Localization.Away g) A →ₐ[R] C :=
      Algebra.TensorProduct.lift e α (fun _ _ => Commute.all _ _)
    let E2 : TensorProduct R (Localization.Away g) A →ₐ[R] C :=
      Algebra.FormallySmooth.liftOfSurjective F _ hsurj hnil
    have hE : E1 = E2 := by
      apply Algebra.FormallyUnramified.comp_injective J hJ
      apply Algebra.TensorProduct.ext
      · exact (IsLocalization.algHom_subsingleton (Submonoid.powers g)).elim _ _
      · rw [show E2 = Algebra.FormallySmooth.liftOfSurjective F _ hsurj hnil from rfl]
        ext a
        have h2 := congrArg (fun φ => φ (Algebra.TensorProduct.includeRight a))
          (Algebra.FormallySmooth.comp_liftOfSurjective F _ hsurj hnil)
        simp only [AlgHom.comp_apply] at h2
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, h2]
        simp [E1, F, ← hα]
    have : α = E1.comp Algebra.TensorProduct.includeRight := by ext a; simp [E1]
    rw [this, hE]
end GlobalTheory.SquareZeroLift
