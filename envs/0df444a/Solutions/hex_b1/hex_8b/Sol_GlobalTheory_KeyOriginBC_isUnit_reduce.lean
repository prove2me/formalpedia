-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.isUnit_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:08.135739+00:00
-- url     : https://prove2.me/submissions/fa07762e-265d-4963-bb62-7623602a2dd3

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution {T O : Type} [CommRing T] [IsLocalRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
  {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
  (EA : Type) [CommRing EA] [Algebra A[X] EA] [Algebra A EA] [IsScalarTower A A[X] EA]
  (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
  (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
  (ρ : Localization.AtPrime QA →+* A)
  (hρA : ρ.comp (algebraMap A (Localization.AtPrime QA)) = RingHom.id A)
  (hρX : ρ (algebraMap A[X] (Localization.AtPrime QA) Polynomial.X) = 0)
  (hmax : (maximalIdeal O).comap (algebraMap T[X] O) = GlobalTheory.KeyOriginCut.originIdeal T)
  (hloc₁ : IsLocalHom i₁)
  (hcong : ∀ z : Ext f EA, algebraMap T O (i₁ (reduce f EA QA ρ hρA hρX z)) -
      glue f i i₁ EA QA jA hcomp hj z ∈ Ideal.span {algebraMap T[X] O Polynomial.X}) :
    ∀ y : (ideal₁ f i i₁ EA QA jA hcomp hj).primeCompl, IsUnit (reduce f EA QA ρ hρA hρX y) := by
  rintro ⟨y, hy⟩
  have hX : Ideal.span {algebraMap T[X] O Polynomial.X} ≤ maximalIdeal O := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show Polynomial.X ∈ (maximalIdeal O).comap (algebraMap T[X] O)
    rw [hmax]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hg : glue f i i₁ EA QA jA hcomp hj y ∉ maximalIdeal O := hy
  have hr : algebraMap T O (i₁ (reduce f EA QA ρ hρA hρX y)) ∉ maximalIdeal O := by
    intro h
    apply hg
    have := hX (hcong y)
    have h2 := (maximalIdeal O).sub_mem h this
    simpa using h2
  have hT : i₁ (reduce f EA QA ρ hρA hρX y) ∉ maximalIdeal T := by
    intro h; apply hr
    rw [IsScalarTower.algebraMap_apply T T[X] O]
    show Polynomial.C _ ∈ (maximalIdeal O).comap (algebraMap T[X] O)
    rw [hmax]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h)
  have hu : IsUnit (i₁ (reduce f EA QA ρ hρA hρX y)) := by
    by_contra h'; exact hT ((IsLocalRing.mem_maximalIdeal _).2 h')
  exact isUnit_of_map_unit i₁ _ hu
end GlobalTheory.KeyOriginBC
