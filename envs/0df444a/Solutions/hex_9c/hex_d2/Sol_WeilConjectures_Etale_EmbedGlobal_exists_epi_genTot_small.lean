-- Prove2me | solution 1 for WeilConjectures.Etale.EmbedGlobal.exists_epi_genTot_small
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:02.788412+00:00
-- url     : https://prove2.me/submissions/acc1e9ad-b71d-40d6-807c-4335f79f8b90

import Mathlib
import Definitions.hex_de.hex_e6.Def_WeilConjectures_Etale_SmallGeneratorsHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
import Theorems.hex_01.hex_5e.Thm_WeilConjectures_Etale_Embed_mono_of_forall_injOver
import Theorems.hex_37.hex_a0.Thm_WeilConjectures_Etale_EmbedGlobal_exists_finset_of_local_closeds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EmbedGlobal.exists_epi_genTot_small`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private FiniteFields.Etale.middleLiftCover FiniteFields.Etale.relationCover FiniteFields.Etale.relationPointCover FiniteFields.Etale.relationPointIndex FiniteFields.Etale.relationPointMiddleCoefficient FiniteFields.Etale.relationPointMiddleSubgroup FiniteFields.Etale.relationPointParameter FiniteFields.Etale.relationPointScheme FiniteFields.Etale.relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private middleLiftCover relationCover relationPointCover relationPointIndex relationPointMiddleCoefficient relationPointMiddleSubgroup relationPointParameter relationPointScheme relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

section LocalConstantExtension

variable {X : Scheme.{u}} (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact) (A C : Ab.{u + 1})
  (eA : S.X₁ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj A)
  (eC : S.X₃ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C)
  [Finite (ToType A)] [Finite (ToType C)]

include hS

include A eA

private instance relationPointMiddleCoefficient_finite
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Finite (ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) := by
  let f : ToType A × ToType C →
      ToType (relationPointMiddleCoefficient S hS A C eA eC j y) :=
    fun ac => ⟨relationPointParameter S hS A C eA eC j y ac, ⟨ac, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨z, ⟨ac, rfl⟩⟩
  exact ⟨ac, rfl⟩

end LocalConstantExtension

section GlobalConstantExtension

variable {X : Scheme.{u}}
  (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact)

include hS

end GlobalConstantExtension

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.smallEtaleMap FiniteFields.Etale.smallEtaleMap_compatiblePreserving FiniteFields.Etale.smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private smallEtaleMap smallEtaleMap_compatiblePreserving smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open CategoryTheory.MorphismProperty

universe u

private instance smallEtaleMap_isContinuous {X : Scheme.{u}} (U : SmallEtaleSite X) :
    (smallEtaleMap U).IsContinuous
      (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (smallEtaleMap_compatiblePreserving U) (smallEtaleMap_coverPreserving U)

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.finiteLocallyConstantMorphismCoefficient FiniteFields.Etale.finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace FiniteFields.Etale
open private finiteLocallyConstantMorphismCoefficient finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

private instance finiteLocallyConstantCokernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (cokernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := Q.coefficient_finite j.1.2
  apply Finite.of_surjective
    (cokernel.π (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.epi_iff_surjective]
  infer_instance

end FiniteFields.Etale
end

end

section

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_sheafGG

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped ZeroObject

namespace WeilConjectures.Etale.EmbedGlobal

open WeilConjectures.Etale.Embed (stk InjOver epi_stk_map_iff injOver_zero_iff injOver_spread mono_of_forall_injOver)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- A constructible torsion sheaf on a noetherian scheme is a quotient of finitely many small generators -/
theorem _root_.solution [IsNoetherian X] {G : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) :
    ∃ S : Finset (Gen G), (∀ a ∈ S, IsSmallEt a.V) ∧ Epi (genTot S) := by
  classical
  let P : Finset (Gen G) → X → Prop := fun S y ↦ (∀ a ∈ S, IsSmallEt a.V) ∧
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      s default = y → Epi ((stk s).map (genTot S))
  have hloc : ∀ x : X, ∃ S, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → P S y := by
    intro x
    obtain ⟨S, hSs, hS⟩ := exists_finset_epi_stk_small hG x
    have hQ : IsConstructibleTorsion (cokernel (genTot S)) :=
      isConstructibleTorsion_cokernel (genTot S) (isConstructibleTorsion_C S) hG
    have h0 : InjOver (0 : cokernel (genTot S) ⟶ 0) x := by
      rw [injOver_zero_iff]
      intro Ω _ _ s hs
      exact (epi_stk_map_iff s _).1 (hS Ω s hs)
    obtain ⟨O, hO, hxO, hspread⟩ := injOver_spread hQ _ h0
    refine ⟨S, O, hO, hxO, fun y hyO hxy ↦ ⟨hSs, fun Ω _ _ s hs ↦ ?_⟩⟩
    have h1 := hspread y hyO hxy
    rw [injOver_zero_iff] at h1
    exact (epi_stk_map_iff s _).2 (h1 Ω s hs)
  obtain ⟨𝒮, h𝒮⟩ := exists_finset_of_local_closeds P hloc
  let 𝒮' := 𝒮.filter fun T ↦ ∀ a ∈ T, IsSmallEt a.V
  let S : Finset (Gen G) := 𝒮'.sup id
  have hSs : ∀ a ∈ S, IsSmallEt a.V := by
    intro a ha
    obtain ⟨T, hT, haT⟩ := Finset.mem_sup.1 ha
    exact (Finset.mem_filter.1 hT).2 a haT
  refine ⟨S, hSs, ?_⟩
  have hall : ∀ y : X, InjOver (0 : cokernel (genTot S) ⟶ 0) y := by
    intro y
    obtain ⟨T, hT, hTs, hPT⟩ := h𝒮 y
    have hTS : T ⊆ S := Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hT, hTs⟩)
    rw [injOver_zero_iff]
    intro Ω _ _ s hs
    rw [← epi_stk_map_iff]
    have h1 := hPT Ω s hs
    rw [← incl_genTot hTS, Functor.map_comp] at h1
    exact epi_of_epi ((stk s).map (incl hTS)) _
  have hmono := mono_of_forall_injOver (0 : cokernel (genTot S) ⟶ 0) hall
  exact Preadditive.epi_of_isZero_cokernel _ (IsZero.of_mono_zero (cokernel (genTot S)) 0)

end WeilConjectures.Etale.EmbedGlobal
end

end
