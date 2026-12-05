-- Prove2me | solution 1 for WeilConjectures.Etale.psi_sig_self
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:58.370467+00:00
-- url     : https://prove2.me/submissions/cdfc74b7-feaa-4fd8-ad90-410a14497f86

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.psi_sig_self`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

namespace WeilConjectures.Etale

namespace RSLs1o2

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Etale g] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

private abbrev selfN : Nbhd s' := ⟨Scheme.Etale.mk (𝟙 X'), Over.homMk s' (Category.comp_id s')⟩

private abbrev selfN' : Nbhd (s' ≫ g) := ⟨Scheme.Etale.mk g, Over.homMk s' rfl⟩

private def graphT : selfN s' ⟶ (bcN g s').obj (selfN' g s') :=
  ⟨MorphismProperty.Over.homMk (pullback.lift (𝟙 X') (𝟙 X') rfl) (pullback.lift_snd _ _ _) trivial, by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (s' ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (s' ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm))⟩

omit [AlgebraicGeometry.Etale g] in
private lemma lift_fst_id {Y : Scheme.{u}} (c : Y ⟶ X') :
    c ≫ pullback.lift (𝟙 X') (𝟙 X') (rfl : 𝟙 X' ≫ g = 𝟙 X' ≫ g) ≫ pullback.fst g g = c := by
  rw [pullback.lift_fst, Category.comp_id]

end RSLs1o2

open RSLs1o2 in

/-- Compatibility of the canonical maps from strict henselizations -/
theorem _root_.solution {X X' : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Etale g] [IsAffine X']
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X') :
    psi g s' ≫ @sig _ _ _ _ (s' ≫ g)
      (⟨Scheme.Etale.mk g, Over.homMk s' rfl⟩ : Nbhd (s' ≫ g)) ‹IsAffine X'› = tc s' := by
  obtain ⟨k, ⟨c⟩⟩ := exists_I₀_hom s' (selfN s')
  have hk : IsAffine ((J₀ s').obj k).1.left := ((incl s').obj k).2
  have h0 : IsAffine (selfN' g s').1.left := ‹IsAffine X'›
  have hc : c.1.left ≫ 𝟙 X' = ((J₀ s').obj k).1.hom := MorphismProperty.Over.w c.1
  refine (psi_sig g s' (selfN' g s') ((J₀ s').obj k) (c ≫ graphT g s')).trans ?_
  refine (congrArg (sig s' ((J₀ s').obj k) ≫ ·) ((Category.assoc _ _ _).trans
    (lift_fst_id g c.1.left))).trans ?_
  refine (congrArg (sig s' ((J₀ s').obj k) ≫ ·) ((Category.comp_id _).symm.trans hc)).trans ?_
  exact (congrArg (· ≫ ((J₀ s').obj k).1.hom) (cD_π_app s' k)).symm.trans (htc s' k)

end WeilConjectures.Etale
end

end
