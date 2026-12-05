-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.canonicalBC_identity_closedPoint_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:55.75645+00:00
-- url     : https://prove2.me/submissions/b13402ba-5f4b-41ea-ab7b-25d8945f4331

import Mathlib
import Definitions.hex_7a.hex_17.Def_WeilConjectures_Etale_HenselianSpecSections
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.canonicalBC_identity_closedPoint_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
namespace WeilConjectures.TraceFormula.Glue
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem canonicalBC_identity_field_neighborhood_surjective (κ : Type) [Field κ] [IsSepClosed κ] :
    Function.Surjective (ιR (𝟙 (Spec (.of κ))) (.of κ) (𝟙 (Spec (.of κ)))
      (𝟙 (CommRingCat.of κ)) (by simp)) := by
  let s : Spec (.of κ) ⟶ Spec (.of κ) := 𝟙 _
  let ι : CommRingCat.of κ ⟶ OSh s := ιR s (.of κ) (𝟙 _) (𝟙 _) (by simp [s])
  intro x
  obtain ⟨R, g, hg, ψ, h, r, hr⟩ := exists_ιR s x
  have : Etale (Spec.map ψ) := by
    have : Etale (Spec.map ψ ≫ g) := by rw [h]; dsimp [s]; infer_instance
    exact Etale.of_comp _ g
  obtain ⟨h', hcomp⟩ := ιR_etaleExt s R (.of κ) g ψ h ψ (𝟙 _) (by simp)
  have hcomp' : ψ ≫ ι = ιR s R g ψ h := by
    dsimp [ι]
    simpa only [h, s] using hcomp
  refine ⟨ψ r, ?_⟩
  have hx := congrArg (fun f : R ⟶ OSh s ↦ f r) hcomp'
  change ι (ψ r) = ιR s R g ψ h r at hx
  rw [hr] at hx
  exact hx

theorem canonicalBC_identity_shTo_injective (κ : Type) [Field κ] [IsSepClosed κ] :
    Function.Injective (shToΩ (𝟙 (Spec (.of κ)))) := by
  let s : Spec (.of κ) ⟶ Spec (.of κ) := 𝟙 _
  let ι : CommRingCat.of κ ⟶ OSh s := ιR s (.of κ) (𝟙 _) (𝟙 _) (by simp [s])
  have hι : Function.Surjective ι := canonicalBC_identity_field_neighborhood_surjective κ
  have he : ι ≫ shToΩ s = 𝟙 _ := ιR_shToΩ s (.of κ) (𝟙 _) (𝟙 _) (by simp [s])
  intro x y hxy
  obtain ⟨a, rfl⟩ := hι x
  obtain ⟨b, rfl⟩ := hι y
  have hab : a = b := by
    have h' := hxy
    change (ι ≫ shToΩ s) a = (ι ≫ shToΩ s) b at h'
    simpa only [he, CategoryTheory.ConcreteCategory.id_apply] using h'
  rw [hab]

/-- The closed fibre of the strict henselization of a separably closed field -/
theorem _root_.solution (κ : Type) [Field κ] [IsSepClosed κ] :
    IsIso (HenselPair.specMk (IsLocalRing.maximalIdeal (OSh (𝟙 (Spec (.of κ)))))) := by
  let s : Spec (.of κ) ⟶ Spec (.of κ) := 𝟙 _
  have hinj : Function.Injective (shToΩ s) := canonicalBC_identity_shTo_injective κ
  have hm : IsLocalRing.maximalIdeal (OSh s) = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hx0 : shToΩ s x = 0 := (mem_maximalIdeal_iff s x).1 hx
      change x = 0
      apply hinj
      simpa using hx0
    · exact bot_le
  let f := CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s)))
  have hf : Function.Bijective f := by
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    intro a b hab
    have hmem : a - b ∈ IsLocalRing.maximalIdeal (OSh s) := Ideal.Quotient.eq.mp hab
    rw [hm, Ideal.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 hf
  change IsIso (Spec.map f)
  infer_instance

end WeilConjectures.TraceFormula.Glue
end

end
