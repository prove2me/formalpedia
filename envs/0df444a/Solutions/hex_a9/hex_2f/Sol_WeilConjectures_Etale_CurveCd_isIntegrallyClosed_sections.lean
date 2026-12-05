-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.isIntegrallyClosed_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:47.376973+00:00
-- url     : https://prove2.me/submissions/60c2bb49-660e-428b-99a2-4a8fd2a5c289

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.isIntegrallyClosed_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Decomposition

/-- Sections of a normal integral scheme over a nonempty open are integrally closed -/
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens) [Nonempty U] :
    IsIntegrallyClosed Γ(X, U) := by
  haveI : FaithfulSMul Γ(X, U) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (X.germToFunctionField_injective U)
  haveI : IsIntegrallyClosedIn Γ(X, U) X.functionField := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨X.germToFunctionField_injective U, fun {y} hy ↦ ?_⟩
    have hloc : ∀ p : U, ∃ V : X.Opens, ∃ _ : p.1 ∈ V, ∃ _ : V ≤ U, ∃ t : Γ(X, V),
        ∀ _ : Nonempty V, X.germToFunctionField V t = y := by
      intro p
      have hyp : IsIntegral (X.presheaf.stalk p.1) (RingHom.id X.functionField y) :=
        IsIntegral.map_of_comp_eq (X.presheaf.germ U p.1 p.2).hom (RingHom.id _)
          (RingHom.ext fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField X p.2 f) hy
      haveI := h p.1
      obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hyp
      obtain ⟨V, hpV, t, ht⟩ := X.presheaf.exists_germ_eq s
      refine ⟨V ⊓ U, ⟨hpV, p.2⟩, inf_le_right, X.presheaf.map (homOfLE inf_le_left).op t,
        fun _ ↦ ?_⟩
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (U := V ⊓ U) (x := p.1) ⟨hpV, p.2⟩
        (X.presheaf.map (homOfLE inf_le_left).op t), X.presheaf.germ_res_apply, ht, hs]
      rfl
    choose V hpV hVU t ht using hloc
    have hne : ∀ p, Nonempty (V p) := fun p ↦ ⟨⟨p.1, hpV p⟩⟩
    have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 V t := by
      intro p q
      haveI : Nonempty (V p ⊓ V q : X.Opens) := by
        obtain ⟨z, hz1, hz2⟩ := nonempty_preirreducible_inter (V p).isOpen (V q).isOpen
          ⟨p.1, hpV p⟩ ⟨q.1, hpV q⟩
        exact ⟨⟨z, hz1, hz2⟩⟩
      apply X.germToFunctionField_injective (V p ⊓ V q)
      haveI := hne p
      haveI := hne q
      change X.presheaf.germ _ _ _ (X.presheaf.map _ (t p)) =
        X.presheaf.germ _ _ _ (X.presheaf.map _ (t q))
      rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
      exact (ht p (hne p)).trans (ht q (hne q)).symm
    obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun p ↦ homOfLE (hVU p))
      (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hpV ⟨x, hx⟩⟩) t hcomp
    refine ⟨s, ?_⟩
    obtain ⟨p⟩ := ‹Nonempty U›
    haveI := hne p
    have hp := ht p (hne p)
    rw [← hs p] at hp
    change X.presheaf.germ _ _ _ (X.presheaf.map _ s) = y at hp
    rw [X.presheaf.germ_res_apply] at hp
    exact hp
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(X, U) X.functionField

end Decomposition

end WeilConjectures.Etale.CurveCd
end

end
