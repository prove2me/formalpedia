-- Prove2me | solution 1 for WeilConjectures.Etale.exists_formalSectionMaps
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:58.668273+00:00
-- url     : https://prove2.me/submissions/92a3b44b-a095-427c-b8b0-de77caf735ad

import Mathlib
import Theorems.hex_f0.hex_ce.Thm_WeilConjectures_Etale_levelSection_restrict
import Theorems.hex_a1.hex_72.Thm_WeilConjectures_Etale_levelSection_structure
import Theorems.hex_b3.hex_b2.Thm_WeilConjectures_Etale_levelSectionsEquiv_projection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_formalSectionMaps`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- Compatible trivializations give ring maps $\Gamma(E)\to A[[t]]$ -/
theorem _root_.solution (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) (e : ∀ m, Trivialization U E r m)
    (he : ∀ (m n : ℕ) (h : m ≤ n), restrictTrivialization U E r h (e n) = e m)
    (hθ : ∀ m, Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop)) :
    ∃ ψ : Fin r → (Γ(E.left, ⊤) →+* PowerSeries A),
      (∀ i s, ψ i (sectionRingMap (E.hom ≫ U.ι) s) = s) ∧
      ∀ m i b, levelSectionsEquiv U m (hθ m) (Ideal.Quotient.mk (powerIdeal A m) (ψ i b)) =
        (levelSection U E r m (e m) i).appTop b := by
  let I : Ideal (PowerSeries A) := Ideal.span {PowerSeries.X}
  have hI : ∀ n, powerIdeal A n = I ^ (n + 1) := fun n ↦ (Ideal.span_singleton_pow _ _).symm
  let χ : ∀ n, Fin r → (Γ(E.left, ⊤) →+* powerQuotient A n) := fun n i ↦
    (levelSectionsEquiv U n (hθ n)).symm.toRingHom.comp
      (levelSection U E r n (e n) i).appTop.hom
  have hχ : ∀ i {m n : ℕ} (h : m ≤ n) b, powerProjection A h (χ n i b) = χ m i b := by
    intro i m n h b
    apply (levelSectionsEquiv U m (hθ m)).injective
    rw [levelSectionsEquiv_projection U h (hθ m) (hθ n)]
    simp only [χ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    rw [← he m n h, levelSection_restrict U E r h (e n) i, Scheme.Hom.comp_appTop]
    rfl
  let f : Fin r → ∀ n, (Γ(E.left, ⊤) →+* PowerSeries A ⧸ I ^ (n + 1)) := fun i n ↦
    (Ideal.quotEquivOfEq (hI n)).toRingHom.comp (χ n i)
  have hmono : StrictMono (fun n : ℕ ↦ n + 1) := fun _ _ h ↦ Nat.succ_lt_succ h
  have hf : ∀ i {m : ℕ}, (Ideal.Quotient.factorPow I (hmono.monotone m.le_succ)).comp
      (f i (m + 1)) = f i m := by
    intro i m
    ext b
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (χ (m + 1) i b)
    have h1 : χ m i b = Ideal.Quotient.mk (powerIdeal A m) w := by
      rw [← hχ i m.le_succ b, ← hw]; rfl
    simp only [f, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, h1, ← hw, Ideal.quotEquivOfEq_mk]
    rfl
  haveI : IsAdicComplete I (PowerSeries A) :=
    inferInstanceAs (IsAdicComplete (Ideal.span {PowerSeries.X}) (PowerSeries A))
  let ψ : Fin r → (Γ(E.left, ⊤) →+* PowerSeries A) := fun i ↦
    IsAdicComplete.StrictMono.liftRingHom I hmono (f i) (hf i)
  have hψχ : ∀ m i b, Ideal.Quotient.mk (powerIdeal A m) (ψ i b) = χ m i b := by
    intro m i b
    apply (Ideal.quotEquivOfEq (hI m)).injective
    rw [Ideal.quotEquivOfEq_mk]
    exact IsAdicComplete.StrictMono.mk_liftRingHom I hmono (f i) (hf i) (n := m) b

  have hlin : ∀ m i s, χ m i (sectionRingMap (E.hom ≫ U.ι) s) =
      Ideal.Quotient.mk (powerIdeal A m) s := by
    intro m i s
    apply (levelSectionsEquiv U m (hθ m)).injective
    have key : (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries A))).inv ≫
        (E.hom ≫ U.ι).appTop ≫ (levelSection U E r m (e m) i).appTop =
        CommRingCat.ofHom (Ideal.Quotient.mk (powerIdeal A m)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
            (levelQuotientProjection U m).appTop := by
      rw [← Scheme.Hom.comp_appTop, levelSection_structure, Scheme.Hom.comp_appTop,
        ← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
    have := congrArg (fun φ : CommRingCat.of (PowerSeries A) ⟶ Γ(level U m, ⊤) ↦ φ s) key
    simp only [χ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact this
  refine ⟨ψ, fun i s ↦ ?_, fun m i b ↦ ?_⟩
  · let g : ∀ n, (PowerSeries A →+* PowerSeries A ⧸ I ^ (n + 1)) := fun n ↦
      Ideal.Quotient.mk (I ^ (n + 1))
    have hg : ∀ {m : ℕ}, (Ideal.Quotient.factorPow I (hmono.monotone m.le_succ)).comp
        (g (m + 1)) = g m := fun {m} ↦ by ext x; rfl
    have h1 : RingHom.id (PowerSeries A) = IsAdicComplete.StrictMono.liftRingHom I hmono g hg :=
      IsAdicComplete.StrictMono.eq_liftRingHom I hmono g hg (fun n ↦ rfl)
    have h2 : (ψ i).comp (sectionRingMap (E.hom ≫ U.ι)) =
        IsAdicComplete.StrictMono.liftRingHom I hmono g hg := by
      refine IsAdicComplete.StrictMono.eq_liftRingHom I hmono g hg (fun n ↦ ?_)
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply, g]
      rw [IsAdicComplete.StrictMono.mk_liftRingHom I hmono (f i) (hf i) (n := n)]
      simp only [f, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, hlin, Ideal.quotEquivOfEq_mk]
    exact (RingHom.congr_fun (h2.trans h1.symm) s)
  · rw [hψχ]
    simp only [χ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

end WeilConjectures.Etale
end

end
