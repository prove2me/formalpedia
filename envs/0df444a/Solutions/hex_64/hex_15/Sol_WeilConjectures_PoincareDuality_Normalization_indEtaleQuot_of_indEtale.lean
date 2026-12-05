-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.Normalization.indEtaleQuot_of_indEtale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:36.963378+00:00
-- url     : https://prove2.me/submissions/60aa7419-4253-47be-a1af-fac088247e60

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.Normalization.indEtaleQuot_of_indEtale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

end Core

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD
  IndEtaleQuot.noeth IndEtaleQuot.prime

/-- Quotients of ind-étale algebras over a finite type algebra -/
theorem _root_.solution {k R₀ A : Type} [Field k] [CommRing R₀] [Algebra k R₀]
    [Algebra.FiniteType k R₀] [CommRing A] [Algebra R₀ A] [IsNoetherianRing A]
    (hA : IndEtale R₀ A) (p : Ideal A) [p.IsPrime] : Nonempty (IndEtaleQuot (A ⧸ p)) := by
  classical
  let I : Ideal A := (p.comap (algebraMap R₀ A)).map (algebraMap R₀ A)
  have hIp : I ≤ p := Ideal.map_comap_le
  have hcomap : I.comap (algebraMap R₀ A) = p.comap (algebraMap R₀ A) :=
    le_antisymm (Ideal.comap_mono hIp) Ideal.le_comap_map
  haveI hJ : (I.comap (algebraMap R₀ A)).IsPrime := by rw [hcomap]; exact Ideal.comap_isPrime _ _
  let q : Ideal (A ⧸ I) := p.map (Ideal.Quotient.mk I)
  haveI hq : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hIp)
  have hfinC : FiniteNormalization (R₀ ⧸ I.comap (algebraMap R₀ A)) := by
    haveI : Algebra.FiniteType k (R₀ ⧸ I.comap (algebraMap R₀ A)) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _)
        Ideal.Quotient.mk_surjective
    exact IsIntegralClosure.finite_of_finiteType k (R₀ ⧸ I.comap (algebraMap R₀ A))
      (FractionRing (R₀ ⧸ I.comap (algebraMap R₀ A))) (FractionRing (R₀ ⧸ I.comap (algebraMap R₀ A)))
      (integralClosure (R₀ ⧸ I.comap (algebraMap R₀ A))
        (FractionRing (R₀ ⧸ I.comap (algebraMap R₀ A))))
  have hlies : q.comap (algebraMap (R₀ ⧸ I.comap (algebraMap R₀ A)) (A ⧸ I)) = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc' : Ideal.Quotient.mk I (algebraMap R₀ A c₀) ∈ q := hc
    rw [Ideal.mem_quotient_iff_mem hIp] at hc'
    have : c₀ ∈ I.comap (algebraMap R₀ A) := by rw [hcomap]; exact hc'
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact this
  have hind : IndEtale (R₀ ⧸ I.comap (algebraMap R₀ A)) (A ⧸ I) := by
    intro T
    let lift : A ⧸ I → A := fun y ↦ Classical.choose (Ideal.Quotient.mk_surjective y)
    have hlift : ∀ y, Ideal.Quotient.mk I (lift y) = y := fun y ↦
      Classical.choose_spec (Ideal.Quotient.mk_surjective y)
    obtain ⟨R', hR'1, hR'2, hR'3, f', hf'⟩ := hA (T.image lift)
    let gR : R' →ₐ[R₀] A ⧸ I := (Ideal.Quotient.mkₐ R₀ I).comp f'
    let f : (R₀ ⧸ I.comap (algebraMap R₀ A)) ⊗[R₀] R' →ₐ[R₀ ⧸ I.comap (algebraMap R₀ A)] A ⧸ I :=
      Algebra.TensorProduct.lift (Algebra.ofId _ _) gR (fun _ _ ↦ Commute.all _ _)
    refine ⟨(R₀ ⧸ I.comap (algebraMap R₀ A)) ⊗[R₀] R', inferInstance, inferInstance,
      inferInstance, f, ?_⟩
    intro y hy
    obtain ⟨r, hr⟩ := (AlgHom.mem_range f').1 (hf' (lift y) (Finset.mem_image_of_mem lift hy))
    refine ⟨1 ⊗ₜ r, ?_⟩
    change f (1 ⊗ₜ r) = y
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change Ideal.Quotient.mk I (f' r) = y
    rw [hr, hlift]
  exact ⟨{ C := R₀ ⧸ I.comap (algebraMap R₀ A)
           finC := hfinC
           D := A ⧸ I
           indEtale := hind
           q := q
           liesOver := hlies
           e := (DoubleQuot.quotQuotEquivQuotOfLE hIp).symm }⟩

end WeilConjectures.PoincareDuality.Normalization
end

end
