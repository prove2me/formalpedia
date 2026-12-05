-- Prove2me | solution 1 for WeilConjectures.Etale.under_eq_span_root_of_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:45:25.376437+00:00
-- url     : https://prove2.me/submissions/488ef3ef-ba88-4f8b-8ae5-402caf2e3950

import Mathlib
import Theorems.hex_b3.hex_e4.Thm_WeilConjectures_Etale_isDiscreteValuationRing_adjoinRoot_X_pow_sub_C
import Theorems.hex_d9.hex_02.Thm_WeilConjectures_Etale_one_tmul_uniformizer_mem_of_isMaximal
import Theorems.hex_30.hex_1a.Thm_WeilConjectures_Etale_pow_tmul_one_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.under_eq_span_root_of_isMaximal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
  (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB}) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
  (hw : algebraMap A B π = w * πB ^ e)

include hπB he hd in

/-- Maximal ideals of $S$ lie over $(y)$ -/
theorem _root_.solution [IsDomain A] [IsDiscreteValuationRing A]
    (hπ : Irreducible π)
    (Q : Ideal (letI := (adjoinRootPowMap π e d).toAlgebra
      letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))))
    [Q.IsMaximal] :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Q.under (AdjoinRoot (X ^ (e * d) - C π)) =
      Ideal.span {AdjoinRoot.root (X ^ (e * d) - C π)} := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  set A₁ := AdjoinRoot (X ^ e - C π)
  set O₁ := AdjoinRoot (X ^ (e * d) - C π)
  set B' := AdjoinRoot (X ^ e - C (w : B))
  have hed : 0 < e * d := Nat.mul_pos he hd
  have h1 := one_tmul_uniformizer_mem_of_isMaximal π πB hπB e d he hd w hw Q
  have h2 : (AdjoinRoot.root (X ^ (e * d) - C π) ^ d) ⊗ₜ[A₁] (1 : B') ∈ Q := by
    rw [pow_tmul_one_eq π πB e d w hw, ← mul_one (1 : O₁), ← Algebra.TensorProduct.tmul_mul_tmul]
    exact Q.mul_mem_right _ h1
  have h3 : (AdjoinRoot.root (X ^ (e * d) - C π)) ⊗ₜ[A₁] (1 : B') ∈ Q := by
    rw [← one_pow d, ← Algebra.TensorProduct.tmul_pow] at h2
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance d h2
  have h4 : AdjoinRoot.root (X ^ (e * d) - C π) ∈ Q.under O₁ := by
    rw [Ideal.under, Ideal.mem_comap, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact h3
  let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ (e * d) hed
  let _ := isLocalRing_adjoinRoot_X_pow_sub_C π hπ (e * d) hed
  have hmax := (isDiscreteValuationRing_adjoinRoot_X_pow_sub_C π hπ (e * d) hed).2
  have hle : Q.under O₁ ≤ maximalIdeal O₁ :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.under O₁ Q).ne_top
  rw [hmax] at hle
  exact le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 h4)

end WeilConjectures.Etale

end
