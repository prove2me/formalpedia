-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_sup_span_singleton_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:51:29.430016+00:00
-- url     : https://prove2.me/submissions/ff35bcbe-4b17-473c-b670-4a462aa6571e

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Theorems.hex_20.hex_c2.Thm_Nikodym_LowerBound_ker_factor_inf_map_eq_map_mulLeft
import Theorems.hex_bc.hex_06.Thm_P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]
namespace Nikodym.LowerBound
theorem _root_.solution {Q : Ideal (MvPolynomial σ K)} [Q.IsPrime]
    (hQ : Q.IsHomogeneous (homogeneousSubmodule σ K)) {G : MvPolynomial σ K} {e : ℕ}
    (hG : G.IsHomogeneous e) (hGQ : G ∉ Q) {t : ℕ} (ht : e ≤ t) :
    homHilbert (Q ⊔ Ideal.span {G}) t + homHilbert Q (t - e) = homHilbert Q t := by
  set f := (Ideal.Quotient.factorₐ K (le_sup_left : Q ≤ Q ⊔ Ideal.span {G})).toLinearMap with hf
  set V : ℕ → Submodule K (MvPolynomial σ K ⧸ Q) := fun u ↦
    (homogeneousSubmodule σ K u).map (Ideal.Quotient.mkₐ K Q).toLinearMap with hV
  have hg0 : Ideal.Quotient.mk Q G ≠ 0 := fun h ↦ hGQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hμ : Function.Injective (LinearMap.mulLeft K (Ideal.Quotient.mk Q G)) :=
    mul_right_injective₀ hg0
  have h1 : homHilbert (Q ⊔ Ideal.span {G}) t = finrank K ((V t).map f) := by
    rw [homHilbert, map_mkₐ_eq_map_factor (le_sup_left : Q ≤ Q ⊔ Ideal.span {G})]
  haveI : Module.Finite K (V t) := Module.Finite.map _ _
  have h2 := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ (V t).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h2
  have h3 : finrank K ((LinearMap.ker f).comap (V t).subtype) =
      finrank K ↥(LinearMap.ker f ⊓ V t) := by
    rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_right : LinearMap.ker f ⊓ V t ≤ V t)).finrank_eq,
      Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  have h4 : finrank K ↥((V (t - e)).map (LinearMap.mulLeft K (Ideal.Quotient.mk Q G))) =
      finrank K (V (t - e)) :=
    ((Submodule.equivMapOfInjective _ hμ _).finrank_eq).symm
  have h5 : LinearMap.ker f ⊓ V t =
      (V (t - e)).map (LinearMap.mulLeft K (Ideal.Quotient.mk Q G)) :=
    ker_factor_inf_map_eq_map_mulLeft hQ hG ht
  have h6 : homHilbert Q (t - e) = finrank K (V (t - e)) := rfl
  have h7 : homHilbert Q t = finrank K (V t) := rfl
  rw [h1, h6, h7, ← h2, h3, h5, h4]
end Nikodym.LowerBound
