-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.isDomain_tHens
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:04.598963+00:00
-- url     : https://prove2.me/submissions/0081c93a-13bd-4d1d-8ecb-3c7116c439da

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy
import Theorems.hex_53.hex_a6.Thm_RingHom_IsIndEtale_flat
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_f3.hex_52.Thm_WeilConjectures_Etale_HenselNoeth_mem_pow_of_algebraMap_mem
import Theorems.hex_99.hex_d3.Thm_WeilConjectures_Etale_HenselNoeth_quot_pow_surj
import Theorems.hex_72.hex_20.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_of_X_adic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.isDomain_tHens`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma quotMapRC_mk (r : R) :
    quotMapRC I J hIJ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (algebraMap R C r) := rfl

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

lemma exists_ι_eq (x : pairHenselization I) :
    ∃ (j : PairNbhd I) (b : (pairAlg I).obj j), (colimit.ι (pairAlg I) j).hom b = x := by
  haveI : PreservesColimit (pairRing I) (forget CommRingCat.{0}) :=
    (preservesColimitsOfShape_forget_pairNbhd I).preservesColimit
  exact Concrete.isColimit_exists_rep (pairRing I) (isColimitPairRingCocone I) x

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale

section THens

variable (A : Type) [CommRing A] (I : Ideal A)

open WeilConjectures.Etale.Henselization WeilConjectures.Etale.HenselNoeth in

/-- The henselization along (I, X) of a noetherian domain is a domain -/
theorem _root_.solution [IsNoetherianRing A] [IsDomain A] [HenselianRing A I] :
    IsDomain (THens A I) := by
  classical
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  have hIJ : (tIdeal A I).map (algebraMap A[X] A) ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro i hi
      change (C i).eval 0 ∈ I
      rwa [eval_C]
    · rw [Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      change (X : A[X]).eval 0 ∈ I
      rw [eval_X]; exact I.zero_mem
  set φ := algebraMap A[X] (THens A I) with hφdef
  have hΛφ : ∀ p : A[X], liftOut (tIdeal A I) I hIJ (φ p) = p.eval 0 :=
    fun p ↦ (liftOut_algebraMap (tIdeal A I) I hIJ p).trans rfl

  have hinj : Function.Injective (quotMapRC (tIdeal A I) I hIJ) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [quotMapRC_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have e : r = C (r.coeff 0) + (r - C (r.coeff 0)) := by ring
    rw [e]
    show _ ∈ I.map C ⊔ Ideal.span {X}
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem C ?_))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr X_dvd_sub_C))
    rw [coeff_zero_eq_eval_zero]; exact hz

  have hker : ∀ x : THens A I, liftOut (tIdeal A I) I hIJ x = 0 → x ∈ Ideal.span {φ X} := by
    intro x hx
    obtain ⟨j, b, rfl⟩ := exists_ι_eq (tIdeal A I) x
    rw [liftOut_ι] at hx
    let σ : (pairAlg (tIdeal A I)).obj j →+* A[X] ⧸ Ideal.span {(X : A[X])} :=
      (Ideal.Quotient.mk _).comp (C.comp (stageLift (tIdeal A I) I hIJ j).toRingHom)
    have hσ : σ.comp (algebraMap A[X] ((pairAlg (tIdeal A I)).obj j)) = Ideal.Quotient.mk _ := by
      refine RingHom.ext fun p ↦ ?_
      change Ideal.Quotient.mk _ (C (stageLift (tIdeal A I) I hIJ j
        (algebraMap A[X] ((pairAlg (tIdeal A I)).obj j) p))) = Ideal.Quotient.mk _ p
      rw [AlgHom.commutes, Ideal.Quotient.eq]
      change C (p.eval 0) - p ∈ _
      rw [Ideal.mem_span_singleton, ← neg_sub, dvd_neg, ← coeff_zero_eq_eval_zero]
      exact X_dvd_sub_C
    obtain ⟨c, hc1, hc⟩ := exists_away_ker_eq (Ideal.span {X})
      (algebraMap A[X] ((pairAlg (tIdeal A I)).obj j)) (RingHom.etale_algebraMap.mpr inferInstance)
      σ hσ
    have hbc := hc b (by
      change Ideal.Quotient.mk _ (C (stageLift (tIdeal A I) I hIJ j b)) = 0
      rw [hx, map_zero, map_zero])
    let ιc : (pairAlg (tIdeal A I)).obj j →+* THens A I :=
      (colimit.ι (pairAlg (tIdeal A I)) j).hom.toRingHom
    show ιc b ∈ _
    have e : ιc.comp (algebraMap A[X] ((pairAlg (tIdeal A I)).obj j)) = φ :=
      RingHom.ext fun p ↦ by
        rw [hφdef]; exact (colimit.ι (pairAlg (tIdeal A I)) j).hom.commutes p
    have hm : ιc (b * c) ∈ Ideal.span {φ X} := by
      have := Ideal.mem_map_of_mem ιc hbc
      rwa [Ideal.map_map, e, Ideal.map_span, Set.image_singleton] at this
    have hs1 : stageLift (tIdeal A I) I hIJ j c = 1 := by
      have h : Ideal.Quotient.mk (Ideal.span {(X : A[X])}) (C (stageLift (tIdeal A I) I hIJ j c)) = 1 := hc1
      rw [← map_one (Ideal.Quotient.mk (Ideal.span {(X : A[X])})), ← C_1, Ideal.Quotient.eq,
        ← C_sub, Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero, sub_eq_zero] at h
      exact h
    have hsec : stageSec (tIdeal A I) j c = 1 := by
      apply hinj
      rw [← mk_stageLift, map_one, hs1, map_one]
    have hcnt : algebraicHenselizationCounit (henselizationQuotientMap (tIdeal A I)) (ιc c) = 1 := by
      rw [← hsec]; exact (stageSec_eq_counit _ j c).symm
    have hker0 : RingHom.ker (algebraicHenselizationCounit (henselizationQuotientMap (tIdeal A I))) =
        (tIdeal A I).map φ := algebraicHenselizationCounit_quotient_ker (tIdeal A I)
    have hu : IsUnit (ιc c) := by
      have hk : ιc c - 1 ∈ RingHom.ker
          (algebraicHenselizationCounit (henselizationQuotientMap (tIdeal A I))) := by
        rw [RingHom.mem_ker, map_sub, map_one, hcnt, sub_self]
      rw [hker0] at hk
      have hjm : ιc c - 1 ∈ Ideal.jacobson (⊥ : Ideal (THens A I)) :=
        (henselianRing_pairHenselization (tIdeal A I)).jac hk
      have hjac := Ideal.mem_jacobson_bot.mp hjm 1
      rwa [mul_one, sub_add_cancel] at hjac
    rw [map_mul] at hm
    exact (Ideal.mul_unit_mem_iff_mem _ hu).mp hm

  haveI : Module.Flat A[X] (THens A I) :=
    RingHom.flat_algebraMap_iff.mp (algebraicHenselization_isIndEtale _).flat
  haveI : IsNoetherianRing (THens A I) := isNoetherianRing_pairHenselization (tIdeal A I)
  have hmapX : (Ideal.span {(X : A[X])}).map φ = Ideal.span {φ X} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hl1 : ∀ y : THens A I, ∃ p : A[X], y - φ p ∈ (Ideal.span {X}).map φ := by
    intro y
    refine ⟨C (liftOut (tIdeal A I) I hIJ y), ?_⟩
    rw [hmapX]
    apply hker
    rw [map_sub, hΛφ, eval_C, sub_self]
  have hl2 : ∀ p : A[X], φ p ∈ (Ideal.span {X}).map φ → p ∈ Ideal.span {X} := by
    intro p hp
    rw [hmapX, Ideal.mem_span_singleton] at hp
    obtain ⟨z, hz⟩ := hp
    rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero, ← hΛφ, hz, map_mul, hΛφ,
      eval_X, zero_mul]
  haveI : Nontrivial (THens A I) := (liftOut (tIdeal A I) I hIJ).domain_nontrivial
  have hjacX : Ideal.span {φ X} ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine HenselianRing.jac (I := (tIdeal A I).map φ) (Ideal.mem_map_of_mem _ ?_)
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  refine isDomain_of_X_adic φ ?_ ?_ ?_
  · intro y hy
    have hbot := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := THens A I) (I := Ideal.span {φ X})
      hjacX
    have : y ∈ (⨅ i : ℕ, Ideal.span {φ X} ^ i • ⊤ : Submodule (THens A I) (THens A I)) := by
      rw [Submodule.mem_iInf]
      intro i
      simpa using Submodule.smul_mem_smul (hy i) (Submodule.mem_top (x := (1 : THens A I)))
    rw [hbot] at this
    exact (Submodule.mem_bot _).mp this
  · intro n y
    obtain ⟨p, hp⟩ := quot_pow_surj (Ideal.span {X}) hl1 n y
    rw [← hφdef, hmapX] at hp
    exact ⟨p, hp⟩
  · intro n p hp
    have := mem_pow_of_algebraMap_mem (Ideal.span {X}) hl1 hl2 n p (by rw [← hφdef, hmapX]; exact hp)
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

end THens

end WeilConjectures.PoincareDuality.AcycLocal
end

end
