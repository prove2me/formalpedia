-- Prove2me | solution 1 for Polynomial.truncation_henselianLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:45:21.872304+00:00
-- url     : https://prove2.me/submissions/012bff2e-787f-4ff6-98a1-0f99bac5bc19

import Mathlib
import Definitions.hex_39.hex_ff.Def_Polynomial_TruncationLocalizationEquiv
import Theorems.hex_53.hex_47.Thm_Polynomial_truncation_kerAugmentation
import Theorems.hex_e9.hex_b4.Thm_Polynomial_truncation_maximalIdeal_eq_comap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.truncation_henselianLocalRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

namespace Polynomial

private theorem adicComplete_of_nilpotentIdeal
    (C : Type u) [CommRing C] (J : Ideal C) (N : ℕ) (hJ : J ^ N = ⊥) :
    IsAdicComplete J C := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    simpa only [hJ, Submodule.bot_smul, SModEq.bot] using hx N
  · intro f hf
    refine ⟨f N, ?_⟩
    intro k
    by_cases hk : k ≤ N
    · exact hf hk
    · have hNk : N ≤ k := by omega
      have heq : f N = f k := by
        simpa only [hJ, Submodule.bot_smul, SModEq.bot] using hf hNk
      rw [← heq]

private theorem isUnit_eval_of_sub_mem_maximalIdeal
    (C : Type u) [CommRing C] [IsLocalRing C] (p : C[X]) {a b : C}
    (ha : IsUnit (p.eval a)) (hba : b - a ∈ IsLocalRing.maximalIdeal C) :
    IsUnit (p.eval b) := by
  by_contra hb
  have hbm : p.eval b ∈ IsLocalRing.maximalIdeal C := hb
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub b a p
  have hd : p.eval b - p.eval a ∈ IsLocalRing.maximalIdeal C := by
    rw [hc]
    exact Ideal.mul_mem_right _ _ hba
  have hmem := (IsLocalRing.maximalIdeal C).sub_mem hbm hd
  have heq : p.eval b - (p.eval b - p.eval a) = p.eval a := by ring
  rw [heq] at hmem
  exact hmem ha

private theorem truncation_augmentation_eval_constant
    (R : Type u) [CommRing R] (n : ℕ) (p : (truncationRing R n)[X]) (b : R) :
    truncationAugmentation R n
      (p.eval (Ideal.Quotient.mk (truncationIdeal R n) (C b))) =
      (p.map (truncationAugmentation R n)).eval b := by
  have hb : truncationAugmentation R n
      (Ideal.Quotient.mk (truncationIdeal R n) (C b)) = b := by
    change (C b : R[X]).coeff 0 = b
    exact coeff_C_zero
  calc
    _ = (p.map (truncationAugmentation R n)).eval
        (truncationAugmentation R n (Ideal.Quotient.mk (truncationIdeal R n) (C b))) :=
      (eval_map_apply (p := p) (truncationAugmentation R n) _).symm
    _ = _ := congrArg (fun z ↦ (p.map (truncationAugmentation R n)).eval z) hb

/-- $R[t]/(t^{n+1})$ is henselian local -/
theorem _root_.solution
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    HenselianLocalRing (truncationRing R n) := by
  let Q := truncationRing R n
  let eps : Q →+* R := truncationAugmentation R n
  let I : Ideal Q := RingHom.ker eps
  let t : Q := Ideal.Quotient.mk (truncationIdeal R n) (X : R[X])
  have localTruncation : IsLocalRing Q := truncation_isLocalRing R n
  have ht : t ^ (n + 1) = 0 := by
    change (Ideal.Quotient.mk (truncationIdeal R n) (X : R[X])) ^ (n + 1) = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hI : I ^ (n + 1) = ⊥ := by
    have hker : I = Ideal.span {t} := truncation_kerAugmentation R n
    rw [hker, Ideal.span_singleton_pow, ht, Ideal.span_singleton_zero]
  have completeKernel : IsAdicComplete I Q := adicComplete_of_nilpotentIdeal Q I (n + 1) hI
  have henselianKernel : HenselianRing Q I := inferInstance
  refine { toIsLocalRing := localTruncation, is_henselian := ?_ }
  intro f hf a0 hroot hunit
  let fR : R[X] := f.map eps
  let aR : R := eps a0
  have hrootImage : eps (f.eval a0) ∈ IsLocalRing.maximalIdeal R := by
    have hm := truncation_maximalIdeal_eq_comap R n
    rw [hm] at hroot
    exact hroot
  have hrootR : fR.eval aR ∈ IsLocalRing.maximalIdeal R := by
    change (f.map eps).eval (eps a0) ∈ IsLocalRing.maximalIdeal R
    rw [eval_map_apply]
    exact hrootImage
  have hunitR : IsUnit (fR.derivative.eval aR) := by
    change IsUnit ((f.map eps).derivative.eval (eps a0))
    rw [derivative_map, eval_map_apply]
    exact hunit.map eps
  obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian
    fR (Polynomial.Monic.map eps hf) aR hrootR hunitR
  let bQ : Q := Ideal.Quotient.mk (truncationIdeal R n) (C b)
  have hbQ : eps bQ = b := by
    change (C b : R[X]).coeff 0 = b
    exact coeff_C_zero
  have hrootI : f.eval bQ ∈ I := by
    change eps (f.eval bQ) = 0
    rw [truncation_augmentation_eval_constant R n f b]
    exact hb
  have hunitRb : IsUnit (fR.derivative.eval b) :=
    isUnit_eval_of_sub_mem_maximalIdeal R fR.derivative hunitR hba
  have hunitQb : IsUnit (f.derivative.eval bQ) := by
    apply (truncation_isUnit_iff R n _).mpr
    change IsUnit (eps (f.derivative.eval bQ))
    rw [truncation_augmentation_eval_constant R n f.derivative b, ← derivative_map]
    exact hunitRb
  obtain ⟨z, hz, hzb⟩ := HenselianRing.is_henselian
    f hf bQ hrootI (hunitQb.map (Ideal.Quotient.mk I))
  have hzImage : eps z = b := by
    have h0 : eps (z - bQ) = 0 := hzb
    rw [map_sub, hbQ, sub_eq_zero] at h0
    exact h0
  refine ⟨z, hz, ?_⟩
  rw [truncation_maximalIdeal_eq_comap R n]
  change eps (z - a0) ∈ IsLocalRing.maximalIdeal R
  rw [map_sub, hzImage]
  exact hba

end Polynomial
end

end
