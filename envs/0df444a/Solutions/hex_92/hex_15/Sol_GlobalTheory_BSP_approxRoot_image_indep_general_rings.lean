-- Prove2me | solution 1 for GlobalTheory.BSP.approxRoot_image_indep_general_rings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:47:29.517651+00:00
-- url     : https://prove2.me/submissions/428d2e17-26f3-467a-8a88-fef49d37ff55

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BezoutEisensteinDerivativePrimePowStatement
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulSubMemOfRootsModPowStatement
import Definitions.hex_8a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismHomsAgreeWittAndModIdealStatement
import Definitions.hex_3c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinApproxRootImageIndep
import Theorems.hex_34.hex_80.Thm_GlobalTheory_BSP_exists_mul_derivative_scaleRoots_sub_mem
import Theorems.hex_a0.hex_33.Thm_P2M_GlobalTheory_BSP_eval__C_X_powerSeries_2341f89aa4b7
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_T_pow_mul_sub_mem_pow_of_eval_mem_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution {W R : Type} [CommRing W] [CommRing R] (l n m c : ℕ) (P a b : Polynomial W)
    (hab : a * P + b * Polynomial.derivative P = Polynomial.C ((l : W) ^ c)) (q : W⟦X⟧)
    (h1 : (P : W⟦X⟧) ∣ q - (l : W⟦X⟧) ^ m * X)
    (h2 : (P : W⟦X⟧) ^ n ∣ Polynomial.eval₂ PowerSeries.C q (P.scaleRoots ((l : W) ^ m)))
    (I : Ideal R) (f g : W⟦X⟧ →+* R) (hC : ∀ w, f (PowerSeries.C w) = g (PowerSeries.C w)) (hX : f X - g X ∈ I)
    (hI : I = Ideal.span {f P}) (hI' : I = Ideal.span {g P}) :
    ∃ k : ℕ, f P ^ n ∣ (l : R) ^ k * (f q - g q) := by
  have hfE : f P ∈ I := by rw [hI]; exact Ideal.mem_span_singleton_self _
  have hgE : g P ∈ I := by rw [hI']; exact Ideal.mem_span_singleton_self _
  have hcomp : f.comp PowerSeries.C = g.comp PowerSeries.C := RingHom.ext hC
  have hroot : ∀ h : W⟦X⟧ →+* R, h P ∈ I →
      ((P.scaleRoots ((l : W) ^ m)).map (h.comp PowerSeries.C)).eval (h q) ∈ I ^ n := by
    intro h hE
    obtain ⟨y, hy⟩ := h2
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hy, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hE n)
  have hcong : ∀ h : W⟦X⟧ →+* R, h P ∈ I → h q - (l : R) ^ m * h X ∈ I := by
    intro h hE
    obtain ⟨y, hy⟩ := h1
    have := congrArg h hy
    rw [map_sub, map_mul, map_mul, map_pow, map_natCast] at this
    rw [this]
    exact Ideal.mul_mem_right _ _ hE
  have hxy : f q - g q ∈ I := by
    have : f q - g q = (f q - (l : R) ^ m * f X) - (g q - (l : R) ^ m * g X) + (l : R) ^ m * (f X - g X) := by ring
    rw [this]
    exact I.add_mem (I.sub_mem (hcong f hfE) (hcong g hgE)) (I.mul_mem_left _ hX)
  obtain ⟨b', hb'⟩ := exists_mul_derivative_scaleRoots_sub_mem (f.comp PowerSeries.C) I P a b
    ((l : W) ^ m) _ hab (f X) (f q)
    (by rw [← Polynomial.hom_eval₂, eval₂_C_X_powerSeries]; exact hfE)
    (by rw [map_pow, map_natCast]; exact hcong f hfE)
  have hg := hroot g hgE
  rw [← hcomp] at hg
  have key := GlobalTheory.T.pow_mul_sub_mem_pow_of_eval_mem_pow R I _ _ _ _ _ n (hroot f hfE) hg hxy hb'
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_pow, map_pow, map_natCast, ← pow_mul, ← pow_add,
    ← pow_mul] at key
  exact ⟨_, key⟩
end GlobalTheory.BSP
