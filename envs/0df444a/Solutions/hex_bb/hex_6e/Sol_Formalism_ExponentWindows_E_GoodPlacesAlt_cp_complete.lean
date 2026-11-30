-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:15.138462+00:00
-- url     : https://prove2.me/submissions/5ba15797-3fdd-4c74-b17c-9ffe2018855b

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_3d.hex_29.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_mem_pow_iff
import Theorems.hex_2d.hex_b0.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_mem_equiv
import Theorems.hex_5c.hex_a3.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_O_haus
import Theorems.hex_77.hex_38.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_O_prec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (l : O) (hO : IsAdicComplete (Ideal.span {l}) O) {M : Type}
    [AddCommGroup M] [Module (PowerSeries O) M] {r : ℕ}
    (Φ : M ≃ₗ[PowerSeries O] (Fin r → PowerSeries O)) :
    IsAdicComplete (Ideal.span {C l, X} : Ideal (PowerSeries O)) M where
  haus' := by
    intro x hx
    apply Φ.injective
    rw [map_zero]
    funext t
    ext k
    rw [Pi.zero_apply, map_zero]
    apply cp_O_haus hO
    intro n
    have h1 := hx (n + k + 1)
    rw [SModEq.zero, cp_mem_equiv _ Φ] at h1
    have h2 := (cp_mem_pow_iff l _ _).1 (h1 t) k (by omega)
    exact (pow_dvd_pow l (by omega)).trans h2
  prec' := by
    intro f hf
    have hc : ∀ (t : Fin r) (k m n : ℕ), m ≤ n → k < m →
        l ^ (m - k) ∣ coeff k (Φ (f m) t) - coeff k (Φ (f n) t) := by
      intro t k m n hmn hk
      have h1 := hf hmn
      rw [SModEq.sub_mem, cp_mem_equiv _ Φ] at h1
      have h2 := (cp_mem_pow_iff l _ _).1 (h1 t) k hk
      rwa [map_sub, Pi.sub_apply, map_sub] at h2
    have hlim : ∀ (t : Fin r) (k : ℕ), ∃ a : O, ∀ s, l ^ s ∣ coeff k (Φ (f (s + k)) t) - a := by
      intro t k
      apply cp_O_prec hO (fun s => coeff k (Φ (f (s + k)) t))
      intro m n hmn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [pow_zero]
        exact one_dvd _
      · have := hc t k (m + k) (n + k) (by omega) (by omega)
        rwa [Nat.add_sub_cancel] at this
    choose a ha using hlim
    refine ⟨Φ.symm fun t => PowerSeries.mk (a t), fun n => ?_⟩
    rw [SModEq.sub_mem, cp_mem_equiv _ Φ]
    intro t
    rw [cp_mem_pow_iff]
    intro k hk
    rw [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, map_sub, coeff_mk]
    have := ha t k (n - k)
    rwa [Nat.sub_add_cancel hk.le] at this
end Formalism.ExponentWindows.E.GoodPlacesAlt
