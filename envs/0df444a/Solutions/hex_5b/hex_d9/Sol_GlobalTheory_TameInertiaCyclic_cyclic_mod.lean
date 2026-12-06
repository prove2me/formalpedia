-- Prove2me | solution 1 for GlobalTheory.TameInertiaCyclic.cyclic_mod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:55.818072+00:00
-- url     : https://prove2.me/submissions/44267042-1e3b-44c0-ae33-9459e0099e7b

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Theorems.hex_28.hex_33.Thm_GlobalTheory_MemLoc_FrobLaws_res_eq_iff
import Theorems.hex_3e.hex_30.Thm_GlobalTheory_TameInertiaCyclic_exists_gen
import Theorems.hex_ce.hex_89.Thm_GlobalTheory_TameInertiaCyclic_fix_of_near
import Theorems.hex_85.hex_53.Thm_GlobalTheory_TameInertiaCyclic_norm_sub_lt
import Theorems.hex_98.hex_e4.Thm_GlobalTheory_TameInertiaCyclic_ratio_mul
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_TameInertiaCyclic_res_ratio_iff
import Theorems.hex_07.hex_55.Thm_GlobalTheory_TameInertiaCyclic_res_ratio_zpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertiaCyclic
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc GlobalTheory.MemLoc.FrobLaws
variable {l : ℕ} [hl : Fact l.Prime]
theorem solution (K : FinExt l) {I : Type} [Group I] (j : I →* GQ l)
    (hst : ∀ g, ∀ x ∈ K.1, j g x ∈ K.1) (hfix : ∀ g, ∀ x ∈ K0 K, j g x = x)
    (H : Subgroup I) [H.Normal] [H.FiniteIndex] (hH : ∀ g, g ∈ H ↔ ∀ x ∈ K.1, j g x = x)
    (hN : ¬ l ∣ H.index) : ∃ γ : I, ∀ g : I, ∃ (n : ℕ) (u : I), u ∈ H ∧ g = γ ^ n * u := by
  obtain ⟨π, hπ, hπ0, hgen⟩ := exists_gen K
  let χ : I →* kk l :=
    { toFun := fun g => res (ratio (j g) π)
      map_one' := by rw [res_ratio_iff _ hπ0]; simpa using hπ0
      map_mul' := fun a b => by
        have e : ratio (j (a * b)) π = ratio (j a) π * galO (j a) (ratio (j b) π) := Subtype.ext (by
          show j (a * b) π / π = j a π / π * j a (j b π / π)
          have : j a π ≠ 0 := by simpa using hπ0
          rw [map_mul, AlgEquiv.mul_apply, map_div₀]
          field_simp)
        have e2 : res (galO (j a) (ratio (j b) π)) = res (ratio (j b) π) :=
          (res_eq_iff _ _).2 (norm_sub_lt K (j a) (hfix a) _ (div_mem (hst b π hπ) hπ)
            (ratio (j b) π).2)
        rw [e, map_mul, e2] }
  have hker : ∀ g, χ g = 1 ↔ g ∈ H := by
    intro g
    constructor
    · intro hg
      rw [hH]
      refine fix_of_near K (j g) (hst g) (fun x hx hx0 => ?_) hN (fun x hx => ?_)
      · obtain ⟨k, hk⟩ := hgen x hx hx0
        have hp : π ^ k ≠ 0 := zpow_ne_zero k hπ0
        have hu : ‖x / π ^ k‖ = 1 := by rw [norm_div, hk, div_self (norm_ne_zero_iff.2 hp)]
        have h1 : res (ratio (j g) (x / π ^ k)) = 1 := by
          rw [res_ratio_iff _ (div_ne_zero hx0 hp), hu]
          exact norm_sub_lt K _ (hfix g) _ (div_mem hx (zpow_mem hπ k)) hu.le
        rw [← res_ratio_iff _ hx0, ← div_mul_cancel₀ x hp, ratio_mul, map_mul, h1,
          res_ratio_zpow _ hπ0 hg, one_mul]
      · rw [← map_pow]
        exact (hH _).1 (H.pow_index_mem g) x hx
    · intro hg
      show res (ratio (j g) π) = 1
      rw [res_ratio_iff _ hπ0, (hH g).1 hg π hπ]
      simpa using hπ0
  let f : I ⧸ H →* kk l := QuotientGroup.lift H χ fun g hg => (hker g).2 hg
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff g).2 ((hker g).1 ha)
  haveI : IsCyclic (I ⧸ H) := isCyclic_of_injective_ringHom f hf
  obtain ⟨c, hc⟩ := IsCyclic.exists_monoid_generator (α := I ⧸ H)
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨γ, fun g => ?_⟩
  obtain ⟨n, hn⟩ := hc (g : I ⧸ H)
  refine ⟨n, (γ ^ n)⁻¹ * g, QuotientGroup.eq.1 ?_, by rw [mul_inv_cancel_left]⟩
  rw [QuotientGroup.mk_pow]
  exact hn
