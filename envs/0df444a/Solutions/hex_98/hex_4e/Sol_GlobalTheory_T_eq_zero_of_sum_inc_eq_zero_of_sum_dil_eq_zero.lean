-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_sum_inc_eq_zero_of_sum_dil_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:29:03.228254+00:00
-- url     : https://prove2.me/submissions/dc21a37c-66c4-4225-b3fc-8157a3f467d9

import Mathlib
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNorm
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNormStatement
import Theorems.hex_5e.hex_ba.Thm_GlobalTheory_LevelHecke_UpInj_mem_of_one
import Theorems.hex_e0.hex_10.Thm_GlobalTheory_LevelHecke_UpInj_rel_dil
import Theorems.hex_19.hex_62.Thm_GlobalTheory_LevelHecke_UpInj_rel_ex
import Theorems.hex_e9.hex_62.Thm_GlobalTheory_LevelHecke_UpInj_rel_fun
import Theorems.hex_eb.hex_25.Thm_GlobalTheory_LevelHecke_UpInj_rel_inj
import Theorems.hex_07.hex_d3.Thm_GlobalTheory_LevelHecke_UpInj_rel_ne
import Theorems.hex_27.hex_56.Thm_GlobalTheory_LevelHecke_UpInj_te_mem
import Theorems.hex_be.hex_8f.Thm_GlobalTheory_T_eq_zero_of_affineHyperplane_line_sums
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
namespace GlobalTheory.LevelHecke
open UpInj
theorem eq_zero_of_upSum_of_norm : ∀ (R V k W M : Type) [CommRing R] [AddCommGroup V] [Module R V] [Field k] [AddCommGroup W] [Module k W] [Fintype k] [DecidableEq k] [Finite W] [AddCommGroup M] [Module ℂ M] (res : R →+* k) (t : R) (Λ : Submodule R V) (π : V → W) (Φ : Pr R V k → M), Function.Surjective res → res t = 0 → (∀ x : V, t • x = 0 → x = 0) → (∀ s x, res s ≠ 0 → s • x ∈ Λ → x ∈ Λ) → Red res t Λ π → (∀ g : Module.Dual k W, g ≠ 0 → ∃ d : Pr R V k, d.L = Λ ∧ (∀ x ∈ Λ, d.f x = g (π x)) ∧ ∑ᶠ q ∈ {q | Pr.Inc res t d q}, Φ q = 0) → (∀ q : Pr R V k, q.Ok res → q.IsKer Λ → ∑ a : kˣ, Φ (q.dil (a : k)) = 0) → ∀ q : Pr R V k, q.Ok res → q.IsKer Λ → Φ q = 0 := by
  intro R V k W M _ _ _ _ _ _ _ _ _ _ _ res t Λ π Φ hs ht htf hsat hr hup hnm
  classical
  let ψ : W → M := fun w => if h : ∃ q, Rel res t Λ π q w then Φ h.choose else 0
  have ψ1 : ∀ q w, Rel res t Λ π q w → ψ w = Φ q := fun q w h => by
    have h0 : ∃ q, Rel res t Λ π q w := ⟨q, h⟩
    simp only [ψ, dif_pos h0]
    rw [rel_inj hs ht htf hsat hr h0.choose_spec h]
  have ψ0 : ∀ w, (¬ ∃ q, Rel res t Λ π q w) → ψ w = 0 := fun w h => dif_neg h
  let j : Pr R V k → W := fun q => if h : ∃ w, Rel res t Λ π q w then h.choose else 0
  have j1 : ∀ q : Pr R V k, q.Ok res → q.IsKer Λ → Rel res t Λ π q (j q) := fun q ho hk => by
    have h0 : ∃ w, Rel res t Λ π q w := rel_ex hs ho hk
    simp only [j, dif_pos h0]
    exact h0.choose_spec
  have key := GlobalTheory.T.eq_zero_of_affineHyperplane_line_sums k W M ψ (ψ0 _ fun ⟨q, h⟩ => rel_ne ht htf hsat hr q h) (fun g hg => ?_) (fun w => ?_)
  · intro q ho hk
    rw [← ψ1 q _ (j1 q ho hk)]
    exact key _
  · obtain ⟨d, rfl, hd, hsum⟩ := hup g hg
    have hinj : Set.InjOn j {q | Pr.Inc res t d q} := fun q hq q' hq' h =>
      rel_inj hs ht htf hsat hr (j1 q hq.1 hq.2.1) (h ▸ j1 q' hq'.1 hq'.2.1)
    have e1 : ∑ᶠ x ∈ {x | g x = 1}, ψ x = ∑ᶠ x ∈ j '' {q | Pr.Inc res t d q}, ψ x := by
      apply finsum_mem_inter_support_eq'
      intro w hw
      have hex : ∃ q, Rel res t d.L π q w := by
        by_contra hn
        exact hw (ψ0 w hn)
      obtain ⟨q, hq⟩ := hex
      constructor
      · intro hg1
        refine ⟨q, ?_, rel_fun ht hr (j1 q hq.1 hq.2.1) hq⟩
        obtain ⟨ho, hk, e, he, rfl⟩ := hq
        exact ⟨ho, hk, e, he, by rw [hd _ (te_mem ht ho hk (mem_of_one ho he))]; exact hg1⟩
      · rintro ⟨q', ⟨ho, hk, e, he, h1⟩, rfl⟩
        rw [hd _ (te_mem ht ho hk (mem_of_one ho he))] at h1
        show g _ = 1
        rw [rel_fun ht hr (j1 q' ho hk) ⟨ho, hk, e, he, rfl⟩]
        exact h1
    rw [e1, finsum_mem_image hinj, ← hsum]
    exact finsum_mem_congr rfl fun q hq => ψ1 q _ (j1 q hq.1 hq.2.1)
  · by_cases hex : ∃ q, Rel res t Λ π q w
    · obtain ⟨q, hq⟩ := hex
      rw [← hnm q hq.1 hq.2.1, ← Equiv.sum_comp (Equiv.inv kˣ)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := ψ1 _ _ (rel_dil hs ht hr hq (a⁻¹).ne_zero)
      rw [Units.val_inv_eq_inv_val, inv_inv] at this
      rw [← this, Equiv.inv_apply, Units.val_inv_eq_inv_val]
    · refine Finset.sum_eq_zero fun a _ => ψ0 _ ?_
      rintro ⟨q, hq⟩
      have := rel_dil hs ht hr hq (inv_ne_zero a.ne_zero)
      rw [smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul] at this
      exact hex ⟨_, this⟩
end GlobalTheory.LevelHecke
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (R V k W M : Type) [CommRing R] [AddCommGroup V] [Module R V] [Field k] [AddCommGroup W] [Module k W] [Fintype k] [DecidableEq k] [Finite W] [AddCommGroup M] [Module ℂ M] (res : R →+* k) (t : R) (Λ : Submodule R V) (π : V → W) (Φ : Pr R V k → M), Function.Surjective res → res t = 0 → (∀ x : V, t • x = 0 → x = 0) → (∀ s x, res s ≠ 0 → s • x ∈ Λ → x ∈ Λ) → Red res t Λ π → (∀ g : Module.Dual k W, g ≠ 0 → ∃ d : Pr R V k, d.L = Λ ∧ (∀ x ∈ Λ, d.f x = g (π x)) ∧ ∑ᶠ q ∈ {q | Pr.Inc res t d q}, Φ q = 0) → (∀ q : Pr R V k, q.Ok res → q.IsKer Λ → ∑ a : kˣ, Φ (q.dil (a : k)) = 0) → ∀ q : Pr R V k, q.Ok res → q.IsKer Λ → Φ q = 0 := by
  first | exact @GlobalTheory.LevelHecke.eq_zero_of_upSum_of_norm | exact GlobalTheory.LevelHecke.eq_zero_of_upSum_of_norm | (intros; apply GlobalTheory.LevelHecke.eq_zero_of_upSum_of_norm <;> assumption)
