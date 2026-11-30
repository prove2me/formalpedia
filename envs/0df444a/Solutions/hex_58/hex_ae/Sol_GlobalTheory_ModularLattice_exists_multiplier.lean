-- Prove2me | solution 1 for GlobalTheory.ModularLattice.exists_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:27.618425+00:00
-- url     : https://prove2.me/submissions/4b2cc745-0d48-4449-bfab-7be9784d4fd3

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Theorems.hex_d7.hex_0e.Thm_GlobalTheory_ModularLattice_map_algebraMap
import Theorems.hex_b3.hex_e1.Thm_GlobalTheory_ModularLattice_int_mul_mem
import Theorems.hex_f3.hex_d7.Thm_P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
import Theorems.hex_8c.hex_01.Thm_GlobalTheory_ModularLattice_conj_inv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}
namespace GlobalTheory.ModularLattice
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {A : FractionalIdeal (𝓞 E)⁰ E} (hA0 : A ≠ 0)
    (hA : ∀ z ∈ A, σ z ∈ A) (p : Ideal (𝓞 E)) (hp : p.IsMaximal) (θ : 𝓞 E) (hθ : conjO σ θ - θ ∉ p) :
    ∃ s : E, σ s = s ∧ s ∈ A⁻¹ ∧ ∃ z ∈ A, ∃ a : 𝓞 E, a ∉ p ∧ algebraMap (𝓞 E) E a = s * z := by
  have hint : ∀ s ∈ A⁻¹, ∀ z ∈ A, ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = s * z := fun s hs z hz =>
    (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff hA0).1 hs z hz)
  obtain ⟨s, hs, z, hz, hsz⟩ : ∃ s ∈ A⁻¹, ∃ z ∈ A, s * z ∉ (p : FractionalIdeal (𝓞 E)⁰ E) := by
    by_contra hcon
    push Not at hcon
    have hle : A⁻¹ * A ≤ (p : FractionalIdeal (𝓞 E)⁰ E) := FractionalIdeal.mul_le.2 hcon
    rw [inv_mul_cancel₀ hA0] at hle
    obtain ⟨x, hx, hx1⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hle (FractionalIdeal.one_mem_one _))
    have : x = 1 := RingOfIntegers.ext hx1
    exact hp.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ hx))
  have hs' := conj_inv_mem hσ hA0 hA s hs
  obtain ⟨a, ha⟩ := hint s hs z hz
  obtain ⟨a', ha'⟩ := hint _ hs' z hz
  have hap : a ∉ p := fun e => hsz ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, e, ha⟩)
  have key : ∀ t : 𝓞 E, t * a + conjO σ t * a' ∉ p →
      ∃ s : E, σ s = s ∧ s ∈ A⁻¹ ∧ ∃ z ∈ A, ∃ a : 𝓞 E, a ∉ p ∧ algebraMap (𝓞 E) E a = s * z := by
    intro t ht
    refine ⟨algebraMap (𝓞 E) E t * s + σ (algebraMap (𝓞 E) E t * s), by rw [map_add, hσ, add_comm], ?_, z, hz, _, ht, ?_⟩
    · refine add_mem' _ (int_mul_mem _ _ hs) ?_
      rw [map_mul, map_algebraMap]; exact int_mul_mem _ _ hs'
    · rw [map_add, map_mul, map_mul, map_mul, ha, ha', map_algebraMap]; ring
  by_cases h1 : 1 * a + conjO σ 1 * a' ∈ p
  · refine key θ fun h2 => ?_
    have h3 : (conjO σ θ - θ) * a ∈ p := by
      have := p.sub_mem (p.mul_mem_left (conjO σ θ) h1) h2
      rw [map_one] at this
      convert this using 1; ring
    exact (hp.isPrime.mem_or_mem h3).elim hθ hap
  · exact key 1 h1
end GlobalTheory.ModularLattice
