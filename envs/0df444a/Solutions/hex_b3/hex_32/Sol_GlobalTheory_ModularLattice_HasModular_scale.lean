-- Prove2me | solution 1 for GlobalTheory.ModularLattice.HasModular.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:26.470859+00:00
-- url     : https://prove2.me/submissions/fa9e84e5-160c-4393-ac78-3a2344776575

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Theorems.hex_d7.hex_0e.Thm_GlobalTheory_ModularLattice_map_algebraMap
import Theorems.hex_b3.hex_e1.Thm_GlobalTheory_ModularLattice_int_mul_mem
import Theorems.hex_f3.hex_d7.Thm_P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
import Theorems.hex_25.hex_4f.Thm_GlobalTheory_ModularLattice_cancel_mem
import Theorems.hex_1f.hex_84.Thm_GlobalTheory_ModularLattice_mem_of_dual
import Theorems.hex_1b.hex_5d.Thm_GlobalTheory_ModularLattice_span_eq_top_of_smul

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
namespace HasModular
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hadd : ∀ y x x', h y (x + x') = h y x + h y x')
    (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x) (hsy : ∀ x y, h y x = σ (h x y))
    {A b b' : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) (hb' : ∀ z, z ∈ b' ↔ σ z ∈ b) (hA : HasModular h A) :
    HasModular h (A * b * b') := by
  obtain ⟨L, hfg, hsp, hL⟩ := hA
  have hadd' : ∀ y y' x, h (y + y') x = h y x + h y' x := by
    intro y y' x; rw [hsy x (y + y'), hadd, map_add, ← hsy, ← hsy]
  have hsm' : ∀ (a : E) y x, h (a • y) x = σ a * h y x := by
    intro a y x; rw [hsy x (a • y), hsm, map_mul, ← hsy]
  have h0 : ∀ y, h y 0 = 0 := fun y => by simpa using hsm y 0 0
  have h0' : ∀ x, h 0 x = 0 := fun x => by rw [hsy, h0, map_zero]
  obtain ⟨t₀, ht₀, ht₀b⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hb
  have ht₀E : algebraMap (𝓞 E) E t₀ ≠ 0 := fun e => ht₀ (RingOfIntegers.ext e)
  have hb'0 : b' ≠ 0 := by
    intro e
    have : σ (algebraMap (𝓞 E) E t₀) ∈ b' := (hb' _).2 (by rwa [hσ])
    rw [e, FractionalIdeal.mem_zero_iff] at this
    exact ht₀E (by rw [← hσ (algebraMap (𝓞 E) E t₀), this, map_zero])
  let μ : E →ₗ[𝓞 E] (Fin d → E) →ₗ[𝓞 E] (Fin d → E) :=
    LinearMap.mk₂ (𝓞 E) (fun t y => t • y) add_smul smul_assoc smul_add (fun c t y => smul_comm t c y)
  let M := Submodule.map₂ μ b.coeToSubmodule L
  have hM : ∀ t ∈ b, ∀ y ∈ L, t • y ∈ M := fun t ht y hy => Submodule.apply_mem_map₂ μ ht hy
  refine ⟨M, Submodule.FG.map₂ μ (FractionalIdeal.fg_of_isNoetherianRing le_rfl b) hfg,
    span_eq_top_of_smul hsp ht₀E (hM _ ht₀b), fun x => ⟨fun hx y hy => ?_, fun hx => ?_⟩⟩
  · simp only [M, Submodule.map₂_eq_span_image2] at hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, x, hx, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, hu, y, hy, rfl⟩ := hy
        change h (u • y) (t • x) ∈ _
        rw [hsm, hsm', show t * (σ u * h y x) = h y x * t * σ u by ring]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul ((hL x).1 hx y hy) ht)
          ((hb' _).2 (by rw [hσ]; exact hu))
      | zero => rw [h0']; exact FractionalIdeal.zero_mem _
      | add y y' _ _ h1 h2 => rw [hadd']; exact add_mem' _ h1 h2
      | smul o y _ h1 =>
        rw [← algebraMap_smul E o y, hsm', map_algebraMap]; exact int_mul_mem _ _ h1
    | zero => rw [h0]; exact FractionalIdeal.zero_mem _
    | add x x' _ _ h1 h2 => rw [hadd]; exact add_mem' _ h1 h2
    | smul o x _ h1 => rw [← algebraMap_smul E o x, hsm]; exact int_mul_mem _ _ h1
  · refine mem_of_dual hsm hb hL M hM fun y hy => cancel_mem hb'0 fun t ht => ?_
    have := hx _ (hM _ ((hb' t).1 ht) y hy)
    rwa [hsm', hσ] at this
end HasModular
end GlobalTheory.ModularLattice
