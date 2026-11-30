-- Prove2me | solution 1 for GlobalTheory.LKTorus.Model.mem_normSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:06:22.371137+00:00
-- url     : https://prove2.me/submissions/fb7aee77-5873-4a85-a7e4-37ea002351a7

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.Model
open Complex
namespace GlobalTheory.LKTorus.Model
theorem _root_.solution {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] (c : A →ₐ[k] A)
    (a : fixU k c) :
    a ∈ normSub k c ↔ ∃ (t : kˣ) (x : Aˣ), ((a : Aˣ) : A) = algebraMap k A t * (x * c x) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem a ha => exact ha
    | one => exact ⟨1, 1, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨s, x, hs⟩ := ha
      obtain ⟨t, y, ht⟩ := hb
      refine ⟨s * t, x * y, ?_⟩
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul, hs, ht]
      ring
    | inv a _ ha =>
      obtain ⟨s, x, hs⟩ := ha
      refine ⟨s⁻¹, x⁻¹, ?_⟩
      have h1 : ((a : Aˣ) : A) * (algebraMap k A ((s⁻¹ : kˣ) : k) * (((x⁻¹ : Aˣ) : A) * c ((x⁻¹ : Aˣ) : A))) = 1 := by
        rw [hs]
        calc _ = (algebraMap k A (s : k) * algebraMap k A ((s⁻¹ : kˣ) : k)) * (((x : Aˣ) : A) * ((x⁻¹ : Aˣ) : A))
              * (c ((x : Aˣ) : A) * c ((x⁻¹ : Aˣ) : A)) := by ring
          _ = 1 := by rw [← map_mul, ← map_mul]; simp
      rw [Subgroup.coe_inv]
      exact Units.inv_eq_of_mul_eq_one_right h1
  · intro h
    exact Subgroup.subset_closure h
end GlobalTheory.LKTorus.Model
