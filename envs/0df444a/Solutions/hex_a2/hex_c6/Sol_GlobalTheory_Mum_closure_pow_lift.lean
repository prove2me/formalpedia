-- Prove2me | solution 1 for GlobalTheory.Mum.closure_pow_lift
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:31:00.453006+00:00
-- url     : https://prove2.me/submissions/935022f8-e276-4e26-a48a-7fac9783bb54

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpen
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum
theorem _root_.solution {L L' : Type*} [CommRing L] [CommRing L'] (ρ : L →+* L') (C : Subring L) (u : L)
    (hu : u ∈ C) (G : Set L') (hG : ∀ g ∈ G, ∃ k : ℕ, ∃ w ∈ C, ρ w = ρ u ^ k * g) :
    ∀ z ∈ Subring.closure G, ∃ k : ℕ, ∃ w ∈ C, ρ w = ρ u ^ k * z := by
  intro z hz
  induction hz using Subring.closure_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨0, 0, C.zero_mem, by simp⟩
  | one => exact ⟨0, 1, C.one_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k1, w1, hw1, e1⟩ := hx
    obtain ⟨k2, w2, hw2, e2⟩ := hy
    refine ⟨k1 + k2, w1 * u ^ k2 + w2 * u ^ k1, C.add_mem (C.mul_mem hw1 (C.pow_mem hu _)) (C.mul_mem hw2 (C.pow_mem hu _)), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, e1, e2]; ring
  | neg x _ hx =>
    obtain ⟨k, w, hw, e⟩ := hx
    exact ⟨k, -w, C.neg_mem hw, by rw [map_neg, e]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k1, w1, hw1, e1⟩ := hx
    obtain ⟨k2, w2, hw2, e2⟩ := hy
    exact ⟨k1 + k2, w1 * w2, C.mul_mem hw1 hw2, by rw [map_mul, e1, e2]; ring⟩
