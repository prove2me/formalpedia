-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.exists_smul_mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:43:49.224924+00:00
-- url     : https://prove2.me/submissions/2f531923-ecba-4093-9358-53a3d009231b

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤) (y : Fin n → E) : ∃ ν : 𝓞 E, ν ≠ 0 ∧ ν • y ∈ L := by
  classical
  have hy : y ∈ Submodule.span E (L : Set (Fin n → E)) := by rw [hL]; trivial
  obtain ⟨c, hcs, hc⟩ := Submodule.mem_span_set.mp hy
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 E)) (c.support.image c)
  refine ⟨(b : 𝓞 E), nonZeroDivisors.coe_ne_zero b, ?_⟩
  rw [← hc, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun l hl => ?_
  obtain ⟨r, hr⟩ := hb (c l) (Finset.mem_image_of_mem _ hl)
  have : (b : 𝓞 E) • (c l • l) = r • l := by
    rw [← smul_assoc]
    have h2 : (b : 𝓞 E) • c l = algebraMap (𝓞 E) E r := by
      rw [← hr]
    rw [h2, Algebra.smul_def]
    rfl
  rw [this]
  exact L.smul_mem r (hcs hl)
