-- Prove2me | solution 1 for RockafellianRelax.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:27:11.701219+00:00
-- url     : https://prove2.me/submissions/d7bbfb38-8ee8-4dfa-8276-00e21226ba62

import Mathlib
import Definitions.hex_a0.hex_3b.Def_RockafellianRelax_IsExact
import Definitions.hex_55.hex_cb.Def_RockafellianRelax_argmin
import Definitions.hex_3e.hex_c8.Def_RockafellianRelax_Supplement_IsProper
import Definitions.hex_0f.hex_a0.Def_RockafellianRelax_Supplement_subdiff

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Theorem 5.1 (first-order optimality condition).** Royset, Chen & Eckstrand, arXiv:2204.04762v4, Theorem 5.1, p.24: "For the problem of
minimizing a proper function φ : ℝⁿ → R̄, suppose that f : ℝᵐ × ℝⁿ → R̄ is an exact Rockafellian
supported by ȳ ∈ ℝᵐ. Then, the following necessary first-order optimality condition holds:
x⋆ ∈ argmin_x φ(x) ⟹ ∃u⋆ ∈ ℝᵐ such that (ȳ, 0) ∈ ∂f(u⋆, x⋆)."

**Formalization Note.** `∂` is the general (limiting) subdifferential `subdiff`, empty where `f` is
not finite, and `argmin` carries the domain condition of p.6. `f` is not assumed proper, lsc or
convex. The existential `u⋆` is kept as printed. -/
theorem solution {m n : ℕ} (φ : (Fin n → ℝ) → EReal) (hφ : IsProper φ)
    (f : (Fin m → ℝ) × (Fin n → ℝ) → EReal) (ybar : Fin m → ℝ) (hex : IsExact f φ ybar) :
    ∀ xs : Fin n → ℝ, xs ∈ argmin φ →
      ∃ us : Fin m → ℝ, (ybar, (0 : Fin n → ℝ)) ∈ subdiff f (us, xs) := by
        intro xs hxs
        obtain ⟨hdom, hle⟩ := hxs
        refine ⟨0, ?_⟩
        have hR := hex.1
        have hV := hex.2
        have h0 : f (0, xs) = φ xs := hR xs
        have hV0 : minValue f 0 = ⨅ y, φ y := by
          unfold minValue; exact iInf_congr (fun x => hR x)
        have hmin : φ xs ≤ ⨅ y, φ y := by simpa using hle
        have key : ∀ u x, f (0, xs) + ((ybar ⬝ᵥ u : ℝ) : EReal) ≤ f (u, x) := by
          intro u x
          calc f (0, xs) + ((ybar ⬝ᵥ u : ℝ) : EReal) = φ xs + ((ybar ⬝ᵥ u : ℝ) : EReal) := by rw [h0]
           _ ≤ minValue f 0 + ((ybar ⬝ᵥ u : ℝ) : EReal) := by
              gcongr; rw [hV0]; exact hmin
           _ ≤ minValue f u := hV u
           _ ≤ f (u, x) := iInf_le _ x
        have hne : f (0, xs) ≠ ⊤ := by rw [h0]; exact hdom
        have hinner : ∀ z : EuclideanSpace ℝ (Fin m ⊕ Fin n),
            inner ℝ (jointEuclid (ybar, (0 : Fin n → ℝ))) (z - jointEuclid ((0 : Fin m → ℝ), xs))
              = ybar ⬝ᵥ (jointEuclid.symm z).1 := by
          intro z
          simp [jointEuclid, PiLp.inner_apply, Fintype.sum_sum_type, dotProduct, mul_comm]
        refine ⟨by rw [h0]; exact hφ.2 xs, ?_⟩
        · refine ⟨by simpa using hne, fun _ => jointEuclid ((0 : Fin m → ℝ), xs),
            fun _ => jointEuclid (ybar, (0 : Fin n → ℝ)), tendsto_const_nhds, tendsto_const_nhds,
            tendsto_const_nhds, fun _ => ?_⟩
          refine ⟨by simpa using hne, fun ε hε => Filter.Eventually.of_forall (fun z => ?_)⟩
          simp only [Equiv.symm_apply_apply]
          rw [hinner z]
          calc f (0, xs) + ((ybar ⬝ᵥ (jointEuclid.symm z).1
                  - ε * ‖z - jointEuclid ((0 : Fin m → ℝ), xs)‖ : ℝ) : EReal)
              ≤ f (0, xs) + ((ybar ⬝ᵥ (jointEuclid.symm z).1 : ℝ) : EReal) := by
                gcongr
                have := norm_nonneg (z - jointEuclid ((0 : Fin m → ℝ), xs))
                nlinarith
            _ ≤ f ((jointEuclid.symm z).1, (jointEuclid.symm z).2) := key _ _
            _ = f (jointEuclid.symm z) := rfl
