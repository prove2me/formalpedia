-- Prove2me | solution 1 for LefebvreVariations.ame_five_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T15:20:36.423263+00:00
-- url     : https://prove2.me/submissions/8af30b23-10f1-4abb-a544-2c53ca1f5783

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

/-! An AME(5,2) state from an integer vector `f`, checked by the kernel.

`ψ = M^(-1/2) · f` with `f : Config 5 2 → ℤ` and `M = Σ_w f(w)² = 32`.
For every permutation `π`, entry `(x, y)` of the reduced density matrix of `permuteState π ψ`
on the first `5/2` factors is `M⁻¹ · gram π x y`, where `gram π x y` is the integer sum
`Σ_z f(π·(x,z)) f(π·(y,z))`. The kernel checks `gram π x y = K · δ_xy` with `K = 8`
for all `5!` permutations, and `K / M = 2^(-5/2)` gives the maximally mixed matrix.
The five-qubit ring graph state: `f w = (-1)^(Σ_i w_i w_{i+1})`, indices mod 5. -/

open OpenQuantumProblem35

namespace AMECert

def gram {n d : ℕ} (m : ℕ) (hm : m ≤ n) (f : Config n d → ℤ) (π : Equiv.Perm (Fin n))
    (x y : Config m d) : ℤ :=
  ∑ z : Config (n - m) d,
    f (permuteConfig π (combineFirst m hm x z)) * f (permuteConfig π (combineFirst m hm y z))

noncomputable def stateOf {n d : ℕ} (M : ℕ) (f : Config n d → ℤ) : StateVector n d :=
  mkStateVector fun w => ((Real.sqrt (M : ℝ)⁻¹ : ℝ) : ℂ) * (f w : ℂ)

lemma stateOf_apply {n d : ℕ} (M : ℕ) (f : Config n d → ℤ) (w : Config n d) :
    (stateOf M f) w = ((Real.sqrt (M : ℝ)⁻¹ : ℝ) : ℂ) * (f w : ℂ) := rfl

theorem existsAME_of {n d : ℕ} (f : Config n d → ℤ) (M K : ℕ) (hM : 0 < M)
    (hMK : M = K * d ^ (n / 2))
    (hnorm : ∑ w, f w ^ 2 = (M : ℤ))
    (hgram : ∀ π x y, gram (n / 2) (Nat.div_le_self n 2) f π x y = if x = y then (K : ℤ) else 0) :
    ExistsAME n d := by
  have hc : (Real.sqrt (M : ℝ)⁻¹) ^ 2 = (M : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  refine ⟨stateOf M f, ?_, ?_⟩
  · unfold IsNormalized
    rw [EuclideanSpace.norm_eq]
    have : ∑ w, ‖(stateOf M f) w‖ ^ 2 = 1 := by
      simp only [stateOf_apply, norm_mul, Complex.norm_real, Complex.norm_intCast, mul_pow,
        Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
      have h2 : (∑ w, ((f w : ℝ)) ^ 2) = (M : ℝ) := by exact_mod_cast hnorm
      rw [h2, hc]
      field_simp
    simpa using this
  · intro π
    unfold HasMaximallyMixedFirstReduction
    ext x y
    have hg := hgram π x y
    unfold gram at hg
    simp only [reducedDensityFirst, maximallyMixed, permuteState, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fun, Fintype.card_fin]
    have hK : (K : ℂ) ≠ 0 := by
      rintro h0; rw [Nat.cast_eq_zero] at h0; subst h0; simp at hMK; omega
    have e : ∀ z, (stateOf M f).ofLp (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
        star ((stateOf M f).ofLp (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z))) =
        (((Real.sqrt (M : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * ((f (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
          f (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) : ℤ) : ℂ) := by
      intro z
      simp only [stateOf_apply, star_mul', RCLike.star_def, Complex.conj_ofReal, map_intCast]
      push_cast; ring
    rw [Finset.sum_congr rfl (fun z _ => e z), ← Finset.mul_sum, ← Int.cast_sum, hg, hc, hMK]
    split_ifs
    · push_cast; field_simp; simp
    · simp


def f (w : Config 5 2) : ℤ :=
  if ((w 0).val * (w 1).val + (w 1).val * (w 2).val + (w 2).val * (w 3).val
      + (w 3).val * (w 4).val + (w 4).val * (w 0).val) % 2 = 0 then 1 else -1

theorem hnorm : ∑ w, f w ^ 2 = ((32 : ℕ) : ℤ) := by decide +kernel

theorem hgram : ∀ π x y,
    gram (5 / 2) (Nat.div_le_self 5 2) f π x y = if x = y then ((8 : ℕ) : ℤ) else 0 := by
  decide +kernel

end AMECert

theorem solution : ExistsAME 5 2 :=
  AMECert.existsAME_of AMECert.f 32 8 (by norm_num) (by norm_num) AMECert.hnorm AMECert.hgram
