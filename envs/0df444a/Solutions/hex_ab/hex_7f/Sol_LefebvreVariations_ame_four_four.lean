-- Prove2me | solution 1 for LefebvreVariations.ame_four_four
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T15:22:35.577034+00:00
-- url     : https://prove2.me/submissions/5dc41880-ae64-4c0f-aadb-1beacf204e1c

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

/-! An AME(4,4) state from an integer vector `f`, checked by the kernel.

`ψ = M^(-1/2) · f` with `f : Config 4 4 → ℤ` and `M = Σ_w f(w)² = 16`.
For every permutation `π`, entry `(x, y)` of the reduced density matrix of `permuteState π ψ`
on the first `4/2` factors is `M⁻¹ · gram π x y`, where `gram π x y` is the integer sum
`Σ_z f(π·(x,z)) f(π·(y,z))`. The kernel checks `gram π x y = K · δ_xy` with `K = 1`
for all `4!` permutations, and `K / M = 4^(-4/2)` gives the maximally mixed matrix.
From two orthogonal Latin squares of order 4 over GF(4) (elements as 2-bit numbers, `α = 2`): `f w = 1` iff `w 2 = w 0 + w 1` and `w 3 = w 0 + α w 1` in GF(4). -/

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


/-- Multiplication by `α` in GF(4) = GF(2)[α]/(α² + α + 1), elements as 2-bit numbers. -/
def mulα (b : ℕ) : ℕ := if b = 0 then 0 else if b = 1 then 2 else if b = 2 then 3 else 1

def f (w : Config 4 4) : ℤ :=
  if (w 2).val = Nat.xor (w 0).val (w 1).val ∧ (w 3).val = Nat.xor (w 0).val (mulα (w 1).val)
  then 1 else 0

theorem hnorm : ∑ w, f w ^ 2 = ((16 : ℕ) : ℤ) := by decide +kernel

theorem hgram : ∀ π x y,
    gram (4 / 2) (Nat.div_le_self 4 2) f π x y = if x = y then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

end AMECert

theorem solution : ExistsAME 4 4 :=
  AMECert.existsAME_of AMECert.f 16 1 (by norm_num) (by norm_num) AMECert.hnorm AMECert.hgram
