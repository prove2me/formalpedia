-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_partition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:28.593828+00:00
-- url     : https://prove2.me/submissions/0ff61571-1e97-42a5-a380-139acfde3fc6

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (T : ℝ) (N : ℕ)
    (hT : 0 < T) (hN : 1 ≤ N) :
    (∀ j, 0 < roundedClockDuration T N j) ∧
    UnitaryProducts.switchTime (roundedClockDuration T N) (N+1) = T ∧
    ∀ j < N+1, ∀ s ∈ Ioo
      (UnitaryProducts.switchTime (roundedClockDuration T N) j)
      (UnitaryProducts.switchTime (roundedClockDuration T N) (j+1)),
      H ((⌊(N : ℝ) * s / T + 1 / 2⌋ : ℝ) / N) = H (j/N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  -- Step 1 (paper, before (2.5) (`eq:rounded`)): the rounded clock holds the end samples for T/(2N)
  -- and the
  -- interior samples for T/N, so the durations are T/(2N), T/N, …, T/N, T/(2N).
  let τ := roundedClockDuration T N
  have hτ : ∀ j, 0 < τ j := fun j ↦ by
    dsimp only [τ, roundedClockDuration]; split_ifs <;> positivity
  have hτmid : ∀ j, j ≠ 0 → j ≠ N → τ j = T/N := fun j h0 hN' ↦
    if_neg (by rintro (h | h) <;> contradiction)
  -- The switch times are (2j - 1)T/(2N) for 1 ≤ j ≤ N, and the last one is T.
  have hsw : ∀ j, 1 ≤ j → j ≤ N →
      UnitaryProducts.switchTime τ j = (2*(j:ℝ)-1)*T/(2*N) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [UnitaryProducts.switchTime_succ, UnitaryProducts.switchTime_zero]
      change 0 + (if 0 = 0 ∨ 0 = N then T/(2*N) else T/N) = _
      rw [if_pos (Or.inl rfl)]; push_cast; ring
    | succ j hj ih =>
      intro hjN
      rw [UnitaryProducts.switchTime_succ, ih (by omega), hτmid j (by omega) (by omega)]
      push_cast; field_simp; ring
  have hswT : UnitaryProducts.switchTime τ (N+1) = T := by
    rw [UnitaryProducts.switchTime_succ, hsw N hN le_rfl]
    change _ + (if N = 0 ∨ N = N then T/(2*N) else T/N) = T
    rw [if_pos (Or.inr rfl)]; field_simp; ring
  -- Step 2: on the j-th open piece ⌊Ns/T + 1/2⌋ = j, so the rounded clock holds H(j/N); the
  -- three cases j = 0, 0 < j < N and j = N differ only in which end of the piece is special.
  have hp : ∀ j < N+1, ∀ s ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ
    (j+1)),
      (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) s = H (j/N) := by
    intro j hj s hs
    have key : ⌊(N:ℝ)*s/T + 1 / 2⌋ = (j:ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          rw [UnitaryProducts.switchTime_zero] at hs
          have : 0 ≤ (N:ℝ)*s/T := div_nonneg (mul_nonneg hN0.le hs.1.le) hT.le
          push_cast
          linarith
        · have h1 := hs.1
          rw [hsw j hpos (by omega), div_lt_iff₀ (by positivity)] at h1
          have h2 : (2*(j:ℝ)-1)/2 < N*s/T := by rw [lt_div_iff₀ hT]; linarith
          linarith
      · rcases Nat.lt_or_ge j N with hjN | hjN
        · have h1 := hs.2
          rw [hsw (j+1) (by omega) (by omega), lt_div_iff₀ (by positivity)] at h1
          have h2 : (N:ℝ)*s/T < (2*(j:ℝ)+1)/2 := by rw [div_lt_iff₀ hT]; push_cast at h1; linarith
          linarith
        · have hjN' : j = N := by omega
          subst hjN'
          have h1 := hs.2
          rw [hswT] at h1
          have h2 : (j:ℝ)*s/T < j := by rw [div_lt_iff₀ hT]; exact mul_lt_mul_of_pos_left h1 hN0
          linarith
    change H ((⌊(N : ℝ)*s/T + 1 / 2⌋ : ℝ)/N) = H (j/N)
    rw [key, Int.cast_natCast]
  exact ⟨hτ, hswT, hp⟩
end UnitaryProducts.Paper
