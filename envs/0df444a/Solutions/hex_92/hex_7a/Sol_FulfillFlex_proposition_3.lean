-- Prove2me | solution 1 for FulfillFlex.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T23:07:58.404508+00:00
-- url     : https://prove2.me/submissions/4deb6d2e-4b63-44b7-a148-dc580572e147

import Mathlib
import Definitions.hex_5c.hex_1a.Def_FulfillFlex_Assumption1
import Definitions.hex_40.hex_15.Def_FulfillFlex_Assumption2
import Definitions.hex_57.hex_6c.Def_FulfillFlex_dlpValue
import Definitions.hex_79.hex_a6.Def_FulfillFlex_meanDemand
import Definitions.hex_7d.hex_b7.Def_FulfillFlex_expectedCost
import Theorems.hex_59.hex_e5.Thm_FulfillFlex_cost_bound
import Theorems.hex_c6.hex_67.Thm_FulfillFlex_dlp_scales_linearly

open scoped ENNReal
open FulfillFlex

private lemma finiteMean_of_finiteSecondMoment {N : ℕ} {ν : PMF (DC N → ℕ)}
    (hν : FiniteSecondMoment ν) : FiniteMean ν := by
  intro j
  have hle : ∑' d, ν d * (d j : ℝ≥0∞) ≤ ∑' d, ν d * ((d j : ℝ≥0∞)) ^ 2 := by
    apply ENNReal.tsum_le_tsum
    intro d
    gcongr
    have hnat : d j ≤ d j * d j := Nat.le_mul_self (d j)
    have hcast : (d j : ℝ≥0∞) ≤ ((d j * d j : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hnat
    simpa [sq] using hcast
  exact ne_top_of_le_ne_top (hν j) hle

private lemma dayLaw_eq_pure_nil_of_mean_zero {N : ℕ} {ν : PMF (DC N → ℕ)}
    {α : DC N → unitInterval} (hν : FiniteMean ν) (hzero : ∀ j, meanDemand ν j = 0) :
    dayLaw ν α = PMF.pure [] := by
  have hd_zero : ∀ d : DC N → ℕ, ν d ≠ 0 → d = 0 := by
    intro d hd
    funext j
    have hsum0 : ∑' d', ν d' * (d' j : ℝ≥0∞) = 0 := by
      have hto : (∑' d', ν d' * (d' j : ℝ≥0∞)).toReal = 0 := hzero j
      exact (ENNReal.toReal_eq_zero_iff _).mp hto |>.resolve_right (hν j)
    have hterm : ν d * (d j : ℝ≥0∞) = 0 :=
      (ENNReal.tsum_eq_zero.mp hsum0) d
    have hdj : (d j : ℝ≥0∞) = 0 := (mul_eq_zero.mp hterm).resolve_left hd
    exact Nat.cast_eq_zero.mp hdj
  have harr_nil : ∀ d : DC N → ℕ, ν d ≠ 0 → arrivalsOf d = [] := by
    intro d hd
    rw [hd_zero d hd]
    unfold arrivalsOf
    simp
  have hshuf_nil : shuffle ([] : List (DC N)) = PMF.pure [] := by
    ext l
    simp only [shuffle, PMF.map_apply, PMF.pure_apply]
    by_cases hl : l = []
    · subst hl
      simp
    · simp [hl]
  ext w
  rw [dayLaw, PMF.bind_apply]
  have hterm : ∀ d, ν d * ((shuffle (arrivalsOf d)).bind (attachCoins α)) w =
      ν d * (PMF.pure ([] : List (DC N × Bool))) w := by
    intro d
    by_cases hd : ν d = 0
    · simp [hd]
    · rw [harr_nil d hd, hshuf_nil, PMF.pure_bind]
      rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]

private lemma horizonLaw_eq_pure_nil_of_dayLaw {N : ℕ} {ν : PMF (DC N → ℕ)}
    {α : DC N → unitInterval} (hday : dayLaw ν α = PMF.pure []) (T : ℕ) :
    horizonLaw ν α T = PMF.pure [] := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [horizonLaw, ih, hday, PMF.pure_bind, List.nil_append]
    exact PMF.map_id (PMF.pure [])

theorem solution {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (p : DC N → ℝ) (α : DC N → unitInterval) (b : DC N → ℝ) (ν : PMF (DC N → ℕ))
    (hdiag : ∀ j, (j, j) ∈ A) (hA1 : Assumption1 A c p) (hA2 : Assumption2 A c)
    (hb : ∀ j, 0 ≤ b j) (hν : FiniteSecondMoment ν) :
    ∃ M : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ θ : DC N → DC N → ℝ,
      expectedCost ν α A c p θ ((T : ℝ) • b) T
        ≤ ENNReal.ofReal
            ((1 + M / √(T : ℝ)) * dlpValue A c p α ((T : ℝ) • meanDemand ν) ((T : ℝ) • b)) := by
  have hμ_nn : ∀ j, 0 ≤ meanDemand ν j := fun _ => ENNReal.toReal_nonneg
  by_cases hpos : ∃ j, 0 < meanDemand ν j
  · obtain ⟨hscale, hval_pos⟩ := dlp_scales_linearly A c p α (meanDemand ν) b hA1 hμ_nn hb
    have hv₁_pos : 0 < dlpValue A c p α (meanDemand ν) b := hval_pos hpos
    obtain ⟨M₀, hcost⟩ := cost_bound A c p α b ν hdiag hA1 hA2 hb hν
    refine ⟨M₀ / dlpValue A c p α (meanDemand ν) b, fun T hT => ?_⟩
    obtain ⟨θ, hθ⟩ := hcost T hT
    refine ⟨θ, le_trans hθ (le_of_eq (congrArg ENNReal.ofReal ?_))⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hsqrt_ne : √(T : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    have hv₁_ne : dlpValue A c p α (meanDemand ν) b ≠ 0 := ne_of_gt hv₁_pos
    have hsc := hscale (T : ℝ) hT_pos
    rw [hsc]
    have hsq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (le_of_lt hT_pos)
    calc
      (T : ℝ) * dlpValue A c p α (meanDemand ν) b + M₀ * √(T : ℝ)
        = (T : ℝ) * dlpValue A c p α (meanDemand ν) b +
            (M₀ / dlpValue A c p α (meanDemand ν) b / √(T : ℝ)) *
              ((T : ℝ) * dlpValue A c p α (meanDemand ν) b) := by
          congr 1
          calc
            M₀ * √(T : ℝ)
              = M₀ * (√(T : ℝ) * √(T : ℝ) / √(T : ℝ)) := by rw [mul_div_cancel_right₀ _ hsqrt_ne]
            _ = M₀ * ((T : ℝ) / √(T : ℝ)) := by rw [hsq]
            _ = (M₀ / dlpValue A c p α (meanDemand ν) b / √(T : ℝ)) *
                  ((T : ℝ) * dlpValue A c p α (meanDemand ν) b) := by
                field_simp [hsqrt_ne, hv₁_ne]
      _ = (1 + M₀ / dlpValue A c p α (meanDemand ν) b / √(T : ℝ)) *
            ((T : ℝ) * dlpValue A c p α (meanDemand ν) b) := by ring
  · push Not at hpos
    have hzero : ∀ j, meanDemand ν j = 0 := fun j => le_antisymm (hpos j) (hμ_nn j)
    have hν_mean : FiniteMean ν := finiteMean_of_finiteSecondMoment hν
    have hday := dayLaw_eq_pure_nil_of_mean_zero (α := α) hν_mean hzero
    refine ⟨0, fun T _ => ⟨0, ?_⟩⟩
    unfold expectedCost expectation
    rw [horizonLaw_eq_pure_nil_of_dayLaw hday T]
    simp [PMF.pure_apply, run, initState, pathCost]
