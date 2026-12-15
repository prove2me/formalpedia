-- Prove2me | solution 1 for OpenProblems.QEDE221.qede221_singular
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-15T11:16:02.134702+00:00
-- url     : https://prove2.me/submissions/9e360bfa-463d-4aa7-99ea-d8e3dbe6ab00
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_43.hex_29.Def_QED_E221
import Theorems.hex_ed.hex_eb.Thm_OpenProblems_QEDE221_core_singular

open OpenProblems.QEDE221

noncomputable section

/-- L03 (inline, fully proven): bridge between the point-existence conclusion
`InscribesRegularQuad γ` and the equivalent statement on the compact parameter
domain `Ico 0 1`.

Math context: `IsJordanCurve γ` gives continuity, period-1 periodicity
(`hJ.2.1 : ∀ t, γ (t + 1) = γ t`), image in `H2`, and injectivity on `Ico 0 1`
(`hJ.2.2.2`). The forward direction lifts each vertex `pᵢ ∈ Set.range γ` to a
parameter `sᵢ`, shifts it into the fundamental domain via the ℤ-shift
`γ (s + n) = γ s` (two manual inductions from `hJ.2.1`), and recovers parameter
distinctness from `InjOn`. The backward direction takes the parameters
`γ tᵢ` directly, with distinctness again from `InjOn`. -/
theorem quad_iff_params_aux (γ : ℝ → ℂ) (hJ : IsJordanCurve γ) :
    InscribesRegularQuad γ ↔
      ∃ t₁ t₂ t₃ t₄ : ℝ,
        t₁ ∈ Set.Ico (0 : ℝ) 1 ∧ t₂ ∈ Set.Ico (0 : ℝ) 1 ∧
          t₃ ∈ Set.Ico (0 : ℝ) 1 ∧ t₄ ∈ Set.Ico (0 : ℝ) 1 ∧
        t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄ ∧ t₂ ≠ t₃ ∧ t₂ ≠ t₄ ∧ t₃ ≠ t₄ ∧
        hdist (γ t₁) (γ t₂) = hdist (γ t₂) (γ t₃) ∧
          hdist (γ t₂) (γ t₃) = hdist (γ t₃) (γ t₄) ∧
          hdist (γ t₃) (γ t₄) = hdist (γ t₄) (γ t₁) ∧
          hdist (γ t₁) (γ t₃) = hdist (γ t₂) (γ t₄) := by
  -- ℤ-shift of the period-1 curve (manual, per docstring gotcha)
  have hZ : ∀ (s : ℝ) (n : ℤ), γ (s + n) = γ s := by
    intro s n
    have hNat : ∀ (k : ℕ), γ (s + (k : ℝ)) = γ s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : s + ((k + 1 : ℕ) : ℝ) = (s + (k : ℝ)) + 1 := by push_cast; ring
        rw [e, hJ.2.1, ih]
    have hNeg : ∀ (k : ℕ), γ (s - (k : ℝ)) = γ s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e1 : s - ((k + 1 : ℕ) : ℝ) = (s - (k : ℝ)) - 1 := by push_cast; ring
        rw [e1, ← hJ.2.1 ((s - (k : ℝ)) - 1)]
        ring_nf
        exact ih
    by_cases hn : 0 ≤ n
    · have hc : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      have e : s + (n : ℝ) = s + (n.toNat : ℝ) := by linarith [hc]
      rw [e]
      exact hNat n.toNat
    · have hn' : n < 0 := Int.lt_of_not_ge hn
      have hc : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr hn'))
      have e : s + (n : ℝ) = s - ((-n).toNat : ℝ) := by linarith [hc]
      rw [e]
      exact hNeg (-n).toNat
  -- fract shift keeps the point, lands in the fundamental domain
  have mem₁ : ∀ s : ℝ, s - ⌊s⌋ ∈ Set.Ico (0 : ℝ) 1 := by
    intro s
    exact ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
  have key : ∀ s : ℝ, γ (s - ⌊s⌋) = γ s := by
    intro s
    have := hZ s (-⌊s⌋)
    convert this using 1
    push_cast
    ring
  constructor
  · rintro ⟨p₁, p₂, p₃, p₄, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩, ⟨s₄, hs₄⟩,
      hne12, hne13, hne14, hne23, hne24, hne34, hd12, hd23, hd34, hd13⟩
    have hp₁ : γ (s₁ - ⌊s₁⌋) = p₁ := by rw [key, hs₁]
    have hp₂ : γ (s₂ - ⌊s₂⌋) = p₂ := by rw [key, hs₂]
    have hp₃ : γ (s₃ - ⌊s₃⌋) = p₃ := by rw [key, hs₃]
    have hp₄ : γ (s₄ - ⌊s₄⌋) = p₄ := by rw [key, hs₄]
    refine ⟨s₁ - ⌊s₁⌋, s₂ - ⌊s₂⌋, s₃ - ⌊s₃⌋, s₄ - ⌊s₄⌋,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mem₁ _
    · exact mem₁ _
    · exact mem₁ _
    · exact mem₁ _
    · intro h; apply hne12; rw [← hp₁, ← hp₂, h]
    · intro h; apply hne13; rw [← hp₁, ← hp₃, h]
    · intro h; apply hne14; rw [← hp₁, ← hp₄, h]
    · intro h; apply hne23; rw [← hp₂, ← hp₃, h]
    · intro h; apply hne24; rw [← hp₂, ← hp₄, h]
    · intro h; apply hne34; rw [← hp₃, ← hp₄, h]
    · rw [hp₁, hp₂, hp₃]; exact hd12
    · rw [hp₂, hp₃, hp₄]; exact hd23
    · rw [hp₃, hp₄, hp₁]; exact hd34
    · rw [hp₁, hp₃, hp₂, hp₄]; exact hd13
  · rintro ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, h12, h13, h14, h23, h24, h34,
      hd12, hd23, hd34, hd13⟩
    refine ⟨γ t₁, γ t₂, γ t₃, γ t₄,
      Set.mem_range_self t₁, Set.mem_range_self t₂,
      Set.mem_range_self t₃, Set.mem_range_self t₄,
      ?_, ?_, ?_, ?_, ?_, ?_, hd12, hd23, hd34, hd13⟩
    · exact fun h ↦ h12 (hJ.2.2.2 ht₁ ht₂ h)
    · exact fun h ↦ h13 (hJ.2.2.2 ht₁ ht₃ h)
    · exact fun h ↦ h14 (hJ.2.2.2 ht₁ ht₄ h)
    · exact fun h ↦ h23 (hJ.2.2.2 ht₂ ht₃ h)
    · exact fun h ↦ h24 (hJ.2.2.2 ht₂ ht₄ h)
    · exact fun h ↦ h34 (hJ.2.2.2 ht₃ ht₄ h)

/-- Assembly: the non-differentiable branch of QED-E221. The open core
`core_singular` (imported child, decomposition L04 of this target) produces the
four compact-domain parameters; the bridge lemma transports them to vertices. -/
theorem solution :
    ∀ γ : ℝ → ℂ, IsJordanCurve γ → ¬ Differentiable ℝ γ → InscribesRegularQuad γ := by
  intro γ hJ hnd
  exact (quad_iff_params_aux γ hJ).mpr (core_singular γ hJ hnd)

end
