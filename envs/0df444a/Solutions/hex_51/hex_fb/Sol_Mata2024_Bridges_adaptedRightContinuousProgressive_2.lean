-- Prove2me | solution 2 for Mata2024.Bridges.adaptedRightContinuousProgressive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:40:53.784643+00:00
-- url     : https://prove2.me/submissions/bd487720-df1e-41f6-b071-b5b49ce84f41

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (Z : ℝ≥0→Ω→ℝ) (hZa : Adapted F Z)
    (hZc : ∀ ω t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t) :
    IsStronglyProgressive F Z := by
  intro i
  -- approximants
  let τ : ℕ → ℝ≥0 → ℕ := fun n t => ⌈(t:ℝ≥0) * 2^n⌉₊
  let Φ : ℕ → ℕ × Ω → ℝ := fun n q => Z (min ((q.1:ℝ≥0) / 2^n) i) q.2
  have hΦ : ∀ n, Measurable[(⊤ : MeasurableSpace ℕ).prod (F i)] (Φ n) := by
    intro n
    letI : MeasurableSpace ℕ := ⊤
    haveI : MeasurableSingletonClass ℕ := ⟨fun _ => trivial⟩
    haveI : Countable ℕ := inferInstance
    refine @measurable_from_prod_countable_right ℕ Ω ℝ _ (F i) _ _ _ _ ?_
    intro m
    exact hZa.measurable_le (i := min ((m:ℝ≥0) / 2^n) i) (j := i) (min_le_right _ _)
  have hmeas : ∀ n, StronglyMeasurable[(Subtype.instMeasurableSpace (α := ℝ≥0) (p := (· ∈ Iic i))).prod (F i)]
      (fun p : Iic i × Ω => Φ n (τ n p.1, p.2)) := by
    intro n
    letI : MeasurableSpace (Iic i × Ω) := (Subtype.instMeasurableSpace (α := ℝ≥0) (p := (· ∈ Iic i))).prod (F i)
    apply Measurable.stronglyMeasurable
    refine (hΦ n).comp (Measurable.prodMk ?_ ?_)
    · letI : MeasurableSpace ℕ := ⊤
      have h1 : Measurable (fun t : ℝ≥0 => ⌈t * 2^n⌉₊) :=
        (Nat.measurable_ceil).comp (measurable_id.mul_const _)
      exact h1.comp (measurable_subtype_coe.comp measurable_fst)
    · exact measurable_snd
  letI : MeasurableSpace (Iic i × Ω) := (Subtype.instMeasurableSpace (α := ℝ≥0) (p := (· ∈ Iic i))).prod (F i)
  refine stronglyMeasurable_of_tendsto (f := fun n (p : Iic i × Ω) => Φ n (τ n p.1, p.2))
    (g := fun (p : Iic i × Ω) => Z p.1 p.2) atTop hmeas ?_
  rw [tendsto_pi_nhds]
  rintro ⟨⟨t, ht⟩, ω⟩
  have hti : t ≤ i := ht
  have hlim : Tendsto (fun n : ℕ => min ((τ n t : ℝ≥0) / 2^n) i) atTop (𝓝[Ici t] t) := by
    have hlow : ∀ n : ℕ, t ≤ min ((τ n t : ℝ≥0) / 2^n) i := by
      intro n
      refine le_min ?_ hti
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hup : ∀ n : ℕ, min ((τ n t : ℝ≥0) / 2^n) i ≤ t + (1/2)^n := by
      intro n
      refine (min_le_left _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := Nat.ceil_lt_add_one ((zero_le : (0:ℝ≥0) ≤ t * 2^n))
      calc (τ n t : ℝ≥0) ≤ t * 2^n + 1 := this.le
        _ = (t + (1/2)^n) * 2^n := by
          rw [add_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hT : Tendsto (fun n : ℕ => t + (1/2:ℝ≥0)^n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ≥0)) (by
          rw [one_div]; exact inv_lt_one_of_one_lt₀ (by norm_num)))
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT hlow hup, ?_⟩
    exact Eventually.of_forall hlow
  exact ((hZc ω t).tendsto.comp hlim)
