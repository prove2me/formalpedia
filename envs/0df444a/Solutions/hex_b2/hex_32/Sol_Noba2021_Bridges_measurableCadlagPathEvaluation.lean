-- Prove2me | solution 1 for Noba2021.Bridges.measurableCadlagPathEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:24:38.143514+00:00
-- url     : https://prove2.me/submissions/2a50e08d-4c38-494a-b1e1-6053a3e4f40c

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ V : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ, Measurable V ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        ∀ t, V (p,t) = p t := by
  let k (n : ℕ) (u : ℝ≥0) : ℕ := ⌈((n:ℝ)+1)*(u:ℝ)⌉₊
  let v (n m : ℕ) : ℝ≥0 := (m:ℝ≥0)/((n:ℝ≥0)+1)
  let G (n : ℕ) (p : (ℝ≥0 → ℝ) × ℝ≥0) : EReal :=
    (p.1 (v n (k n p.2)):EReal)
  have hm (n : ℕ) : Measurable (G n) := by
    have h : Measurable (fun p : (ℝ≥0 → ℝ) × ℕ => p.1 (v n p.2)) :=
      measurable_from_prod_countable_left (fun m => measurable_pi_apply (v n m))
    have hc : Measurable (fun u : ℝ≥0 => (u:ℝ)) := NNReal.continuous_coe.measurable
    have hk : Measurable (k n) := Nat.measurable_ceil.comp (measurable_const.mul hc)
    have hP : Measurable (fun p : (ℝ≥0 → ℝ) × ℝ≥0 => (p.1,k n p.2)) :=
      measurable_fst.prodMk (hk.comp measurable_snd)
    unfold G
    change Measurable (((↑) : ℝ → EReal) ∘ ((fun p : (ℝ≥0 → ℝ) × ℕ => p.1 (v n p.2)) ∘
      (fun p : (ℝ≥0 → ℝ) × ℝ≥0 => (p.1,k n p.2))))
    exact measurable_coe_real_ereal.comp (h.comp hP)
  let V (p : (ℝ≥0 → ℝ) × ℝ≥0) := (limsup (fun n => G n p) atTop).toReal
  refine ⟨V,measurable_ereal_toReal.comp (Measurable.limsup hm),?_⟩
  intro p hp t
  have hL (n : ℕ) : t ≤ v n (k n t) := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hq : (t:ℝ) ≤ (k n t:ℝ)/((n:ℝ)+1) := by
      apply (le_div_iff₀ hn).mpr
      simpa only [k,mul_comm] using Nat.le_ceil (((n:ℝ)+1)*(t:ℝ))
    unfold v
    exact_mod_cast hq
  have hU (n : ℕ) : (v n (k n t):ℝ) ≤ (t:ℝ)+1/((n:ℝ)+1) := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hk := (Nat.ceil_lt_add_one (a := ((n:ℝ)+1)*(t:ℝ)) (by positivity)).le
    change (↑((k n t:ℝ≥0)/((n:ℝ≥0)+1)):ℝ) ≤ (t:ℝ)+1/((n:ℝ)+1)
    rw [NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    apply (div_le_iff₀ hn).mpr
    have hh : ((t:ℝ)+1/((n:ℝ)+1))*((n:ℝ)+1)=((n:ℝ)+1)*(t:ℝ)+1 := by
      field_simp [hn.ne'] <;> ring
    rw [hh]
    exact hk
  have hV : Tendsto (fun n => (v n (k n t):ℝ)) atTop (𝓝 (t:ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => by exact_mod_cast hL n) hU
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (t:ℝ)
  have ht : Tendsto (fun n => v n (k n t)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hV,Eventually.of_forall hL⟩
  have H := continuous_coe_real_ereal.continuousAt.tendsto.comp ((hp t).tendsto.comp ht)
  change Tendsto (fun n => G n (p,t)) atTop (𝓝 (p t:EReal)) at H
  change (limsup (fun n => G n (p,t)) atTop).toReal = p t
  rw [H.limsup_eq,EReal.toReal_coe]
