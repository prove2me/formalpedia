-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_dyadic_term_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:53:18.870941+00:00
-- url     : https://prove2.me/submissions/f057b553-f81a-4572-9beb-43634135037b

import Theorems.hex_80.hex_1f.Thm_LoeffenRenaud2010_Bridges_actual_running_sup_exp_integrable
import Theorems.hex_4f.hex_a5.Thm_LoeffenRenaud2010_Bridges_actual_last_cell_terminal_limit
import Theorems.hex_c2.hex_08.Thm_LoeffenRenaud2010_Bridges_strict_dyadic_predecessor_limit
import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits
import Theorems.hex_0e.hex_c6.Thm_LoeffenRenaud2010_Bridges_finite_exponential_terminal_envelope
import Theorems.hex_3e.hex_4e.Thm_LoeffenRenaud2010_Bridges_measurable_nat_indexed_eval
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (q x : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (hT : 0 < T)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hs : ∀ w, σ w ≤ T) (N : ℕ) (c : ℕ → ℝ) :
    let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
    let V := fun z => Real.exp (-q*(σ z : ℝ)) * f
      (if σ z = 0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)
    let u := fun n i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
    let m := fun n w => Nat.ceil (((σ w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    let G := fun n w => if m n w = 0 then
      Real.exp (-q*(u n 0:ℝ))*f (x+X.X (u n 0) w-rightLimit D (u n 0) w)
      else Real.exp (-q*(u n (m n w):ℝ))*f
        (x+X.X (u n (m n w)) w-rightLimit D (u n (m n w-1)) w)
    Integrable V P ∧ (∀ n, Integrable (G n) P) ∧
      Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 (∫ w, V w ∂P)) := by
  intro f V u m G
  let S := fun (w : Ω) => runningSup X T w
  let H := fun (w : Ω) => ∑ i ∈ Finset.range N, |c i| * Real.exp ((i:ℝ)*(x+S w))
  have hH : Integrable H P := by
    apply integrable_finsetSum
    intro i hi
    have hh := LoeffenRenaud2010.Bridges.actual_running_sup_exp_integrable X (i:ℝ)
      (Nat.cast_nonneg _) T
    have H' := hh.const_mul (|c i| * Real.exp ((i:ℝ)*x))
    simpa [S,mul_add,Real.exp_add,mul_assoc] using H'
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hσm : Measurable σ := by
    apply measurable_of_Iic
    intro t
    change MeasurableSet {w | σ w ≤ t}
    exact 𝓕.le t _ (by simpa only [WithTop.coe_le_coe]
      using hσ.measurableSet_le t)
  have hM (n : ℕ) : Measurable (m n) :=
    Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp
      (hσm.div_const T)).mul measurable_const)
  have hD' := dividendStrategy_rightLimit_adapted_rightCont D hD
  have hDm (t : ℝ≥0) : Measurable (fun w => rightLimit D t w) :=
    (hD' t).mono (𝓕.rightCont.le t) le_rfl
  have hXm (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
  let A (n j : ℕ) (w : Ω) :=
    Real.exp (-q*(u n j:ℝ))*f (x+X.X (u n j) w-rightLimit D (u n (j-1)) w)
  have hGm (n : ℕ) : AEStronglyMeasurable (G n) P := by
    apply Measurable.aestronglyMeasurable
    have H (j : ℕ) : Measurable (A n j) :=
      measurable_const.mul (hf.measurable.comp ((measurable_const.add (hXm _)).sub (hDm _)))
    have eq : G n = fun w => A n (m n w) w := by
      funext w
      dsimp only [G,A]
      by_cases hw : m n w = 0 <;> simp [hw]
    rw [eq]
    exact LoeffenRenaud2010.Bridges.measurable_nat_indexed_eval (m n) (hM n) _ H
  have hGbound (n : ℕ) (w : Ω) : ‖G n w‖ ≤ H w := by
    have ht : u n (m n w) ≤ T := by
      by_cases hw : σ w = 0
      · simp [m,u,hw]
      · have hb := LoeffenRenaud2010.Bridges.strict_dyadic_predecessor_limit
          (σ w) T (pos_iff_ne_zero.mpr hw) hT (hs w)
        exact (hb.1 n).2.2.2
    have Hx := runningSup_monotone_and_path_le X w
    have hX : X.X (u n (m n w)) w ≤ S w :=
      (Hx.2 _).trans (Hx.1 ht)
    have hDr : 0 ≤ rightLimit D (u n (m n w-1)) w := by
      have hh := hD.2.1 w (show (0:ℝ≥0) ≤ u n (m n w-1) from zero_le)
      change D 0 w ≤ D (u n (m n w-1)) w at hh
      rw [hD.1 w] at hh
      exact hh.trans (dividendStrategy_le_rightLimit D hD w _)
    have he : G n w = A n (m n w) w := by
      dsimp only [G,A]
      by_cases hw : m n w = 0 <;> simp [hw]
    rw [he]
    exact LoeffenRenaud2010.Bridges.finite_exponential_terminal_envelope N c q _ _ _
      hq (by positivity) (by linarith)
  have hGl (w : Ω) : Tendsto (fun n => G n w) atTop (𝓝 (V w)) := by
    by_cases hw : σ w=0
    · have hMw (n : ℕ) : m n w=0 := by simp [m,hw]
      simpa [G,V,hMw,hw,u,X.X_zero] using (tendsto_const_nhds (x := f (x-rightLimit D 0 w)) : Tendsto (fun _ : ℕ => f (x-rightLimit D 0 w)) atTop (𝓝 (f (x-rightLimit D 0 w))))
    · have hp : 0 < σ w := pos_iff_ne_zero.mpr hw
      obtain ⟨hRound,hA,hB⟩ := LoeffenRenaud2010.Bridges.strict_dyadic_predecessor_limit
        (σ w) T hp hT (hs w)
      have hm0 (n : ℕ) : m n w≠0 := (hRound n).1.ne'
      have H := LoeffenRenaud2010.Bridges.actual_last_cell_terminal_limit X D hD x q f hf w
        (σ w) hp (fun n => u n (m n w-1)) (fun n => u n (m n w)) hA hB
      simpa only [G,V,if_neg (hm0 _),if_neg hw] using H
  exact LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits P G V H hH hGm
    (fun n => ae_of_all _ (hGbound n)) (ae_of_all _ hGl)
