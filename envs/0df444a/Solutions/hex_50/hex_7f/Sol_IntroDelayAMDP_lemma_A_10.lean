-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:09:08.531685+00:00
-- url     : https://prove2.me/submissions/4960d0b9-c361-4594-bd78-126878f25aa5

import Mathlib
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Definitions.hex_27.hex_6c.Def_IntroDelayAMDP_valueIter
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants
import Definitions.hex_c3.hex_8d.Def_IntroDelayAMDP_bias2
import Definitions.hex_8c.hex_c3.Def_IntroDelayAMDP_alg1QHat
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_d0.hex_53.Thm_IntroDelayAMDP_Aux_A9_attempt_conc

namespace IntroDelayAMDP.A10

open MeasureTheory

/-- functions factoring through a countable statistic with measurable fibres are measurable -/
theorem meas_of_fiber {Ω D β : Type*} [Countable D] [MeasurableSpace β] {m : MeasurableSpace Ω}
    (d : Ω → D) (hd : ∀ x, MeasurableSet[m] {ω | d ω = x}) (F : D → β) :
    Measurable[m] (fun ω => F (d ω)) := by
  intro S _
  have : (fun ω => F (d ω)) ⁻¹' S = ⋃ x ∈ F ⁻¹' S, {ω | d ω = x} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => hd x

theorem log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  set y := x / (2 + x) with hy
  have h2 : 0 < 2 + x := by linarith
  have hy0 : 0 ≤ y := div_nonneg hx h2.le
  have hy1 : y < 1 := by rw [hy, div_lt_one h2]; linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h1y : 1 + y = (1 + x) * (1 - y) := by
    rw [hy]; field_simp; ring
  have hpos : 0 < 1 - y := by linarith
  have hlog : Real.log (1 + y) - Real.log (1 - y) = Real.log (1 + x) := by
    rw [h1y, Real.log_mul (by linarith) hpos.ne']; ring
  rw [hlog] at hs
  have hle := hs.nonneg (fun k => by positivity) |> fun _ =>
    le_hasSum hs 0 (fun k _ => by positivity)
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at hle
  calc 2 * x / (2 + x) = 2 * y := by rw [hy]; ring
    _ ≤ _ := hle

/-- scalar implicit-exploration inequality -/
theorem ix_scalar {w z q γ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hq : 0 < q) (hγ : 0 < γ) :
    Real.exp (w * (γ * z / (q + γ / 2))) ≤ 1 + w * (γ * z / q) := by
  set x := γ * z / q with hx
  have hx0 : 0 ≤ x := by positivity
  have hstep : γ * z / (q + γ / 2) ≤ 2 * x / (2 + x) := by
    rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]
    have : γ * z * z ≤ γ * z := by nlinarith [mul_nonneg hγ.le hz0]
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hγ.le hz0) hq.le]
  have hlog := log_one_add_ge hx0
  have h1 : w * (γ * z / (q + γ / 2)) ≤ w * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left (hstep.trans hlog) hw0
  have hconv : Real.exp (w * Real.log (1 + x)) ≤ (1 - w) * Real.exp 0 + w * Real.exp (Real.log (1 + x)) := by
    have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (Real.log (1 + x)))
      (by linarith : 0 ≤ 1 - w) hw0 (by ring)
    simpa [smul_eq_mul] using this
  rw [Real.exp_zero, Real.exp_log (by linarith)] at hconv
  calc Real.exp (w * (γ * z / (q + γ / 2))) ≤ Real.exp (w * Real.log (1 + x)) := Real.exp_le_exp.2 h1
    _ ≤ _ := hconv
    _ = 1 + w * x := by ring

/-- exponential supermartingale tower bound -/
theorem exp_tower {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω) (hle : ∀ k, ℱ k ≤ m0) (hmono : Monotone ℱ)
    (Z : ℕ → Ω → ℝ) (hZm : ∀ k, Measurable[ℱ (k + 1)] (Z k))
    (hZb : ∀ k, ∃ B, ∀ ω, |Z k ω| ≤ B)
    (hZ : ∀ k, μ[fun ω => Real.exp (Z k ω) | ℱ k] ≤ᵐ[μ] fun _ => 1) (n : ℕ) :
    ∫ ω, Real.exp (∑ k ∈ Finset.range n, Z k ω) ∂μ ≤ 1 := by
  -- measurability and boundedness of partial sums
  have hSm : ∀ n, Measurable[ℱ n] (fun ω => ∑ k ∈ Finset.range n, Z k ω) := by
    intro n
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (hZm k).mono (hmono (Finset.mem_range.1 hk)) le_rfl
  have hSb : ∀ n, ∃ B, ∀ ω, |∑ k ∈ Finset.range n, Z k ω| ≤ B := by
    intro n
    choose B hB using hZb
    refine ⟨∑ k ∈ Finset.range n, B k, fun ω => ?_⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hB k ω)
  have hexpInt : ∀ (g : Ω → ℝ) (m : MeasurableSpace Ω), m ≤ m0 → Measurable[m] g →
      (∃ B, ∀ ω, |g ω| ≤ B) → Integrable (fun ω => Real.exp (g ω)) μ := by
    intro g m hm hg ⟨B, hB⟩
    refine Integrable.of_bound (C := Real.exp B) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Real.measurable_exp.comp (hg.mono hm le_rfl))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB ω))
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hle n
    set S := fun ω => ∑ k ∈ Finset.range n, Z k ω
    have hS := hSm n
    have hSI := hexpInt S _ (hle n) hS (hSb n)
    have hZI := hexpInt (Z n) _ (hle (n+1)) (hZm n) (hZb n)
    obtain ⟨BS, hBS⟩ := hSb n
    have hprodI : Integrable ((fun ω => Real.exp (S ω)) * fun ω => Real.exp (Z n ω)) μ := by
      obtain ⟨BZ, hBZ⟩ := hZb n
      refine Integrable.of_bound (C := Real.exp BS * Real.exp BZ) ?_ (Filter.Eventually.of_forall fun ω => ?_)
      · exact (hSI.aestronglyMeasurable.mul hZI.aestronglyMeasurable)
      · simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hBS ω)))
          (Real.exp_le_exp.2 ((le_abs_self _).trans (hBZ ω))) (Real.exp_pos _).le (Real.exp_pos _).le
    have heq : (fun ω => Real.exp (∑ k ∈ Finset.range (n + 1), Z k ω)) =
        (fun ω => Real.exp (S ω)) * fun ω => Real.exp (Z n ω) := by
      funext ω; simp [S, Finset.sum_range_succ, Real.exp_add]
    rw [heq, ← integral_condExp hm]
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ n) (μ := μ)
      (show StronglyMeasurable[ℱ n] (fun ω => Real.exp (S ω)) from (Real.measurable_exp.comp hS).stronglyMeasurable) hprodI hZI
    rw [integral_congr_ae hpull]
    calc ∫ ω, ((fun ω => Real.exp (S ω)) * μ[fun ω => Real.exp (Z n ω) | ℱ n]) ω ∂μ
        ≤ ∫ ω, Real.exp (S ω) ∂μ := by
          refine integral_mono_ae ?_ hSI ?_
          · refine Integrable.of_bound (C := Real.exp BS * 1) ?_ ?_
            · exact hSI.aestronglyMeasurable.mul (integrable_condExp.aestronglyMeasurable)
            · filter_upwards [hZ n, condExp_nonneg (m := ℱ n) (μ := μ)
                (f := fun ω => Real.exp (Z n ω)) (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)] with ω h1 h0
              simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                abs_of_nonneg h0]
              exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hBS ω))) h1 h0 (Real.exp_pos _).le
          · filter_upwards [hZ n] with ω h1
            simp only [Pi.mul_apply]
            calc Real.exp (S ω) * μ[fun ω => Real.exp (Z n ω) | ℱ n] ω ≤ Real.exp (S ω) * 1 :=
                  mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
              _ = _ := mul_one _
      _ ≤ 1 := ih

/-- Markov for the exponential -/
theorem markov_exp {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (hYb : ∃ B, ∀ ω, |Y ω| ≤ B)
    (hint : ∫ ω, Real.exp (Y ω) ∂μ ≤ 1) (t : ℝ) :
    μ {ω | t < Y ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨B, hB⟩ := hYb
  have hI : Integrable (fun ω => Real.exp (Y ω)) μ := by
    refine Integrable.of_bound (C := Real.exp B) (Real.measurable_exp.comp hY).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB ω))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos (Y ω)).le) hI (Real.exp t)
  have hsub : {ω | t < Y ω} ⊆ {ω | Real.exp t ≤ Real.exp (Y ω)} := fun ω h =>
    Real.exp_le_exp.2 (le_of_lt h)
  have hreal : μ.real {ω | Real.exp t ≤ Real.exp (Y ω)} ≤ Real.exp (-t) := by
    have h1 : Real.exp t * μ.real {ω | Real.exp t ≤ Real.exp (Y ω)} ≤ 1 := hm.trans hint
    set r := μ.real {ω | Real.exp t ≤ Real.exp (Y ω)}
    have hr : r = Real.exp (-t) * (Real.exp t * r) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hr]; calc Real.exp (-t) * (Real.exp t * r) ≤ Real.exp (-t) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := mul_one _
  calc μ {ω | t < Y ω} ≤ μ {ω | Real.exp t ≤ Real.exp (Y ω)} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | Real.exp t ≤ Real.exp (Y ω)}) := by
        rw [ofReal_measureReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end IntroDelayAMDP.A10


namespace IntroDelayAMDP.A10

open IntroDelayAMDP Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
set_option linter.unusedSectionVars false

theorem trajProb_nonneg (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) {h : ℕ} (t : Fin (h + 1) → St × A) :
    0 ≤ trajProb L P π t := by
  unfold trajProb
  refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
    (Finset.prod_nonneg fun i _ => hP.1 _ _ _)) (Finset.prod_nonneg fun i _ => (hπ _).1 _)

theorem valueIter_nonneg (P : St → A → St → ℝ) (hP0 : ∀ s a s', 0 ≤ P s a s')
    (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a) (π : St → A → ℝ) (hπ : IsPolicy π) :
    ∀ n s, 0 ≤ valueIter P c π n s
  | 0, s => by simp [valueIter]
  | n + 1, s => by
    simp only [valueIter]
    exact Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) (add_nonneg (hc s a)
      (Finset.sum_nonneg fun s' _ => mul_nonneg (hP0 _ _ _) (valueIter_nonneg P hP0 c hc π hπ n s')))

theorem qFun_nonneg (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a) (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) :
    0 ≤ qFun L P c π s a := by
  unfold qFun vFun
  exact add_nonneg (hc s a) (Finset.sum_nonneg fun s' _ =>
    mul_nonneg (hP.1 _ _ _) (valueIter_nonneg P hP.1 c hc π hπ _ _))

theorem occ_nonneg (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) : 0 ≤ occ L P π s a := by
  have := (Infra.trajProb_sums L P hP π hπ).2.1 (L.layer s) (L.layer_lt s) s a rfl
  rw [← this]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (trajProb_nonneg L P hP π hπ t)
    (by split_ifs <;> norm_num)

theorem occ_le_one (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) : occ L P π s a ≤ 1 := by
  have h2 := (Infra.trajProb_sums L P hP π hπ).2.1 (L.layer s) (L.layer_lt s) s a rfl
  have h1 := (Infra.trajProb_sums L P hP π hπ).1 (L.layer s) (L.layer_lt s)
  rw [← h2]; conv_rhs => rw [← h1]
  refine Finset.sum_le_sum fun t _ => ?_
  have := trajProb_nonneg L P hP π hπ t
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact this

theorem occS_le_one (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) [Nonempty A] (s : St) : occS L P π s ≤ 1 ∧ 0 ≤ occS L P π s := by
  have hsum : ∑ a, occ L P π s a = occS L P π s := by
    simp only [occ, ← Finset.mul_sum, (hπ s).2, mul_one]
  constructor
  · -- occS = ∑ₐ occ ≤ ... use trajectory sums
    have h1 := (Infra.trajProb_sums L P hP π hπ).1 (L.layer s) (L.layer_lt s)
    rw [← hsum, ← h1]
    have : ∀ a, occ L P π s a = ∑ t : Fin (L.layer s + 1) → St × A,
        trajProb L P π t * (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0) := fun a =>
      ((Infra.trajProb_sums L P hP π hπ).2.1 (L.layer s) (L.layer_lt s) s a rfl).symm
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.mul_sum]
    have hnn := trajProb_nonneg L P hP π hπ t
    refine mul_le_of_le_one_right hnn ?_
    by_cases hx : (t (Fin.last (L.layer s))).1 = s
    · rw [Finset.sum_eq_single (t (Fin.last (L.layer s))).2]
      · split_ifs <;> norm_num
      · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h]
      · simp
    · rw [Finset.sum_eq_zero]; · norm_num
      intro b _; rw [if_neg]; intro h; apply hx; rw [h]
  · rw [← hsum]; exact Finset.sum_nonneg fun a _ => occ_nonneg L P hP π hπ s a

theorem occ_pos_of_traj (m : ℕ) (hm : m + 1 = H) (L : LayeredSpace St H) (P : St → A → St → ℝ)
    (hP : IsTransition L P) (π : St → A → ℝ) (hπ : IsPolicy π) (t : Fin (m + 1) → St × A)
    (ht : 0 < trajProb L P π t) (s : St) (a : A) (hs : L.layer s ≤ m)
    (hts : t ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a)) : 0 < occ L P π s a := by
  set c' : St → A → ℝ := fun s' a' => if (s', a') = (s, a) then 1 else 0 with hc'
  have h3 := (Infra.trajProb_sums L P hP π hπ).2.2 m hm c' s a hs
  have hc'0 : ∀ s a, 0 ≤ c' s a := fun s a => by simp only [hc']; split_ifs <;> norm_num
  have hterm : ∀ t' : Fin (m + 1) → St × A, 0 ≤ trajProb L P π t' *
      (if t' ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a) then
        ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c' (t' i).1 (t' i).2 else 0) else 0) := by
    intro t'
    refine mul_nonneg (trajProb_nonneg L P hP π hπ t') ?_
    split_ifs
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hc'0]
    · exact le_refl _
  have hinner : 1 ≤ ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c' (t i).1 (t i).2 else 0) := by
    have := Finset.single_le_sum (f := fun i : Fin (m + 1) =>
      if L.layer s ≤ (i : ℕ) then c' (t i).1 (t i).2 else 0)
      (fun i _ => by split_ifs <;> simp [hc'0]) (Finset.mem_univ ⟨L.layer s, Nat.lt_succ_of_le hs⟩)
    simp only [le_refl, if_true, hts, hc', if_true] at this
    simpa using this
  have hge : trajProb L P π t ≤ ∑ t' : Fin (m + 1) → St × A, trajProb L P π t' *
      (if t' ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a) then
        ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c' (t' i).1 (t' i).2 else 0) else 0) := by
    calc trajProb L P π t = trajProb L P π t * 1 := (mul_one _).symm
      _ ≤ trajProb L P π t * (if t ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a) then
          ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c' (t i).1 (t i).2 else 0) else 0) := by
          rw [if_pos hts]; exact mul_le_mul_of_nonneg_left hinner ht.le
      _ ≤ _ := Finset.single_le_sum (fun t' _ => hterm t') (Finset.mem_univ t)
  rw [h3] at hge
  have hprod : 0 < occ L P π s a * qFun L P c' π s a := lt_of_lt_of_le ht hge
  rcases (occ_nonneg L P hP π hπ s a).lt_or_eq with h | h
  · exact h
  · rw [← h, zero_mul] at hprod; exact absurd hprod (lt_irrefl _)


theorem lay_le {m : ℕ} (hm : m + 1 = H) (L : LayeredSpace St H) (s : St) : L.layer s ≤ m := by
  have := L.layer_lt s; omega

/-- loss-to-go of a full trajectory from layer `lay` -/
noncomputable def Lt {m : ℕ} (c : St → A → ℝ) (lay : ℕ) (t : Fin (m + 1) → St × A) : ℝ :=
  ∑ i : Fin (m + 1), (if lay ≤ (i : ℕ) then c (t i).1 (t i).2 else 0)

theorem layer_sum {m : ℕ} (hm : m + 1 = H) (L : LayeredSpace St H) (t : Fin (m + 1) → St × A)
    (h : ℕ) (hh : h < m + 1) (f : St → A → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a,
      (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then f s a else 0) =
    if L.layer (t ⟨h, hh⟩).1 = h then f (t ⟨h, hh⟩).1 (t ⟨h, hh⟩).2 else 0 := by
  set x := t ⟨h, hh⟩ with hx
  have step1 : ∀ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∀ a,
      (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then f s a else 0) =
      (if (s, a) = x then f s a else 0) := by
    intro s hs a
    have hs' : L.layer s = h := (Finset.mem_filter.1 hs).2
    have : t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = x := by
      rw [hx]; congr 1; exact Fin.ext hs'
    rw [this]; simp only [eq_comm]
  rw [Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun a _ => step1 s hs a]
  rw [Finset.sum_filter]
  have : ∀ s, (if L.layer s = h then ∑ a, (if (s, a) = x then f s a else 0) else 0) =
      ∑ a, (if (s, a) = x then (if L.layer s = h then f s a else 0) else 0) := by
    intro s; split_ifs with h1
    · rfl
    · simp
  simp_rw [this]
  rw [← Fintype.sum_prod_type' (f := fun s a => if (s, a) = x then (if L.layer s = h then f s a else 0) else 0)]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem ix_traj (m : ℕ) (hm : m + 1 = H) (L : LayeredSpace St H) (P : St → A → St → ℝ)
    (hP : IsTransition L P) (π : St → A → ℝ) (hπ : IsPolicy π)
    (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1)
    (w : St → A → ℝ) (hw : ∀ s a, 0 ≤ w s a ∧ w s a ≤ 1) (γ : ℝ) (hγ : 0 < γ) :
    ∑ t : Fin (m + 1) → St × A, trajProb L P π t * Real.exp (γ / (H : ℝ) ^ 2 * ∑ s, ∑ a,
        w s a * (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then
          Lt c (L.layer s) t else 0) / (occ L P π s a + γ / 2))
      ≤ 1 + γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, w s a * qFun L P c π s a := by
  have hHpos : (0 : ℝ) < H := by
    have := L.layer_lt L.s0; exact_mod_cast (show 0 < H by omega)
  have hHm : (H : ℝ) = m + 1 := by rw [← hm]; push_cast; ring
  set q := occ L P π with hq
  have hq0 : ∀ s a, 0 ≤ q s a := occ_nonneg L P hP π hπ
  have hLt0 : ∀ (t : Fin (m + 1) → St × A) (l : ℕ), 0 ≤ Lt c l t := fun t l =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp [(hc _ _).1]
  have hLtH : ∀ (t : Fin (m + 1) → St × A) (l : ℕ), Lt c l t ≤ H := by
    intro t l
    calc Lt c l t ≤ ∑ _i : Fin (m + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> simp [(hc _ _).2]
      _ = H := by simp [hHm]
  -- abbreviations
  set G : (Fin (m + 1) → St × A) → St → A → ℝ := fun t s a =>
    w s a * (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then
      Lt c (L.layer s) t else 0) / (q s a + γ / 2) with hG
  set R : (Fin (m + 1) → St × A) → St → A → ℝ := fun t s a =>
    w s a * (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then
      Lt c (L.layer s) t else 0) / q s a with hR
  have hGite : ∀ t s a, G t s a = if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then
      w s a * Lt c (L.layer s) t / (q s a + γ / 2) else 0 := by
    intro t s a; simp only [hG]; split_ifs <;> simp
  have hRite : ∀ t s a, R t s a = if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le hm L s)⟩ = (s, a) then
      w s a * Lt c (L.layer s) t / q s a else 0 := by
    intro t s a; simp only [hR]; split_ifs <;> simp
  have hR0 : ∀ t s a, 0 ≤ R t s a := by
    intro t s a; rw [hRite]; split_ifs
    · exact div_nonneg (mul_nonneg (hw s a).1 (hLt0 t _)) (hq0 s a)
    · exact le_refl _
  have hmaps : ∀ s ∈ (Finset.univ : Finset St), L.layer s ∈ Finset.range H :=
    fun s _ => Finset.mem_range.2 (L.layer_lt s)
  -- per-trajectory bound
  have hper : ∀ t : Fin (m + 1) → St × A, 0 < trajProb L P π t →
      Real.exp (γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, G t s a) ≤ 1 + γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, R t s a := by
    intro t ht
    have hsplitG : ∑ s, ∑ a, G t s a = ∑ h ∈ Finset.range H,
        ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, G t s a :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    have hsplitR : ∑ s, ∑ a, R t s a = ∑ h ∈ Finset.range H,
        ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, R t s a :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    -- per layer
    have hlayer : ∀ h ∈ Finset.range H,
        Real.exp (γ / H * ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, G t s a) ≤
          1 + γ / H * ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, R t s a := by
      intro h hhm
      have hh : h < m + 1 := by rw [hm]; exact Finset.mem_range.1 hhm
      simp_rw [hGite, hRite]
      rw [layer_sum hm L t h hh, layer_sum hm L t h hh]
      set x := t ⟨h, hh⟩ with hx
      split_ifs with hlx
      · -- the visited pair is in layer h
        have hlx' : L.layer x.1 ≤ m := lay_le hm L x.1
        have htx : t ⟨L.layer x.1, Nat.lt_succ_of_le hlx'⟩ = (x.1, x.2) := by
          have hfe : (⟨L.layer x.1, Nat.lt_succ_of_le hlx'⟩ : Fin (m + 1)) = ⟨h, hh⟩ := Fin.ext hlx
          rw [hfe]
        have hqpos : 0 < q x.1 x.2 := occ_pos_of_traj m hm L P hP π hπ t ht x.1 x.2 hlx' htx
        set z := Lt c (L.layer x.1) t / H with hz
        have hz0 : 0 ≤ z := div_nonneg (hLt0 _ _) hHpos.le
        have hz1 : z ≤ 1 := by rw [hz, div_le_one hHpos]; exact hLtH _ _
        have key := ix_scalar (hw x.1 x.2).1 (hw x.1 x.2).2 hz0 hz1 hqpos hγ
        have e1 : γ / H * (w x.1 x.2 * Lt c (L.layer x.1) t / (q x.1 x.2 + γ / 2)) =
            w x.1 x.2 * (γ * z / (q x.1 x.2 + γ / 2)) := by
          rw [hz]; field_simp
        have e2 : γ / H * (w x.1 x.2 * Lt c (L.layer x.1) t / q x.1 x.2) =
            w x.1 x.2 * (γ * z / q x.1 x.2) := by
          rw [hz]; field_simp
        rw [e1, e2]; exact key
      · simp
    -- Jensen
    have hJ := (convexOn_exp).map_sum_le (t := Finset.range H) (w := fun _ => 1 / (H : ℝ))
      (p := fun h => γ / H * ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, G t s a)
      (fun _ _ => by positivity) (by simp [Finset.card_range]; field_simp)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have hlhs : γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, G t s a = ∑ h ∈ Finset.range H, 1 / (H : ℝ) *
        (γ / H * ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, G t s a) := by
      rw [hsplitG, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_; field_simp
    rw [hlhs]
    refine hJ.trans ?_
    calc ∑ h ∈ Finset.range H, 1 / (H : ℝ) *
          Real.exp (γ / H * ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, G t s a)
        ≤ ∑ h ∈ Finset.range H, 1 / (H : ℝ) *
          (1 + γ / H * ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h), ∑ a, R t s a) :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hlayer h hh) (by positivity)
      _ = 1 + γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, R t s a := by
          rw [hsplitR, Finset.mul_sum]
          simp only [mul_add, Finset.sum_add_distrib, mul_one, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          congr 1
          · field_simp
          · refine Finset.sum_congr rfl fun h _ => ?_; field_simp
  -- sum over trajectories
  have hsum1 := (Infra.trajProb_sums L P hP π hπ).1 m (by omega)
  calc ∑ t : Fin (m + 1) → St × A, trajProb L P π t * Real.exp (γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, G t s a)
      ≤ ∑ t : Fin (m + 1) → St × A, trajProb L P π t * (1 + γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, R t s a) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rcases (trajProb_nonneg L P hP π hπ t).lt_or_eq with ht | ht
        · exact mul_le_mul_of_nonneg_left (hper t ht) ht.le
        · rw [← ht]; simp
    _ = 1 + γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, ∑ t : Fin (m + 1) → St × A, trajProb L P π t * R t s a := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum1]
        congr 1
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ ≤ 1 + γ / (H : ℝ) ^ 2 * ∑ s, ∑ a, w s a * qFun L P c π s a := by
        gcongr with s _ a _
        have h3 := (Infra.trajProb_sums L P hP π hπ).2.2 m hm c s a (lay_le hm L s)
        have : ∑ t : Fin (m + 1) → St × A, trajProb L P π t * R t s a =
            w s a / q s a * (q s a * qFun L P c π s a) := by
          rw [← h3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [hR, Lt]; ring
        rw [this]
        rcases (hq0 s a).lt_or_eq with hqp | hqz
        · rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
          field_simp
          exact le_refl _
        · rw [← hqz]; simp only [div_zero, zero_mul, mul_zero]
          exact mul_nonneg (hw s a).1 (qFun_nonneg L P hP c (fun s a => (hc s a).1) π hπ s a)

end IntroDelayAMDP.A10


namespace IntroDelayAMDP.A10

open IntroDelayAMDP MeasureTheory Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
set_option linter.unusedSectionVars false

theorem meas_state (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) {β : Type*} [MeasurableSpace β]
    (F : AlgState St A → β) :
    Measurable[tapeFilt St A K H κ] (fun ω => F (runState L P ℓ p ω κ)) := by
  obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.1 κ
  have : (fun ω => F (runState L P ℓ p ω κ)) = fun ω => (F ∘ Φ) (d ω) := by
    funext ω; simp [hΦ ω]
  rw [this]; exact meas_of_fiber d hd _

theorem meas_state_traj (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (k n : ℕ) {β : Type*} [MeasurableSpace β]
    (F : AlgState St A → (Fin n → St × A) → β) :
    Measurable[tapeFilt St A K H (k + 1)]
      (fun ω => F (runState L P ℓ p ω k) (fun i : Fin n => alg1Traj L P ℓ p ω k i)) := by
  have hT := Infra.tape_measurability (K := K) L P hP ℓ p
  obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := hT.2.2.1 k
  have hmono := hT.2.1 k (k + 1) (Nat.le_succ k)
  have : (fun ω => F (runState L P ℓ p ω k) (fun i : Fin n => alg1Traj L P ℓ p ω k i)) =
      fun ω => (fun x : D × (Fin n → St × A) => F (Φ x.1) x.2)
        (d ω, fun i : Fin n => alg1Traj L P ℓ p ω k i) := by
    funext ω; simp [hΦ ω]
  rw [this]
  refine meas_of_fiber (m := tapeFilt St A K H (k + 1))
    (fun ω => (d ω, fun i : Fin n => alg1Traj L P ℓ p ω k i)) (fun x => ?_)
    (fun x : D × (Fin n → St × A) => F (Φ x.1) x.2)
  have : {ω : Tape St A K H | (d ω, fun i : Fin n => alg1Traj L P ℓ p ω k i) = x} =
      {ω | d ω = x.1} ∩ ⋂ i : Fin n, {ω | alg1Traj L P ℓ p ω k i = x.2 i} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.ext_iff, funext_iff]
  rw [this]
  exact (hmono _ (hd x.1)).inter (MeasurableSet.iInter fun i => hT.2.2.2.1 k i (x.2 i))

theorem measSet_state (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) (Q : AlgState St A → Prop) :
    MeasurableSet[tapeFilt St A K H κ] {ω | Q (runState L P ℓ p ω κ)} := by
  obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.1 κ
  have : {ω | Q (runState L P ℓ p ω κ)} = ⋃ x ∈ {x | Q (Φ x)}, {ω | d ω = x} := by
    ext ω; simp [hΦ ω]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => hd x

/-- the number of attempts is at most the number of episodes in which the estimate is active -/
theorem w_le_count (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (ω : Tape St A K H) :
    ∀ n k s a, (runState L P ℓ p ω n).w k s a ≤
      ((Finset.range n).filter (fun κ => (runState L P ℓ p ω κ).active k s a)).card := by
  classical
  intro n
  induction n with
  | zero => intro k s a; simp [runState, initState]
  | succ n ih =>
    intro k s a
    rw [Finset.range_add_one, Finset.filter_insert]
    have hn : n ∉ (Finset.range n).filter (fun κ => (runState L P ℓ p ω κ).active k s a) := by simp
    show (algStep L P ℓ p (Classical.arbitrary A) (runState L P ℓ p ω n) n (coins ω n)).w k s a ≤ _
    simp only [algStep]
    by_cases hk : k = n
    · simp [hk]
    · simp only [hk, if_false]
      by_cases ha : (runState L P ℓ p ω n).active k s a
      · rw [if_pos ha, if_pos ha, Finset.card_insert_of_notMem hn]; exact Nat.succ_le_succ (ih k s a)
      · rw [if_neg ha, if_neg ha]; exact ih k s a

theorem valueIter_le (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1) (π : St → A → ℝ)
    (hπ : ∀ s, (∀ a, 0 ≤ π s a) ∧ ∑ a, π s a = 1) :
    ∀ n s, valueIter P c π n s ≤ n
  | 0, s => by simp [valueIter]
  | n + 1, s => by
    simp only [valueIter]
    have hrow : ∀ a, ∑ s', P s a s' ≤ 1 := by
      intro a
      by_cases hl : L.layer s + 1 < H
      · rw [hP.2.2 s a hl]
      · rw [Finset.sum_eq_zero]; · norm_num
        intro s' _; by_contra hne
        have := hP.2.1 s a s' hne; have := L.layer_lt s'; omega
    have hv := valueIter_le L P hP c hc π hπ n
    calc ∑ a, π s a * (c s a + ∑ s', P s a s' * valueIter P c π n s')
        ≤ ∑ a, π s a * (1 + n) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((hπ s).1 a)
          refine add_le_add (hc s a).2 ?_
          calc ∑ s', P s a s' * valueIter P c π n s' ≤ ∑ s', P s a s' * n :=
                Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hv s') (hP.1 _ _ _)
            _ = (∑ s', P s a s') * n := by rw [Finset.sum_mul]
            _ ≤ 1 * n := mul_le_mul_of_nonneg_right (hrow a) (Nat.cast_nonneg _)
            _ = n := one_mul _
      _ = ((n + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, (hπ s).2]; push_cast; ring

end IntroDelayAMDP.A10


namespace IntroDelayAMDP.A10

open IntroDelayAMDP

theorem params (C : ℝ) (hC : 100 ≤ C) (S A H K : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < (tabParams C 0 S A H K δ).eta ∧ 0 < (tabParams C 0 S A H K δ).gamma ∧
    (tabParams C 0 S A H K δ).gamma ≤ 1 ∧ 1 ≤ (tabParams C 0 S A H K δ).nu ∧
    1 ≤ (tabParams C 0 S A H K δ).iota ∧ Real.log (32 / δ) ≤ (tabParams C 0 S A H K δ).iota ∧
    (tabParams C 0 S A H K δ).gamma = (tabParams C 0 S A H K δ).eta * (H : ℝ) ^ 2 ∧
    1 ≤ (tabParams C 0 S A H K δ).M := by
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set X := C * S * A * H * K / δ with hX
  have hprod : C ≤ C * S * A * H * K := by
    have h1 : (1 : ℝ) ≤ S * A * H * K := by
      have := mul_le_mul hS' hA' zero_le_one (by linarith)
      have := mul_le_mul this hH' zero_le_one (by positivity)
      have := mul_le_mul this hK' zero_le_one (by positivity)
      simpa using this
    nlinarith
  have hXC : C ≤ X := by
    rw [hX, le_div_iff₀ hδ]; nlinarith
  have hX32 : 32 / δ ≤ X := by
    rw [hX, div_le_div_iff_of_pos_right hδ]; linarith
  have hlogX : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := by
      have := Real.exp_one_lt_d9; linarith
    rw [Real.le_log_iff_exp_le (by linarith)]; exact this
  set ι := 2 * Real.log X with hι
  have hι1 : 1 ≤ ι := by linarith
  have hlog32 : Real.log (32 / δ) ≤ ι := by
    have := Real.log_le_log (by positivity) hX32; linarith
  set ν := 10 * ι ^ 2 with hν
  have hν1 : 1 ≤ ν := by nlinarith
  have hfirst : 0 < 1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ))) := by
    push_cast; positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA'
  have hsecond : 0 < Real.sqrt ((H * Real.log A + ι ^ 3) / ((H : ℝ) ^ 3 * (ν + H) * ι * S * A * K)) := by
    apply Real.sqrt_pos.2; apply div_pos; · positivity
    · positivity
  set η := min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ))))
    (Real.sqrt ((H * Real.log A + ι ^ 3) / ((H : ℝ) ^ 3 * (ν + H) * ι * S * A * K))) with hη
  have hη0 : 0 < η := lt_min hfirst hsecond
  have hηle : η ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ))) := min_le_left _ _
  have hγ1 : η * (H : ℝ) ^ 2 ≤ 1 := by
    have hden : 0 < C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ)) := by push_cast; positivity
    have : η * (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ))) ≤ 1 := by
      rw [le_div_iff₀ hden] at hηle; linarith
    push_cast at this
    have hbig : (H : ℝ) ^ 2 ≤ C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι := by
      have : 1 ≤ C ^ 3 * (ν + H) * ι := by
        have h1 : 1 ≤ C ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ C) 3]
        have h2 : 1 ≤ ν + H := by linarith
        calc (1:ℝ) = 1 * 1 * 1 := by ring
          _ ≤ C ^ 3 * (ν + H) * ι := by gcongr
      nlinarith [sq_nonneg (H : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hbig hη0.le]
  have hθ : 0 < C ^ 2 * η * (H : ℝ) ^ 2 * (ν + H) * ι := by positivity
  refine ⟨hη0, by simp only [tabParams]; positivity, hγ1, hν1, hι1, hlog32, rfl, ?_⟩
  simp only [tabParams]
  rw [Nat.one_le_ceil_iff]
  positivity

end IntroDelayAMDP.A10


namespace IntroDelayAMDP.A10

open IntroDelayAMDP MeasureTheory Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {m K : ℕ}
set_option linter.unusedSectionVars false

theorem expPolicy_isPolicy (η : ℝ) (G : St → A → ℝ) : IsPolicy (expPolicy η G) := by
  intro s
  have hpos : 0 < ∑ a', Real.exp (-η * G s a') :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  unfold expPolicy
  rw [← Finset.sum_div, div_self hpos.ne']

theorem policy_le_one (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) : π s a ≤ 1 := by
  rw [← (hπ s).2]
  exact Finset.single_le_sum (fun b _ => (hπ s).1 b) (Finset.mem_univ a)

noncomputable def wst (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (πstar : St → A → ℝ)
    (p : AlgParams) (k : ℕ) (st : AlgState St A) (s : St) (a : A) : ℝ :=
  occS L P πstar s * πstar s a *
    (if p.theta ≤ qLow L (confSet L p.beta st.obs) (expPolicy p.eta st.cumG) s a ∧
      (((Finset.range k).filter (fun k' => st.active k' s a)).card : ℝ) < p.nu then 1 else 0)

noncomputable def Xsum (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (k : ℕ) (st : AlgState St A)
    (t : Fin (m + 1) → St × A) (s : St) (a : A) : ℝ :=
  wst L P πstar p k st s a *
    (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le rfl L s)⟩ = (s, a) then
      Lt (ℓ k) (L.layer s) t else 0) /
    (occ L P (expPolicy p.eta st.cumG) s a + p.gamma / 2)

noncomputable def Ysum (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (k : ℕ) (st : AlgState St A) (s : St) (a : A) : ℝ :=
  wst L P πstar p k st s a * qFun L P (ℓ k) (expPolicy p.eta st.cumG) s a

noncomputable def Xst (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (k : ℕ) (st : AlgState St A)
    (t : Fin (m + 1) → St × A) : ℝ :=
  ∑ s, ∑ a, Xsum L P ℓ πstar p k st t s a

noncomputable def Yst (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (k : ℕ) (st : AlgState St A) : ℝ :=
  ∑ s, ∑ a, Ysum L P ℓ πstar p k st s a

theorem wst_bounds (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams) (k : ℕ) (st : AlgState St A)
    (s : St) (a : A) : 0 ≤ wst L P πstar p k st s a ∧ wst L P πstar p k st s a ≤ 1 := by
  have h1 := occS_le_one L P hP πstar hπ s
  have h2 := (hπ s).1 a
  have h3 := policy_le_one πstar hπ s a
  unfold wst
  have h4 : 0 ≤ occS L P πstar s * πstar s a := mul_nonneg h1.2 h2
  have h5 : occS L P πstar s * πstar s a ≤ 1 := by nlinarith
  split_ifs <;> constructor <;> nlinarith

theorem Lt_bounds (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1) (l : ℕ)
    (t : Fin (m + 1) → St × A) : 0 ≤ Lt c l t ∧ Lt c l t ≤ (m : ℝ) + 1 := by
  unfold Lt
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (hc _ _).1; exact le_rfl]
  · calc ∑ i : Fin (m + 1), (if l ≤ (i : ℕ) then c (t i).1 (t i).2 else 0)
        ≤ ∑ _i : Fin (m + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact (hc _ _).2; norm_num]
      _ = (m : ℝ) + 1 := by simp

theorem lossToGo_eq_Lt (c : St → A → ℝ) (l : ℕ) (τ : ℕ → St × A) :
    lossToGo c (m + 1) τ l = Lt c l (fun i : Fin (m + 1) => τ i) := by
  unfold lossToGo Lt
  rw [Fin.sum_univ_eq_sum_range (fun i => if l ≤ i then c (τ i).1 (τ i).2 else 0) (m + 1),
    ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega

theorem qFun_le (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1) (π : St → A → ℝ) (hπ : IsPolicy π)
    (s : St) (a : A) : qFun L P c π s a ≤ (m : ℝ) + 2 := by
  have hrow : ∑ s', P s a s' ≤ 1 := by
    by_cases hl : L.layer s + 1 < m + 1
    · rw [hP.2.2 s a hl]
    · rw [Finset.sum_eq_zero]; · norm_num
      intro s' _; by_contra hne
      have := hP.2.1 s a s' hne; have := L.layer_lt s'; omega
  have hv : ∀ s', vFun L P c π s' ≤ (m : ℝ) + 1 := by
    intro s'
    unfold vFun
    have := valueIter_le L P hP c hc π hπ (m + 1 - L.layer s') s'
    have h2 : ((m + 1 - L.layer s' : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      have : m + 1 - L.layer s' ≤ m + 1 := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  unfold qFun
  have : ∑ s', P s a s' * vFun L P c π s' ≤ (m : ℝ) + 1 := by
    calc ∑ s', P s a s' * vFun L P c π s' ≤ ∑ s', P s a s' * ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hv s') (hP.1 _ _ _)
      _ = (∑ s', P s a s') * ((m : ℝ) + 1) := by rw [Finset.sum_mul]
      _ ≤ 1 * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right hrow (by positivity)
      _ = (m : ℝ) + 1 := one_mul _
  linarith [(hc s a).2]

theorem Xsum_bounds (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams)
    (hγ : 0 < p.gamma) (k : ℕ) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (st : AlgState St A)
    (t : Fin (m + 1) → St × A) (s : St) (a : A) :
    0 ≤ Xsum L P ℓ πstar p k st t s a ∧
      Xsum L P ℓ πstar p k st t s a ≤ ((m : ℝ) + 1) / (p.gamma / 2) := by
  have hw := wst_bounds L P hP πstar hπ p k st s a
  have hL := Lt_bounds (ℓ k) hℓ (L.layer s) t
  have hq := occ_nonneg L P hP (expPolicy p.eta st.cumG) (expPolicy_isPolicy _ _) s a
  have hI : 0 ≤ (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le rfl L s)⟩ = (s, a) then
      Lt (ℓ k) (L.layer s) t else 0) ∧
      (if t ⟨L.layer s, Nat.lt_succ_of_le (lay_le rfl L s)⟩ = (s, a) then
      Lt (ℓ k) (L.layer s) t else 0) ≤ (m : ℝ) + 1 := by
    split_ifs
    · exact hL
    · constructor <;> [exact le_rfl; positivity]
  unfold Xsum
  constructor
  · exact div_nonneg (mul_nonneg hw.1 hI.1) (by linarith)
  · apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
    calc _ ≤ 1 * ((m : ℝ) + 1) := mul_le_mul hw.2 hI.2 hI.1 zero_le_one
      _ = _ := one_mul _

theorem Ysum_bounds (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams)
    (k : ℕ) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (st : AlgState St A) (s : St) (a : A) :
    0 ≤ Ysum L P ℓ πstar p k st s a ∧ Ysum L P ℓ πstar p k st s a ≤ (m : ℝ) + 2 := by
  have hw := wst_bounds L P hP πstar hπ p k st s a
  have h0 := qFun_nonneg L P hP (ℓ k) (fun s a => (hℓ s a).1) (expPolicy p.eta st.cumG)
    (expPolicy_isPolicy _ _) s a
  have h1 := qFun_le L P hP (ℓ k) hℓ (expPolicy p.eta st.cumG) (expPolicy_isPolicy _ _) s a
  unfold Ysum
  constructor
  · exact mul_nonneg hw.1 h0
  · nlinarith

theorem sum2_bound (f : St → A → ℝ) (B : ℝ) (hf : ∀ s a, f s a ≤ B) :
    ∑ s, ∑ a, f s a ≤ Fintype.card St * (Fintype.card A * B) := by
  calc ∑ s, ∑ a, f s a ≤ ∑ _s : St, ∑ _a : A, B :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => hf s a
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### the coefficients for Lemma A.8 (i) -/

noncomputable def ccF (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (ω : Tape St A K (m + 1)) (k : ℕ) (s : St) (a : A) : ℝ :=
  if k < K then occS L P πstar s * πstar s a *
    (if alg1Traj L P ℓ p ω k (L.layer s) = (s, a) ∧ p.theta ≤ alg1QLow L P ℓ p ω k s a ∧
        (alg1Unfinished L P ℓ p ω k s a : ℝ) < p.nu then
      lossToGo (ℓ k) (m + 1) (alg1Traj L P ℓ p ω k) (L.layer s) / 2 else 0) else 0

noncomputable def prF (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (ω : Tape St A K (m + 1)) (k : ℕ) (s : St) (a : A) : ℝ :=
  p.gamma + (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω k) s a / 2

noncomputable def epsF (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (lam : ℝ) (ω : Tape St A K (m + 1)) (k : ℕ) (s : St)
    (a : A) : ℝ :=
  (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ)) * lam * ccF L P ℓ πstar p ω k s a / prF L P ℓ p ω k s a

theorem cc_bounds (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams) (ω : Tape St A K (m + 1))
    (k : ℕ) (s : St) (a : A) :
    0 ≤ ccF L P ℓ πstar p ω k s a ∧ ccF L P ℓ πstar p ω k s a ≤ ((m : ℝ) + 1) / 2 := by
  unfold ccF
  split_ifs with hk hc
  · have h1 := occS_le_one L P hP πstar hπ s
    have h2 := (hπ s).1 a
    have h3 := policy_le_one πstar hπ s a
    have h4 : 0 ≤ occS L P πstar s * πstar s a := mul_nonneg h1.2 h2
    have h5 : occS L P πstar s * πstar s a ≤ 1 := by nlinarith
    have hL := Lt_bounds (ℓ k) (hℓ k hk) (L.layer s) (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i)
    rw [lossToGo_eq_Lt]
    constructor <;> nlinarith
  · simp only [mul_zero]; constructor <;> [exact le_rfl; positivity]
  · constructor <;> [exact le_rfl; positivity]

theorem pr_bounds (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1)
    (ω : Tape St A K (m + 1)) (k : ℕ) (s : St) (a : A) :
    p.gamma ≤ prF L P ℓ p ω k s a ∧
      (p.gamma + occ L P (alg1Policy L P ℓ p ω k) s a) / 2 ≤ prF L P ℓ p ω k s a ∧
      0 ≤ occ L P (alg1Policy L P ℓ p ω k) s a ∧ occ L P (alg1Policy L P ℓ p ω k) s a ≤ 1 := by
  have hq0 := occ_nonneg L P hP (alg1Policy L P ℓ p ω k) (expPolicy_isPolicy _ _) s a
  have hq1 := occ_le_one L P hP (alg1Policy L P ℓ p ω k) (expPolicy_isPolicy _ _) s a
  unfold prF
  refine ⟨?_, ?_, hq0, hq1⟩
  · nlinarith
  · nlinarith

theorem Xsum_eq (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ)
    (ℓ : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (p : AlgParams) (ω : Tape St A K (m + 1))
    (k : ℕ) (hk : k < K) (s : St) (a : A) :
    Xsum L P ℓ πstar p k (runState L P ℓ p ω k) (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) s a
      = 2 * ccF L P ℓ πstar p ω k s a /
        (occ L P (alg1Policy L P ℓ p ω k) s a + p.gamma / 2) := by
  unfold Xsum ccF wst
  rw [if_pos hk, lossToGo_eq_Lt]
  change _ = 2 * (occS L P πstar s * πstar s a *
    (if alg1Traj L P ℓ p ω k (L.layer s) = (s, a) ∧
        p.theta ≤ qLow L (confSet L p.beta (runState L P ℓ p ω k).obs)
          (expPolicy p.eta (runState L P ℓ p ω k).cumG) s a ∧
        (((Finset.range k).filter (fun k' => (runState L P ℓ p ω k).active k' s a)).card : ℝ)
          < p.nu then
      Lt (ℓ k) (L.layer s) (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) / 2 else 0)) /
    (occ L P (expPolicy p.eta (runState L P ℓ p ω k).cumG) s a + p.gamma / 2)
  congr 1
  by_cases h1 : alg1Traj L P ℓ p ω k (L.layer s) = (s, a)
  · rw [if_pos h1]
    simp only [h1, true_and]
    split_ifs <;> ring
  · simp [h1]

/-- the per-term pathwise inequality -/
theorem pathwise_term (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams) (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu)
    (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (lam : ℝ)
    (hlam : (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ)) * lam = p.gamma / (2 * ((m : ℝ) + 1)))
    (ω : Tape St A K (m + 1)) (k : ℕ) (hk : k < K) (s : St) (a : A) :
    occS L P πstar s * πstar s a *
        (alg1QHat L P ℓ p ω k s a - qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a) ≤
      (∑ κ ∈ Finset.range K,
        if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
            (runState L P ℓ p ω' κ).active k s a} then
          ccF L P ℓ πstar p ω k s a * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
            ((1 - epsF L P ℓ πstar p lam ω k s a) * prF L P ℓ p ω k s a)) else 0) +
      (Xsum L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) s a -
        Ysum L P ℓ πstar p k (runState L P ℓ p ω k) s a) := by
  obtain ⟨-, -, -, -, -, c6, c7, c8, -, -, -⟩ := Infra.run_invariants L P ℓ p hM hν ω
  set cc := ccF L P ℓ πstar p ω k s a with hcc
  set pr := prF L P ℓ p ω k s a with hpr
  set eps := epsF L P ℓ πstar p lam ω k s a with heps
  set q := occ L P (alg1Policy L P ℓ p ω k) s a with hq
  set ws := occS L P πstar s * πstar s a with hws
  have hws0 : 0 ≤ ws := mul_nonneg (occS_le_one L P hP πstar hπ s).2 ((hπ s).1 a)
  obtain ⟨hcc0, hcc1⟩ := cc_bounds L P hP ℓ hℓ πstar hπ p ω k s a
  obtain ⟨hprγ, hprq, hq0, hq1⟩ := pr_bounds L P hP ℓ p hγ0 hγ1 ω k s a
  have hprpos : 0 < pr := lt_of_lt_of_le hγ0 hprγ
  -- the estimate
  have hQ : ws * alg1QHat L P ℓ p ω k s a = cc * (alg1WHat L P ℓ p ω k s a : ℝ) := by
    unfold alg1QHat
    rw [c7 k s a hk, hcc]
    unfold ccF
    rw [if_pos hk]
    simp only [c8 k s a hk]
    ring
  have hwN : (alg1WHat L P ℓ p ω k s a : ℝ) ≤
      (((Finset.range K).filter (fun κ => (runState L P ℓ p ω κ).active k s a)).card : ℝ) := by
    exact_mod_cast w_le_count L P ℓ p ω K k s a
  have hN : cc * (((Finset.range K).filter (fun κ => (runState L P ℓ p ω κ).active k s a)).card : ℝ)
      = ∑ κ ∈ Finset.range K, if (runState L P ℓ p ω κ).active k s a then cc else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hIsum : ∑ κ ∈ Finset.range K, (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]; exact_mod_cast c6 k s a
  -- the denominators
  have hepspr : eps * pr = p.gamma / (2 * ((m : ℝ) + 1)) * cc := by
    rw [heps]; unfold epsF; rw [← hcc, ← hpr, div_mul_cancel₀ _ hprpos.ne', hlam]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hepspr' : eps * pr ≤ p.gamma / 4 := by
    rw [hepspr]
    have : p.gamma / (2 * ((m : ℝ) + 1)) * cc ≤ p.gamma / (2 * ((m : ℝ) + 1)) * (((m : ℝ) + 1) / 2) :=
      mul_le_mul_of_nonneg_left hcc1 (by positivity)
    calc _ ≤ _ := this
      _ = p.gamma / 4 := by field_simp; ring
  set D := (1 - eps) * pr with hD
  have hDge : (q + p.gamma / 2) / 2 ≤ D := by rw [hD]; nlinarith
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDge
  have hXs := Xsum_eq L P ℓ πstar p ω k hk s a
  rw [← hcc, ← hq] at hXs
  have hYs : Ysum L P ℓ πstar p k (runState L P ℓ p ω k) s a ≤ ws * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a := by
    have hw := wst_bounds L P hP πstar hπ p k (runState L P ℓ p ω k) s a
    have h0 := qFun_nonneg L P hP (ℓ k) (fun s a => (hℓ k hk s a).1) (alg1Policy L P ℓ p ω k)
      (expPolicy_isPolicy _ _) s a
    unfold Ysum
    change wst L P πstar p k (runState L P ℓ p ω k) s a * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a ≤ _
    apply mul_le_mul_of_nonneg_right _ h0
    unfold wst; rw [← hws]
    split_ifs <;> nlinarith
  -- splitting the count
  have hsplit : (∑ κ ∈ Finset.range K, if (runState L P ℓ p ω κ).active k s a then cc else 0) =
      (∑ κ ∈ Finset.range K,
        if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
            (runState L P ℓ p ω' κ).active k s a} then
          cc * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) / D) else 0) +
      ∑ κ ∈ Finset.range K, if (runState L P ℓ p ω κ).active k s a then
          cc * (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) / D else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases ha : (runState L P ℓ p ω κ).active k s a
    · rw [if_pos ha, if_pos ⟨Set.mem_univ _, ha⟩, if_pos ha]; ring
    · rw [if_neg ha, if_neg (fun h => ha h.2), if_neg ha]; ring
  have hrest : (∑ κ ∈ Finset.range K, if (runState L P ℓ p ω κ).active k s a then
          cc * (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) / D else 0) ≤ cc / D := by
    calc _ ≤ ∑ κ ∈ Finset.range K, cc / D * (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun κ _ => ?_
          have h0 : 0 ≤ cc / D * (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) :=
            mul_nonneg (div_nonneg hcc0 hDpos.le) (by split_ifs <;> norm_num)
          by_cases ha : (runState L P ℓ p ω κ).active k s a
          · rw [if_pos ha, mul_div_right_comm]
          · rw [if_neg ha]; exact h0
      _ = cc / D * ∑ κ ∈ Finset.range K, (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ cc / D * 1 := mul_le_mul_of_nonneg_left hIsum (div_nonneg hcc0 hDpos.le)
      _ = cc / D := mul_one _
  have hcD : cc / D ≤ 2 * cc / (q + p.gamma / 2) := by
    rw [show 2 * cc / (q + p.gamma / 2) = cc / ((q + p.gamma / 2) / 2) by field_simp]
    exact div_le_div_of_nonneg_left hcc0 (by positivity) hDge
  calc ws * (alg1QHat L P ℓ p ω k s a - qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a)
      = cc * (alg1WHat L P ℓ p ω k s a : ℝ) - ws * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a := by
        rw [mul_sub, hQ]
    _ ≤ cc * (((Finset.range K).filter (fun κ => (runState L P ℓ p ω κ).active k s a)).card : ℝ) -
          ws * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a := by
        have := mul_le_mul_of_nonneg_left hwN hcc0; linarith
    _ ≤ _ := by
        rw [hN, hsplit, hXs]
        linarith

theorem sum_comm4 (f : ℕ → ℕ → St → A → ℝ) (R : Finset ℕ) :
    ∑ k ∈ R, ∑ s, ∑ a, ∑ κ ∈ R, f κ k s a = ∑ κ ∈ R, ∑ k ∈ R, ∑ s, ∑ a, f κ k s a := by
  calc _ = ∑ k ∈ R, ∑ s, ∑ κ ∈ R, ∑ a, f κ k s a := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ k ∈ R, ∑ κ ∈ R, ∑ s, ∑ a, f κ k s a := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pathwise (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams) (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu)
    (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (lam : ℝ)
    (hlam : (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ)) * lam = p.gamma / (2 * ((m : ℝ) + 1)))
    (ω : Tape St A K (m + 1)) :
    bias2 L P ℓ p ω πstar ≤
      (∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
        if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
            (runState L P ℓ p ω' κ).active k s a} then
          ccF L P ℓ πstar p ω k s a * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
            ((1 - epsF L P ℓ πstar p lam ω k s a) * prF L P ℓ p ω k s a)) else 0) +
      ∑ k ∈ Finset.range K, (Xst L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) -
        Yst L P ℓ πstar p k (runState L P ℓ p ω k)) := by
  unfold bias2
  calc _ ≤ ∑ k ∈ Finset.range K, ∑ s, ∑ a, ((∑ κ ∈ Finset.range K,
        if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
            (runState L P ℓ p ω' κ).active k s a} then
          ccF L P ℓ πstar p ω k s a * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
            ((1 - epsF L P ℓ πstar p lam ω k s a) * prF L P ℓ p ω k s a)) else 0) +
      (Xsum L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) s a -
        Ysum L P ℓ πstar p k (runState L P ℓ p ω k) s a)) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
          pathwise_term L P hP ℓ hℓ πstar hπ p hM hν hγ0 hγ1 lam hlam ω k
            (Finset.mem_range.1 hk) s a
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [sum_comm4]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold Xst Yst
        simp only [← Finset.sum_sub_distrib]

end IntroDelayAMDP.A10


namespace IntroDelayAMDP.A10

open IntroDelayAMDP MeasureTheory Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {m K : ℕ}
set_option linter.unusedSectionVars false

instance tape_prob (St A : Type) [Fintype St] [Fintype A] (K H : ℕ) :
    IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance

noncomputable def ZF (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (πstar : St → A → ℝ) (p : AlgParams) (a : ℝ) (k : ℕ) (ω : Tape St A K (m + 1)) : ℝ :=
  if k < K then a * (Xst L P ℓ πstar p k (runState L P ℓ p ω k)
      (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) -
    Yst L P ℓ πstar p k (runState L P ℓ p ω k)) else 0

theorem part2 (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams) (hγ0 : 0 < p.gamma) (t : ℝ) :
    tapeMeasure St A K (m + 1) {ω | ((m : ℝ) + 1) ^ 2 * t / p.gamma <
      ∑ k ∈ Finset.range K, (Xst L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) -
        Yst L P ℓ πstar p k (runState L P ℓ p ω k))} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  set μ := tapeMeasure St A K (m + 1) with hμ
  have hT := Infra.tape_measurability (K := K) L P hP ℓ p
  have hle := hT.1
  have hmono : Monotone (tapeFilt St A K (m + 1)) := fun a b h => hT.2.1 a b h
  have hH : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set a : ℝ := p.gamma / (((m + 1 : ℕ) : ℝ)) ^ 2 with ha
  have ha0 : 0 < a := div_pos hγ0 (by positivity)
  set BX : ℝ := Fintype.card St * (Fintype.card A * (((m : ℝ) + 1) / (p.gamma / 2))) with hBX
  set BY : ℝ := Fintype.card St * (Fintype.card A * ((m : ℝ) + 2)) with hBY
  have hBX0 : 0 ≤ BX := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (by linarith)))
  have hBY0 : 0 ≤ BY := by positivity
  have hXb : ∀ k < K, ∀ st tt, 0 ≤ Xst L P ℓ πstar p k st tt ∧ Xst L P ℓ πstar p k st tt ≤ BX :=
    fun k hk st tt => ⟨Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      (Xsum_bounds L P hP ℓ πstar hπ p hγ0 k (hℓ k hk) st tt s a).1,
      sum2_bound _ _ fun s a => (Xsum_bounds L P hP ℓ πstar hπ p hγ0 k (hℓ k hk) st tt s a).2⟩
  have hYb : ∀ k < K, ∀ st, 0 ≤ Yst L P ℓ πstar p k st ∧ Yst L P ℓ πstar p k st ≤ BY :=
    fun k hk st => ⟨Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      (Ysum_bounds L P hP ℓ πstar hπ p k (hℓ k hk) st s a).1,
      sum2_bound _ _ fun s a => (Ysum_bounds L P hP ℓ πstar hπ p k (hℓ k hk) st s a).2⟩
  have hZm : ∀ k, Measurable[tapeFilt St A K (m + 1) (k + 1)] (ZF (K := K) L P ℓ πstar p a k) := by
    intro k
    by_cases hk : k < K
    · let G : AlgState St A → (Fin (m + 1) → St × A) → ℝ :=
        fun st tt => a * (Xst L P ℓ πstar p k st tt - Yst L P ℓ πstar p k st)
      have : ZF (K := K) L P ℓ πstar p a k = fun ω : Tape St A K (m + 1) =>
          G (runState L P ℓ p ω k) (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) := by
        funext ω; simp only [ZF, if_pos hk, G]
      rw [this]; exact meas_state_traj L P hP ℓ p k (m + 1) G
    · have : ZF (K := K) L P ℓ πstar p a k = fun _ : Tape St A K (m + 1) => (0 : ℝ) := by
        funext ω; simp only [ZF, if_neg hk]
      rw [this]; exact measurable_const
  have hZb : ∀ k, ∃ B, ∀ ω, |ZF (K := K) L P ℓ πstar p a k ω| ≤ B := by
    intro k
    refine ⟨a * (BX + BY), fun ω => ?_⟩
    by_cases hk : k < K
    · simp only [ZF, if_pos hk]
      rw [abs_mul, abs_of_pos ha0]
      apply mul_le_mul_of_nonneg_left _ ha0.le
      have h1 := hXb k hk (runState L P ℓ p ω k) (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i)
      have h2 := hYb k hk (runState L P ℓ p ω k)
      rw [abs_le]; constructor <;> linarith
    · simp only [ZF, if_neg hk, abs_zero]; positivity
  have hZ : ∀ k, μ[fun ω => Real.exp (ZF (K := K) L P ℓ πstar p a k ω) | tapeFilt St A K (m + 1) k]
      ≤ᵐ[μ] fun _ => 1 := by
    intro k
    by_cases hk : k < K
    · set f1 : Tape St A K (m + 1) → ℝ := fun ω : Tape St A K (m + 1) =>
        Real.exp (-(a * Yst L P ℓ πstar p k (runState L P ℓ p ω k))) with hf1
      set g : Tape St A K (m + 1) → ℝ := fun ω : Tape St A K (m + 1) =>
        Real.exp (a * Xst L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i)) with hg
      have heq : (fun ω => Real.exp (ZF (K := K) L P ℓ πstar p a k ω)) = f1 * g := by
        funext ω
        simp only [ZF, if_pos hk, Pi.mul_apply, hf1, hg]
        rw [← Real.exp_add]; ring_nf
      have hf1m' : Measurable[tapeFilt St A K (m + 1) k] f1 :=
        meas_state L P hP ℓ p k (fun st => Real.exp (-(a * Yst L P ℓ πstar p k st)))
      have hf1m : StronglyMeasurable[tapeFilt St A K (m + 1) k] f1 := hf1m'.stronglyMeasurable
      have hf1amb : Measurable f1 := hf1m'.mono (hle k) le_rfl
      have hgm : Measurable g :=
        (meas_state_traj L P hP ℓ p k (m + 1)
          (fun st tt => Real.exp (a * Xst L P ℓ πstar p k st tt))).mono (hle (k + 1)) le_rfl
      have hgb : ∀ ω, ‖g ω‖ ≤ Real.exp (a * BX) := by
        intro ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_left (hXb k hk _ _).2 ha0.le
      have hf1b : ∀ ω, ‖f1 ω‖ ≤ 1 := by
        intro ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.2
        have := mul_nonneg ha0.le (hYb k hk (runState L P ℓ p ω k)).1
        linarith
      have hg_int : Integrable g μ :=
        Integrable.of_bound (C := Real.exp (a * BX)) hgm.aestronglyMeasurable
          (Filter.Eventually.of_forall hgb)
      have hprod_int : Integrable (f1 * g) μ := by
        refine Integrable.of_bound (C := 1 * Real.exp (a * BX))
          (hf1amb.mul hgm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hf1b ω) (hgb ω) (norm_nonneg _) zero_le_one
      have h1 := condExp_mul_of_stronglyMeasurable_left hf1m hprod_int hg_int
      have h2 : μ[g | tapeFilt St A K (m + 1) k] =ᵐ[μ] fun ω =>
          ∑ tt, trajProb L P (alg1Policy L P ℓ p ω k) tt *
            Real.exp (a * Xst L P ℓ πstar p k (runState L P ℓ p ω k) tt) :=
        Infra.traj_condExp L P hP ℓ p k hk m (Nat.lt_succ_self m)
          (fun ω tt => Real.exp (a * Xst L P ℓ πstar p k (runState L P ℓ p ω k) tt))
          (fun tt => meas_state L P hP ℓ p k (fun st => Real.exp (a * Xst L P ℓ πstar p k st tt)))
          ⟨Real.exp (a * BX), fun ω tt => by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hXb k hk _ _).2 ha0.le)⟩
      rw [heq]
      filter_upwards [h1, h2] with ω hω1 hω2
      rw [hω1, Pi.mul_apply, hω2]
      have hix : ∑ tt, trajProb L P (alg1Policy L P ℓ p ω k) tt *
            Real.exp (a * Xst L P ℓ πstar p k (runState L P ℓ p ω k) tt) ≤
          1 + a * Yst L P ℓ πstar p k (runState L P ℓ p ω k) :=
        ix_traj m rfl L P hP (expPolicy p.eta (runState L P ℓ p ω k).cumG)
          (expPolicy_isPolicy _ _) (ℓ k) (hℓ k hk) (wst L P πstar p k (runState L P ℓ p ω k))
          (fun s a => wst_bounds L P hP πstar hπ p k _ s a) p.gamma hγ0
      set y := a * Yst L P ℓ πstar p k (runState L P ℓ p ω k)
      have hf1pos : 0 ≤ f1 ω := (Real.exp_pos _).le
      calc f1 ω * _ ≤ f1 ω * (1 + y) := mul_le_mul_of_nonneg_left hix hf1pos
        _ ≤ Real.exp (-y) * Real.exp y :=
            mul_le_mul_of_nonneg_left (by have := Real.add_one_le_exp y; linarith) hf1pos
        _ = 1 := by rw [← Real.exp_add]; simp
    · have : (fun ω => Real.exp (ZF (K := K) L P ℓ πstar p a k ω)) = fun _ => (1 : ℝ) := by
        funext ω; simp only [ZF, if_neg hk, Real.exp_zero]
      rw [this, condExp_const (hle k)]
  have hint := exp_tower μ (tapeFilt St A K (m + 1)) hle hmono (ZF (K := K) L P ℓ πstar p a) hZm hZb hZ K
  have hYm : Measurable (fun ω => ∑ k ∈ Finset.range K, ZF (K := K) L P ℓ πstar p a k ω) :=
    Finset.measurable_sum _ fun k _ => (hZm k).mono (hle (k + 1)) le_rfl
  choose B hB using hZb
  have hYbd : ∃ B', ∀ ω, |∑ k ∈ Finset.range K, ZF (K := K) L P ℓ πstar p a k ω| ≤ B' :=
    ⟨∑ k ∈ Finset.range K, B k, fun ω =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hB k ω)⟩
  have hmk := markov_exp μ _ hYm hYbd hint t
  refine le_trans (measure_mono ?_) hmk
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hsum : ∑ k ∈ Finset.range K, ZF (K := K) L P ℓ πstar p a k ω =
      a * ∑ k ∈ Finset.range K, (Xst L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) -
        Yst L P ℓ πstar p k (runState L P ℓ p ω k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by simp only [ZF, if_pos (Finset.mem_range.1 hk)]
  rw [hsum]
  calc t = a * (((m : ℝ) + 1) ^ 2 * t / p.gamma) := by
        rw [ha]; push_cast; field_simp
    _ < _ := mul_lt_mul_of_pos_left hω ha0

/-! ### measurability and bounds of the A.8 coefficients -/

theorem cc_meas (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (p : AlgParams) (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K (m + 1) (k + 1)] (fun ω : Tape St A K (m + 1) => ccF L P ℓ πstar p ω k s a) := by
  by_cases hk : k < K
  · let G : AlgState St A → (Fin (m + 1) → St × A) → ℝ :=
        fun (st : AlgState St A) (tt : Fin (m + 1) → St × A) => occS L P πstar s * πstar s a *
          (if tt ⟨L.layer s, Nat.lt_succ_of_le (lay_le rfl L s)⟩ = (s, a) ∧
              p.theta ≤ qLow L (confSet L p.beta st.obs) (expPolicy p.eta st.cumG) s a ∧
              (((Finset.range k).filter (fun k' => st.active k' s a)).card : ℝ) < p.nu then
            Lt (ℓ k) (L.layer s) tt / 2 else 0)
    have : (fun ω : Tape St A K (m + 1) => ccF L P ℓ πstar p ω k s a) = fun ω : Tape St A K (m + 1) =>
          G (runState L P ℓ p ω k) (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) := by
      funext ω
      unfold ccF
      rw [if_pos hk, lossToGo_eq_Lt]
      rfl
    rw [this]; exact meas_state_traj L P hP ℓ p k (m + 1) G
  · have : (fun ω : Tape St A K (m + 1) => ccF L P ℓ πstar p ω k s a) = fun _ : Tape St A K (m + 1) => (0 : ℝ) := by
      funext ω; unfold ccF; rw [if_neg hk]
    rw [this]; exact measurable_const

theorem eps_meas (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (p : AlgParams) (lam : ℝ) (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K (m + 1) (k + 1)] (fun ω : Tape St A K (m + 1) => epsF L P ℓ πstar p lam ω k s a) := by
  have hT := Infra.tape_measurability (K := K) L P hP ℓ p
  have hpr : Measurable[tapeFilt St A K (m + 1) (k + 1)] (fun ω : Tape St A K (m + 1) => prF L P ℓ p ω k s a) :=
    (meas_state L P hP ℓ p k (fun st => p.gamma + (1 - p.gamma) *
      occ L P (expPolicy p.eta st.cumG) s a / 2)).mono (hT.2.1 k (k + 1) (Nat.le_succ k)) le_rfl
  exact (measurable_const.mul (cc_meas L P hP ℓ πstar p k s a)).div hpr

theorem eps_bounds (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (p : AlgParams)
    (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (lam : ℝ)
    (hlam : (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ)) * lam = p.gamma / (2 * ((m : ℝ) + 1)))
    (ω : Tape St A K (m + 1)) (k : ℕ) (s : St) (a : A) :
    0 ≤ epsF L P ℓ πstar p lam ω k s a ∧ epsF L P ℓ πstar p lam ω k s a ≤ 1 / 2 := by
  obtain ⟨hcc0, hcc1⟩ := cc_bounds L P hP ℓ hℓ πstar hπ p ω k s a
  obtain ⟨hprγ, -, -, -⟩ := pr_bounds L P hP ℓ p hγ0 hγ1 ω k s a
  have hprpos : 0 < prF L P ℓ p ω k s a := lt_of_lt_of_le hγ0 hprγ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold epsF
  rw [hlam]
  have hnum0 : 0 ≤ p.gamma / (2 * ((m : ℝ) + 1)) * ccF L P ℓ πstar p ω k s a :=
    mul_nonneg (div_nonneg hγ0.le (by positivity)) hcc0
  have hnum1 : p.gamma / (2 * ((m : ℝ) + 1)) * ccF L P ℓ πstar p ω k s a ≤ p.gamma / 4 := by
    calc _ ≤ p.gamma / (2 * ((m : ℝ) + 1)) * (((m : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left hcc1 (div_nonneg hγ0.le (by positivity))
      _ = p.gamma / 4 := by field_simp; ring
  refine ⟨div_nonneg hnum0 hprpos.le, ?_⟩
  rw [div_le_iff₀ hprpos]; linarith

theorem eps_pr_eq (L : LayeredSpace St (m + 1)) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (πstar : St → A → ℝ) (p : AlgParams)
    (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (lam : ℝ) (ω : Tape St A K (m + 1)) (k : ℕ) (s : St)
    (a : A) :
    (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ)) * lam * ccF L P ℓ πstar p ω k s a ≤
      epsF L P ℓ πstar p lam ω k s a * prF L P ℓ p ω k s a := by
  obtain ⟨hprγ, -, -, -⟩ := pr_bounds L P hP ℓ p hγ0 hγ1 ω k s a
  have hprpos : 0 < prF L P ℓ p ω k s a := lt_of_lt_of_le hγ0 hprγ
  unfold epsF
  rw [div_mul_cancel₀ _ hprpos.ne']

theorem final_arith (T ι ν η h : ℝ) (hT0 : 0 ≤ T) (hTι : T ≤ ι) (hν : 1 ≤ ν) (hη : 0 < η)
    (hh : 1 ≤ h) :
    T / (η * h ^ 2 / (2 * h * (1 + (ν + 1) * h))) + h ^ 2 * T / (η * h ^ 2) ≤ 7 * ν * ι / η := by
  have hh0 : 0 < h := by linarith
  have e1 : T / (η * h ^ 2 / (2 * h * (1 + (ν + 1) * h))) = T * (2 * (1 + (ν + 1) * h)) / (η * h) := by
    field_simp
  have e2 : h ^ 2 * T / (η * h ^ 2) = T / η := by field_simp
  rw [e1, e2]
  have h1 : T * (2 * (1 + (ν + 1) * h)) / (η * h) ≤ T * (2 * ν + 4) / η := by
    rw [div_le_div_iff₀ (by positivity) hη]
    have : 2 * (1 + (ν + 1) * h) ≤ (2 * ν + 4) * h := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hT0 hη.le)
    nlinarith
  have h3 : T * (2 * ν + 4) / η + T / η ≤ 7 * ν * ι / η := by
    rw [← add_div, div_le_div_iff_of_pos_right hη]
    nlinarith
  linarith

end IntroDelayAMDP.A10


open IntroDelayAMDP IntroDelayAMDP.A10 MeasureTheory Classical

theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ),
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ πstar : St → A → ℝ, IsPolicy πstar →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H {ω | c * p.nu * p.iota / p.eta < bias2 L P ℓ p ω πstar} ≤
        ENNReal.ofReal (δ / 16) := by
  obtain ⟨C₁, hC₁⟩ := IntroDelayAMDP.Aux.A9.attempt_conc
  refine ⟨max C₁ 100, fun C hC => ⟨7, by norm_num, ?_⟩⟩
  intro St A _ _ _ _ H K L P hP ℓ hℓ δ hδ hδ1 hK πstar hπ
  have hH : 0 < H := lt_of_le_of_lt (Nat.zero_le _) (L.layer_lt L.s0)
  obtain ⟨m, rfl⟩ : ∃ m, H = m + 1 := ⟨H - 1, by omega⟩
  have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 ⟨L.s0⟩
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  intro p
  have hpar : 0 < p.eta ∧ 0 < p.gamma ∧ p.gamma ≤ 1 ∧ 1 ≤ p.nu ∧ 1 ≤ p.iota ∧
      Real.log (32 / δ) ≤ p.iota ∧ p.gamma = p.eta * ((m + 1 : ℕ) : ℝ) ^ 2 ∧ 1 ≤ p.M :=
    params C (le_trans (le_max_right _ _) hC) _ _ (m + 1) K hS hA (by omega) hK δ hδ hδ1
  obtain ⟨hη, hγ0, hγ1, hν1, hι1, hlog, hγη, hM⟩ := hpar
  have hν0 : 0 ≤ p.nu := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set lam : ℝ := p.gamma / (2 * ((m : ℝ) + 1) * (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ))) with hlamdef
  have hden : 0 < 1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ) := by positivity
  have hlam0 : 0 < lam := div_pos hγ0 (by positivity)
  have hlam : (1 + (p.nu + 1) * ((m + 1 : ℕ) : ℝ)) * lam = p.gamma / (2 * ((m : ℝ) + 1)) := by
    rw [hlamdef]; field_simp
  set T := Real.log (32 / δ) with hT
  have hT0 : 0 ≤ T := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  -- Part 1: Lemma A.8 (i)
  have hconc := hC₁ C (le_trans (le_max_left _ _) hC) St A (m + 1) K L P hP ℓ hℓ δ hδ hδ1 hK
  have h1 := (hconc (fun _ _ _ => Set.univ) (fun _ _ _ => MeasurableSet.univ)
      (fun k s a ω => epsF L P ℓ πstar p lam ω k s a)
      (fun k s a => eps_meas L P hP ℓ πstar p lam k s a)
      (fun k s a ω => eps_bounds L P hP ℓ hℓ πstar hπ p hγ0 hγ1 lam hlam ω k s a)
      (fun k s a _ ω => ccF L P ℓ πstar p ω k s a)
      (fun k s a κ hkκ => (cc_meas L P hP ℓ πstar p k s a).mono
        ((Infra.tape_measurability (K := K) L P hP ℓ p).2.1 (k + 1) κ hkκ) le_rfl)
      (fun k s a _ ω => (cc_bounds L P hP ℓ hℓ πstar hπ p ω k s a).1)
      lam (δ / 32) hlam0 (by positivity) (by linarith)).1
      (fun k s a κ ω _ _ => eps_pr_eq L P hP ℓ πstar p hγ0 hγ1 lam ω k s a)
  have h1' : tapeMeasure St A K (m + 1) {ω | T / lam <
      ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
        if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
            (runState L P ℓ p ω' κ).active k s a} then
          ccF L P ℓ πstar p ω k s a * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
            ((1 - epsF L P ℓ πstar p lam ω k s a) * prF L P ℓ p ω k s a)) else 0} ≤
      ENNReal.ofReal (δ / 32) := by
    rw [hT, show (32 : ℝ) / δ = 1 / (δ / 32) by rw [one_div_div]]
    convert h1 <;> rfl
  -- Part 2: implicit exploration
  have h2 := part2 L P hP ℓ hℓ πstar hπ p hγ0 T
  have hexp : Real.exp (-T) = δ / 32 := by
    rw [hT, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [hexp] at h2
  -- the deterministic comparison
  have hkey : T / lam + ((m : ℝ) + 1) ^ 2 * T / p.gamma ≤ 7 * p.nu * p.iota / p.eta := by
    have hγ' : p.gamma = p.eta * ((m : ℝ) + 1) ^ 2 := by rw [hγη]; push_cast; ring
    have hlam' : lam = p.eta * ((m : ℝ) + 1) ^ 2 /
        (2 * ((m : ℝ) + 1) * (1 + (p.nu + 1) * ((m : ℝ) + 1))) := by
      rw [hlamdef, hγ']; push_cast; ring
    rw [hlam', hγ']
    exact final_arith T p.iota p.nu p.eta ((m : ℝ) + 1) hT0 hlog hν1 hη (by linarith)
  calc tapeMeasure St A K (m + 1) {ω | 7 * p.nu * p.iota / p.eta < bias2 L P ℓ p ω πstar}
      ≤ tapeMeasure St A K (m + 1) ({ω | T / lam <
      ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
        if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
            (runState L P ℓ p ω' κ).active k s a} then
          ccF L P ℓ πstar p ω k s a * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
            ((1 - epsF L P ℓ πstar p lam ω k s a) * prF L P ℓ p ω k s a)) else 0} ∪
        {ω | ((m : ℝ) + 1) ^ 2 * T / p.gamma <
      ∑ k ∈ Finset.range K, (Xst L P ℓ πstar p k (runState L P ℓ p ω k)
          (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) -
        Yst L P ℓ πstar p k (runState L P ℓ p ω k))}) := by
        apply measure_mono
        intro ω hω
        have hω' : 7 * p.nu * p.iota / p.eta < bias2 L P ℓ p ω πstar := hω
        by_contra hno
        have hA : ¬ (T / lam <
          ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
            if ω ∈ {ω' | ω' ∈ (Set.univ : Set (Tape St A K (m + 1))) ∧
                (runState L P ℓ p ω' κ).active k s a} then
              ccF L P ℓ πstar p ω k s a * (1 - (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
                ((1 - epsF L P ℓ πstar p lam ω k s a) * prF L P ℓ p ω k s a)) else 0) :=
          fun h => hno (Or.inl h)
        have hB : ¬ (((m : ℝ) + 1) ^ 2 * T / p.gamma <
          ∑ k ∈ Finset.range K, (Xst L P ℓ πstar p k (runState L P ℓ p ω k)
              (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) -
            Yst L P ℓ πstar p k (runState L P ℓ p ω k))) := fun h => hno (Or.inr h)
        have hpw := pathwise L P hP ℓ hℓ πstar hπ p hM hν0 hγ0 hγ1 lam hlam ω
        linarith [not_lt.1 hA, not_lt.1 hB]
    _ ≤ ENNReal.ofReal (δ / 32) + ENNReal.ofReal (δ / 32) :=
        (measure_union_le _ _).trans (add_le_add h1' h2)
    _ = ENNReal.ofReal (δ / 16) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
