-- Prove2me | solution 1 for ProgCorrMFG.Approx.eq_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:42:56.209676+00:00
-- url     : https://prove2.me/submissions/caac0670-cda4-48b6-affc-b5a9b5a706cb

import Mathlib
import Definitions.hex_76.hex_19.Def_ProgCorrMFG_Approx_Model
import Definitions.hex_5a.hex_7d.Def_ProgCorrMFG_Approx_NPlayer
import Definitions.hex_8d.hex_09.Def_ProgCorrMFG_Approx_MFG
import Definitions.hex_54.hex_11.Def_ProgCorrMFG_Approx_FrozenFlow
import Theorems.hex_f4.hex_73.Thm_ProgCorrMFG_Approx_eq_4_3
import Theorems.hex_df.hex_f7.Thm_ProgCorrMFG_Approx_remark_6_3
import Theorems.hex_15.hex_c3.Thm_ProgCorrMFG_Approx_Cpl_frozen_flow_cost_gap
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- ===== Solutions/Cpl/Gen.lean =====

/-! Generic finite-horizon recursions `p (t+1) = step t θ p` and resampling lemmas for
product measures. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory Filter Topology

section Gen

variable {T : ℕ} {Θ Y : Type}

theorem genPath_succ_of_ne (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ)
    (k : ℕ) (j : Fin (T + 1)) (hj : j.1 ≠ k + 1) :
    genPath x₀ step θ (k + 1) j = genPath x₀ step θ k j := by
  simp only [genPath]
  split_ifs with h
  · rw [Function.update_of_ne]
    exact fun h' => hj (by rw [h'])
  · rfl

theorem genPath_stable (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ)
    (j : Fin (T + 1)) : ∀ d, genPath x₀ step θ (j.1 + d) j = genPath x₀ step θ j.1 j := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, genPath_succ_of_ne _ _ _ _ _ (by omega), ih]

theorem genPath_le (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ)
    (j : Fin (T + 1)) (k : ℕ) (hk : j.1 ≤ k) :
    genPath x₀ step θ k j = genPath x₀ step θ j.1 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact genPath_stable x₀ step θ j d

theorem gen_zero (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y) (θ : Θ) :
    gen x₀ step θ 0 = x₀ θ := by
  unfold gen
  rw [genPath_le x₀ step θ 0 T (by simp)]
  rfl

theorem gen_succ (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (hstep : NonAntStep step) (θ : Θ) (t : Fin T) :
    gen x₀ step θ t.succ = step t θ (gen x₀ step θ) := by
  unfold gen
  rw [genPath_le x₀ step θ t.succ T (by simp)]
  have : (t.succ : Fin (T + 1)).1 = t.1 + 1 := rfl
  rw [this]
  simp only [genPath, t.2, dite_true]
  have e : (⟨t.1 + 1, by omega⟩ : Fin (T + 1)) = t.succ := rfl
  rw [e, Function.update_self]
  apply hstep
  intro s hs
  have hs' : s.1 ≤ t.1 := hs
  rw [genPath_le x₀ step θ s t.1 hs', genPath_le x₀ step θ s T (by omega)]

theorem gen_unique (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (hstep : NonAntStep step) (θ : Θ) (s : Fin (T + 1) → Y) (h0 : s 0 = x₀ θ)
    (hs : ∀ t : Fin T, s t.succ = step t θ s) : s = gen x₀ step θ := by
  have key : ∀ n, ∀ j : Fin (T + 1), j.1 ≤ n → s j = gen x₀ step θ j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [h0, gen_zero]
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge j.1 (n + 1) with h | h
      · exact ih j (by omega)
      · have hjT : n < T := by have := j.2; omega
        have ej : j = (⟨n, hjT⟩ : Fin T).succ := Fin.ext (by simp; omega)
        rw [ej, hs, gen_succ x₀ step hstep]
        apply hstep
        intro s' hs'
        exact ih s' hs'
  funext j
  exact key j.1 j le_rfl

/-- Two recursions whose steps agree before time `t` (for every path) and with the same initial
value agree up to time `t`. -/
theorem gen_congr_le (x₀ x₀' : Θ → Y) (step step' : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (θ θ' : Θ) (k : ℕ) (h0 : x₀ θ = x₀' θ')
    (hs : ∀ s : Fin T, s.1 < k → ∀ p, step s θ p = step' s θ' p) :
    ∀ j : Fin (T + 1), j.1 ≤ k → gen x₀ step θ j = gen x₀' step' θ' j := by
  have key : ∀ n, n ≤ k → ∀ j : Fin (T + 1), genPath x₀ step θ n j = genPath x₀' step' θ' n j := by
    intro n
    induction n with
    | zero => intro _ j; simp [genPath, h0]
    | succ n ih =>
      intro hn j
      simp only [genPath]
      split_ifs with h
      · have e : genPath x₀ step θ n = genPath x₀' step' θ' n := funext (ih (by omega))
        rw [e, hs ⟨n, h⟩ (by simp; omega)]
      · exact ih (by omega) j
  intro j hj
  unfold gen
  rw [genPath_le x₀ step θ j T (by omega), genPath_le x₀' step' θ' j T (by omega)]
  exact key j.1 hj j

variable [MeasurableSpace Θ] [MeasurableSpace Y]

theorem measurable_gen (x₀ : Θ → Y) (step : Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (hx₀ : Measurable x₀)
    (hstep : ∀ t, Measurable (fun q : Θ × (Fin (T + 1) → Y) => step t q.1 q.2)) :
    Measurable (gen x₀ step) := by
  have : ∀ k, Measurable (fun θ => genPath x₀ step θ k) := by
    intro k
    induction k with
    | zero => exact measurable_pi_lambda _ (fun _ => hx₀)
    | succ k ih =>
      by_cases hk : k < T
      · simp only [genPath, hk, dite_true]
        apply measurable_pi_lambda
        intro j
        by_cases hj : j = ⟨k + 1, by omega⟩
        · rw [hj]
          simp only [Function.update_self]
          exact (hstep ⟨k, hk⟩).comp (measurable_id.prodMk ih)
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply _).comp ih
      · simp only [genPath, hk, dite_false]
        exact ih
  exact this T

end Gen

section Resample

variable {δ : Type} [Fintype δ] [DecidableEq δ] {E : δ → Type} [∀ i, MeasurableSpace (E i)]

/-- Resampling one coordinate of a product of probability measures does not change integrals. -/
theorem lintegral_pi_resample (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (H : (∀ i, E i) → ENNReal) (hH : Measurable H) (i : δ) :
    ∫⁻ x, H x ∂(Measure.pi μ) =
      ∫⁻ x, ∫⁻ y, H (Function.update x i y) ∂(μ i) ∂(Measure.pi μ) := by
  classical
  have hne : ∀ j, Nonempty (E j) := fun j => by
    have : (μ j) Set.univ ≠ 0 := by simp
    obtain ⟨y, -⟩ := nonempty_of_measure_ne_zero this
    exact ⟨y⟩
  obtain ⟨x₀⟩ : Nonempty (∀ i, E i) := ⟨fun j => (hne j).some⟩
  have hH' : Measurable (fun x => ∫⁻ y, H (Function.update x i y) ∂(μ i)) :=
    Measurable.lintegral_prod_right (hH.comp (measurable_update' (a := i)))
  rw [lintegral_eq_lmarginal_univ x₀, lintegral_eq_lmarginal_univ x₀]
  have hu : (Finset.univ : Finset δ) = insert i (Finset.univ.erase i) := by simp
  rw [hu, lmarginal_insert' _ hH (Finset.notMem_erase i _),
    lmarginal_insert' _ hH' (Finset.notMem_erase i _)]
  congr 1
  funext x
  simp only [Function.update_idem]
  rw [lintegral_const, measure_univ, mul_one]

/-- Resampling coordinate `j` of coordinate `t` of a doubly indexed product. -/
theorem lintegral_pi_pi_resample {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (H : (τ → κ → Z) → ENNReal) (hH : Measurable H) (t : τ) (j : κ) :
    ∫⁻ x, H x ∂(Measure.pi fun _ : τ => Measure.pi fun _ : κ => ν) =
      ∫⁻ x, ∫⁻ z, H (Function.update x t (Function.update (x t) j z)) ∂ν
        ∂(Measure.pi fun _ : τ => Measure.pi fun _ : κ => ν) := by
  rw [lintegral_pi_resample (fun _ : τ => Measure.pi fun _ : κ => ν) H hH t]
  have hG : Measurable (fun x : τ → κ → Z =>
      ∫⁻ z, H (Function.update x t (Function.update (x t) j z)) ∂ν) := by
    apply Measurable.lintegral_prod_right
    apply hH.comp
    have h1 : Measurable (fun q : (τ → κ → Z) × Z => Function.update (q.1 t) j q.2) :=
      (measurable_update' (a := j)).comp (f := fun q : (τ → κ → Z) × Z => (q.1 t, q.2))
        (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd)
    exact (measurable_update' (a := t)).comp (measurable_fst.prodMk h1)
  rw [lintegral_pi_resample (fun _ : τ => Measure.pi fun _ : κ => ν) _ hG t]
  congr 1
  funext x
  -- inner: ∫ v, H(update x t v) = ∫ v ∫ z H(update x t (update v j z))
  have hHv : Measurable (fun v : κ → Z => H (Function.update x t v)) :=
    hH.comp (measurable_update x)
  rw [lintegral_pi_resample (fun _ : κ => ν) _ hHv j]
  simp only [Function.update_self, Function.update_idem]

end Resample

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Basic.lean =====

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

theorem distTV_nonneg {X : Type} [Fintype X] (μ μ' : Meas X) : 0 ≤ distTV μ μ' := by
  unfold distTV
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem distTV_le_one {X : Type} [Fintype X] (μ μ' : Meas X) : distTV μ μ' ≤ 1 := by
  show (1 / 2 : ℝ) * ∑ x, |μ.1 x - μ'.1 x| ≤ 1
  have h1 : ∑ x, μ.1 x = 1 := μ.2.2
  have h2 : ∑ x, μ'.1 x = 1 := μ'.2.2
  have hle : ∑ x, |μ.1 x - μ'.1 x| ≤ ∑ x, (μ.1 x + μ'.1 x) := by
    apply Finset.sum_le_sum
    intro x _
    have a : 0 ≤ μ.1 x := μ.2.1 x
    have b : 0 ≤ μ'.1 x := μ'.2.1 x
    rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, h1, h2] at hle
  linarith

theorem distTV_self {X : Type} [Fintype X] (μ : Meas X) : distTV μ μ = 0 := by
  simp [distTV]

theorem distTV_comm {X : Type} [Fintype X] (μ μ' : Meas X) : distTV μ μ' = distTV μ' μ := by
  unfold distTV
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem distTV_triangle {X : Type} [Fintype X] (a b c : Meas X) :
    distTV a c ≤ distTV a b + distTV b c := by
  unfold distTV
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  exact abs_sub_le _ _ _

theorem A3_bound {T : ℕ} {X G : Type} [Fintype X] [Nonempty X] [Fintype G] [MeasurableSpace X]
    [MeasurableSpace G] (M : Model T X G) (hA3 : M.A3) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t x m g, |M.f t x m g| ≤ B) ∧ ∀ x m, |M.F x m| ≤ B := by
  classical
  obtain ⟨L, hf, hF⟩ := hA3
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let c : Meas X := ⟨Pi.single x₀ 1, single_mem_stdSimplex ℝ x₀⟩
  let K : ℝ := (∑ q : Fin T × X × G, |M.f q.1 q.2.1 c q.2.2|) + ∑ x, |M.F x c|
  have hK1 : ∀ t x g, |M.f t x c g| ≤ K := by
    intro t x g
    have := Finset.single_le_sum (f := fun q : Fin T × X × G => |M.f q.1 q.2.1 c q.2.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (t, x, g))
    have h2 : 0 ≤ ∑ x, |M.F x c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [K]; linarith
  have hK2 : ∀ x, |M.F x c| ≤ K := by
    intro x
    have := Finset.single_le_sum (f := fun x => |M.F x c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    have h2 : 0 ≤ ∑ q : Fin T × X × G, |M.f q.1 q.2.1 c q.2.2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [K]; linarith
  have hLd : ∀ m, L * distTV m c ≤ |L| := by
    intro m
    have h0 := distTV_nonneg m c
    have h1 := distTV_le_one m c
    calc L * distTV m c ≤ |L| * distTV m c :=
          mul_le_mul_of_nonneg_right (le_abs_self L) h0
      _ ≤ |L| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg L)
      _ = |L| := mul_one _
  refine ⟨K + |L|, ?_, ?_, ?_⟩
  · have := hK2 x₀
    have := abs_nonneg (M.F x₀ c)
    have := abs_nonneg L
    linarith
  · intro t x m g
    have h1 := hf t x g m c
    have h2 := abs_sub_abs_le_abs_sub (M.f t x m g) (M.f t x c g)
    have := hK1 t x g
    have := hLd m
    linarith
  · intro x m
    have h1 := hF x m c
    have h2 := abs_sub_abs_le_abs_sub (M.F x m) (M.F x c)
    have := hK2 x
    have := hLd m
    linarith

/-- (A3) with a nonnegative constant. -/
theorem A3_nonneg {T : ℕ} {X G : Type} [Fintype X] [MeasurableSpace X] [MeasurableSpace G]
    (M : Model T X G) (hA3 : M.A3) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ (t : Fin T) (x : X) (g : G) (m m' : Meas X),
      |M.f t x m g - M.f t x m' g| ≤ L * distTV m m') ∧
    ∀ (x : X) (m m' : Meas X), |M.F x m - M.F x m'| ≤ L * distTV m m' := by
  obtain ⟨L, hf, hF⟩ := hA3
  refine ⟨|L|, abs_nonneg L, fun t x g m m' => (hf t x g m m').trans ?_,
    fun x m m' => (hF x m m').trans ?_⟩ <;>
  exact mul_le_mul_of_nonneg_right (le_abs_self L) (distTV_nonneg _ _)

theorem finite_empMeas (X : Type) [Fintype X] (n : ℕ) (hn : 1 ≤ n) : Finite (EmpMeas X n) := by
  classical
  have hle : ∀ (m : EmpMeas X n) (y : X), m.1.1 y ≤ 1 := by
    intro m y
    have h1 : ∑ x, m.1.1 x = 1 := m.1.2.2
    have := Finset.single_le_sum (f := fun x => m.1.1 x) (fun x _ => m.1.2.1 x) (Finset.mem_univ y)
    simpa [h1] using this
  let f : EmpMeas X n → (X → Fin (n + 1)) := fun m y =>
    ⟨⌊m.1.1 y * n⌋₊, by
      have h1 : m.1.1 y * n ≤ n := by
        have := hle m y
        have hn' : (0 : ℝ) ≤ n := by positivity
        nlinarith
      have : ⌊m.1.1 y * n⌋₊ ≤ n := Nat.floor_le_of_le h1
      omega⟩
  refine Finite.of_injective f ?_
  intro m m' hmm
  apply Subtype.ext; apply Subtype.ext
  funext y
  have h := congrFun hmm y
  simp only [f, Fin.mk.injEq] at h
  obtain ⟨k, hk⟩ := m.2
  obtain ⟨k', hk'⟩ := m'.2
  have e1 : m.1.1 y * n = k y := hk y
  have e2 : m'.1.1 y * n = k' y := hk' y
  rw [e1, e2, Nat.floor_natCast, Nat.floor_natCast] at h
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : m.1.1 y * n = m'.1.1 y * n := by rw [e1, e2, h]
  exact mul_right_cancel₀ hn0 this

section Emp

variable {X : Type} [Fintype X] [DecidableEq X]

theorem empOthers_apply {N : ℕ} (hN : 2 ≤ N) (x : Fin N → X) (j : Fin N) (y : X) :
    ((empOthers x j).1 : X → ℝ) y =
      (∑ k ∈ Finset.univ.erase j, if x k = y then (1 : ℝ) else 0) / ((N - 1 : ℕ) : ℝ) := by
  simp only [empOthers, hN, ↓reduceDIte]
  rfl

/-- Changing the states of some of the other players moves the empirical measure by at most
the fraction of changed players. -/
theorem distTV_empOthers_le {N : ℕ} (hN : 2 ≤ N) (x x' : Fin N → X) (j : Fin N) :
    distTV (empOthers x j).1 (empOthers x' j).1 ≤
      (∑ k ∈ Finset.univ.erase j, if x k = x' k then (0 : ℝ) else 1) / ((N - 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  unfold distTV
  simp only [empOthers_apply hN]
  have key : ∀ y, |(∑ k ∈ Finset.univ.erase j, if x k = y then (1 : ℝ) else 0) /
      ((N - 1 : ℕ) : ℝ) - (∑ k ∈ Finset.univ.erase j, if x' k = y then (1 : ℝ) else 0) /
      ((N - 1 : ℕ) : ℝ)| ≤ (∑ k ∈ Finset.univ.erase j,
        |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)|) /
          ((N - 1 : ℕ) : ℝ) := by
    intro y
    rw [← sub_div, abs_div, abs_of_pos hpos, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le
  calc (1 / 2 : ℝ) * ∑ y, |_ - _| ≤ (1 / 2 : ℝ) * ∑ y, (∑ k ∈ Finset.univ.erase j,
        |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)|) /
          ((N - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => key y) (by norm_num)
    _ = (∑ k ∈ Finset.univ.erase j, (1 / 2 : ℝ) * ∑ y,
        |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)|) /
          ((N - 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm, ← Finset.mul_sum]
        ring
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : x k = x' k
        · simp [h]
        · rw [if_neg h]
          have : ∑ y, |(if x k = y then (1 : ℝ) else 0) - (if x' k = y then (1 : ℝ) else 0)| =
              2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x k)),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ (x' k)⟩)]
            rw [Finset.sum_eq_zero]
            · simp [h, Ne.symm h]; norm_num
            · intro y hy
              simp only [Finset.mem_erase] at hy
              simp [Ne.symm hy.1, Ne.symm hy.2.1]
          rw [this]; norm_num

end Emp

/-- The modulus `ω` of (A2): `ω(d) ≤ ω(η) + d/η`. -/
theorem omega_le {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Set.Ici 0))
    (hb : ∀ s, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) {η d : ℝ} (hη : 0 < η) (hd : 0 ≤ d) :
    ω d ≤ ω η + d / η := by
  rcases le_or_gt d η with h | h
  · have := hmono (Set.mem_Ici.mpr hd) (Set.mem_Ici.mpr hη.le) h
    have : 0 ≤ d / η := div_nonneg hd hη.le
    linarith
  · have h1 := (hb d hd).2
    have h2 := (hb η hη.le).1
    have : 1 ≤ d / η := by rw [le_div_iff₀ hη]; linarith
    linarith

/-- Given `c n → 0`, there is a choice of `η n > 0` with `ω(η n) + c n / η n → 0`. -/
theorem omega_choice {ω : ℝ → ℝ}
    (hlim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc : Tendsto c atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto (fun n => ω (η n) + c n / η n) atTop (𝓝 0) := by
  refine ⟨fun n => Real.sqrt (c n) + 1 / ((n : ℝ) + 1), fun n => by positivity, ?_⟩
  have hs : Tendsto (fun n => Real.sqrt (c n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hc
    rw [Real.sqrt_zero] at this
    exact this
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hη : Tendsto (fun n : ℕ => Real.sqrt (c n) + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hs.add h1, Eventually.of_forall fun n => ?_⟩
    simp only [Set.mem_Ioi]
    positivity
  have hω := hlim.comp hη
  have hq : Tendsto (fun n => c n / (Real.sqrt (c n) + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (hc0 n) (by positivity)) (fun n => ?_) hs
    have hpos : 0 < Real.sqrt (c n) + 1 / ((n : ℝ) + 1) := by positivity
    rw [div_le_iff₀ hpos]
    have e : c n = Real.sqrt (c n) * Real.sqrt (c n) := (Real.mul_self_sqrt (hc0 n)).symm
    have : 0 ≤ Real.sqrt (c n) := Real.sqrt_nonneg _
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  simpa using hω.add hq

theorem meas_le_one {X : Type} [Fintype X] (μ : Meas X) (y : X) : (μ : X → ℝ) y ≤ 1 := by
  have h1 : ∑ x, μ.1 x = 1 := μ.2.2
  have := Finset.single_le_sum (f := fun x => μ.1 x) (fun x _ => μ.2.1 x) (Finset.mem_univ y)
  simpa [h1] using this

theorem meas_nonneg {X : Type} [Fintype X] (μ : Meas X) (y : X) : 0 ≤ (μ : X → ℝ) y := μ.2.1 y

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Canon.lean =====

/-! The canonical sample space of the `N`-player game with a frozen flow `m`, and the three
coupled state processes used in the proofs of (6.2) and (6.3). -/


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

section Defs

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] {N : ℕ} [NeZero N]
variable (M : Model T X G)

theorem ctrl_nonAnt (A : S → Strat T X G) (g : Dev T X G S N) (t : Fin T) (θ : Th T X S N)
    (p p' : Fin (T + 1) → Fin N → X) (h : ∀ s : Fin (T + 1), s ≤ t.castSucc → p s = p' s)
    (j : Fin N) : ctrl A g t θ p j = ctrl A g t θ p' j := by
  unfold ctrl
  split_ifs
  · apply (g t (θ.2.2.1 t) (θ.2.2.2 0)).2
    intro s hs
    rw [h s hs]
    exact ⟨rfl, rfl⟩
  · rw [h t.castSucc le_rfl]

theorem stepBar_nonAnt (m : Flow T X) (A : S → Strat T X G) :
    NonAntStep (stepBar (N := N) M m A) := by
  intro t θ p p' h
  funext j
  simp only [stepBar, h t.castSucc le_rfl]

theorem stepAct_nonAnt (A : S → Strat T X G) (g : Dev T X G S N) :
    NonAntStep (stepAct M A g) := by
  intro t θ p p' h
  funext j
  simp only [stepAct, h t.castSucc le_rfl, ctrl_nonAnt A g t θ p p' h j]

theorem stepHat_nonAnt (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) :
    NonAntStep (stepHat M m A g) := by
  intro t θ p p' h
  funext j
  simp only [stepHat, h t.castSucc le_rfl, ctrl_nonAnt A g t θ p p' h j]

theorem xbar_zero (m : Flow T X) (A : S → Strat T X G) (θ : Th T X S N) :
    xbar M m A θ 0 = θ.2.1 := gen_zero _ _ _

theorem xact_zero (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) :
    xact M A g θ 0 = θ.2.1 := gen_zero _ _ _

theorem xhat_zero (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) :
    xhat M m A g θ 0 = θ.2.1 := gen_zero _ _ _

theorem xbar_succ (m : Flow T X) (A : S → Strat T X G) (θ : Th T X S N) (t : Fin T) (j : Fin N) :
    xbar M m A θ t.succ j = M.Ψ t (xbar M m A θ t.castSucc j) (m t.castSucc)
      (A (θ.2.2.2 j) t (xbar M m A θ t.castSucc j)) (θ.1 t j) := by
  unfold xbar
  rw [gen_succ _ _ (stepBar_nonAnt M m A)]
  rfl

theorem xact_succ (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) (t : Fin T)
    (j : Fin N) :
    xact M A g θ t.succ j = M.Ψ t (xact M A g θ t.castSucc j)
      (empOthers (xact M A g θ t.castSucc) j).1 (ctrl A g t θ (xact M A g θ) j) (θ.1 t j) := by
  unfold xact
  rw [gen_succ _ _ (stepAct_nonAnt M A g)]
  rfl

theorem xhat_succ (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N)
    (t : Fin T) (j : Fin N) :
    xhat M m A g θ t.succ j = M.Ψ t (xhat M m A g θ t.castSucc j)
      (if j = 0 then m t.castSucc else (empOthers (xhat M m A g θ t.castSucc) j).1)
      (ctrl A g t θ (xhat M m A g θ) j) (θ.1 t j) := by
  unfold xhat
  rw [gen_succ _ _ (stepHat_nonAnt M m A g)]
  rfl

/-- Updating the time-`t` noises does not change the processes up to time `t`. -/
theorem xbar_update (m : Flow T X) (A : S → Strat T X G) (θ : Th T X S N) (t : Fin T)
    (v : Fin N → I) (s : Fin (T + 1)) (hs : s ≤ t.castSucc) :
    xbar M m A (Function.update θ.1 t v, θ.2) s = xbar M m A θ s := by
  unfold xbar
  refine gen_congr_le (fun θ : Th T X S N => θ.2.1) (fun θ : Th T X S N => θ.2.1) (stepBar M m A)
    (stepBar M m A) (Function.update θ.1 t v, θ.2) θ t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  funext j
  show M.Ψ _ _ _ _ ((Function.update θ.1 t v) s' j) = M.Ψ _ _ _ _ (θ.1 s' j)
  rw [Function.update_of_ne this]

theorem xact_update (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) (t : Fin T)
    (v : Fin N → I) (s : Fin (T + 1)) (hs : s ≤ t.castSucc) :
    xact M A g (Function.update θ.1 t v, θ.2) s = xact M A g θ s := by
  unfold xact
  refine gen_congr_le (fun θ : Th T X S N => θ.2.1) (fun θ : Th T X S N => θ.2.1) (stepAct M A g)
    (stepAct M A g) (Function.update θ.1 t v, θ.2) θ t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  funext j
  show M.Ψ _ _ _ _ ((Function.update θ.1 t v) s' j) = M.Ψ _ _ _ _ (θ.1 s' j)
  rw [Function.update_of_ne this]
  rfl

theorem xhat_update (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N)
    (t : Fin T) (v : Fin N → I) (s : Fin (T + 1)) (hs : s ≤ t.castSucc) :
    xhat M m A g (Function.update θ.1 t v, θ.2) s = xhat M m A g θ s := by
  unfold xhat
  refine gen_congr_le (fun θ : Th T X S N => θ.2.1) (fun θ : Th T X S N => θ.2.1) (stepHat M m A g)
    (stepHat M m A g) (Function.update θ.1 t v, θ.2) θ t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  funext j
  show M.Ψ _ _ _ _ ((Function.update θ.1 t v) s' j) = M.Ψ _ _ _ _ (θ.1 s' j)
  rw [Function.update_of_ne this]
  rfl

/-- The full paths (all times) are needed by the controls; the path up to time `t` is unchanged. -/
theorem xact_update_path (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) (t : Fin T)
    (v : Fin N → I) :
    ctrl A g t (Function.update θ.1 t v, θ.2) (xact M A g (Function.update θ.1 t v, θ.2)) =
      ctrl A g t θ (xact M A g θ) := by
  funext j
  have := ctrl_nonAnt A g t (Function.update θ.1 t v, θ.2)
    (xact M A g (Function.update θ.1 t v, θ.2)) (xact M A g θ)
    (fun s hs => xact_update M A g θ t v s hs) j
  rw [this]
  rfl

end Defs

section Meas

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

theorem countable_compN (n : ℕ) (hn : 1 ≤ n) (t : Fin T) : Countable (CompN T X G n t) := by
  haveI : Finite (EmpMeas X n) := finite_empMeas X n hn
  unfold CompN; infer_instance

theorem measurable_strat_eval (t : Fin T) :
    Measurable (fun q : Strat T X G × X => q.1 t q.2) :=
  measurable_from_prod_countable_left (fun x => (measurable_pi_apply x).comp (measurable_pi_apply t))

variable (M : Model T X G)

theorem measurable_ctrl (hN : 2 ≤ N) (A : S → Strat T X G) (hA : Measurable A)
    (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) (t : Fin T)
    (j : Fin N) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => ctrl A g t q.1 q.2 j) := by
  haveI : Countable (CompN T X G (N - 1) t) := countable_compN (N - 1) (by omega) t
  unfold ctrl
  split_ifs
  · have hev : Measurable (fun r : CompN T X G (N - 1) t × (Fin (T + 1) → Fin N → X) =>
        r.1.1 (fun s => r.2 s 0) (fun s => empOthers (r.2 s) 0)) :=
      measurable_from_prod_countable_left (fun _ => measurable_from_top)
    refine hev.comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (g t (q.1.2.2.1 t) (q.1.2.2.2 0), q.2)) (Measurable.prodMk ?_ measurable_snd)
    exact (hg t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (q.1.2.2.1 t, q.1.2.2.2 0)) (by fun_prop)
  · exact (measurable_strat_eval t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (A (q.1.2.2.2 j), q.2 t.castSucc j)) ((hA.comp (by fun_prop)).prodMk (by fun_prop))

theorem measurable_emp_path (j : Fin N) (s : Fin (T + 1)) :
    Measurable (fun p : Fin (T + 1) → Fin N → X => (empOthers (p s) j).1) :=
  measurable_of_countable _

theorem measurable_stepAct (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2))
    (t : Fin T) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => stepAct M A g t q.1 q.2) := by
  apply measurable_pi_lambda
  intro j
  exact (hΨ t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
    (q.2 t.castSucc j, (empOthers (q.2 t.castSucc) j).1, ctrl A g t q.1 q.2 j, q.1.1 t j))
    ((by fun_prop : Measurable fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => q.2 t.castSucc j).prodMk
      (((measurable_emp_path j t.castSucc).comp measurable_snd).prodMk
        ((measurable_ctrl hN A hA g hg t j).prodMk (by fun_prop))))

theorem measurable_stepHat (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (m : Flow T X)
    (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2))
    (t : Fin T) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => stepHat M m A g t q.1 q.2) := by
  apply measurable_pi_lambda
  intro j
  have hm : Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (if j = 0 then m t.castSucc else (empOthers (q.2 t.castSucc) j).1)) := by
    split_ifs
    · exact measurable_const
    · exact (measurable_emp_path j t.castSucc).comp measurable_snd
  exact (hΨ t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
    (q.2 t.castSucc j, (if j = 0 then m t.castSucc else (empOthers (q.2 t.castSucc) j).1),
      ctrl A g t q.1 q.2 j, q.1.1 t j))
    ((by fun_prop : Measurable fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => q.2 t.castSucc j).prodMk
      (hm.prodMk ((measurable_ctrl hN A hA g hg t j).prodMk (by fun_prop))))

theorem measurable_stepBar (hΨ : M.PsiMeasurable) (m : Flow T X) (A : S → Strat T X G)
    (hA : Measurable A) (t : Fin T) :
    Measurable (fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => stepBar M m A t q.1 q.2) := by
  apply measurable_pi_lambda
  intro j
  exact (hΨ t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
    (q.2 t.castSucc j, m t.castSucc, A (q.1.2.2.2 j) t (q.2 t.castSucc j), q.1.1 t j))
    ((by fun_prop : Measurable fun q : Th T X S N × (Fin (T + 1) → Fin N → X) => q.2 t.castSucc j).prodMk
      (measurable_const.prodMk (((measurable_strat_eval t).comp (f := fun q : Th T X S N × (Fin (T + 1) → Fin N → X) =>
      (A (q.1.2.2.2 j), q.2 t.castSucc j)) ((hA.comp (by fun_prop)).prodMk (by fun_prop))).prodMk
        (by fun_prop))))

theorem measurable_xbar (hΨ : M.PsiMeasurable) (m : Flow T X) (A : S → Strat T X G)
    (hA : Measurable A) : Measurable (xbar (N := N) M m A) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepBar M hΨ m A hA)

theorem measurable_xact (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) :
    Measurable (xact M A g) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepAct M hΨ hN A hA g hg)

theorem measurable_xhat (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (m : Flow T X) (A : S → Strat T X G)
    (hA : Measurable A) (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) :
    Measurable (xhat M m A g) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepHat M hΨ hN m A hA g hg)

end Meas

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/PiRec.lean =====


/-! The frozen-flow processes `X̄^j` are independent: their joint law is a product, and their
empirical measures satisfy a weak law of large numbers. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S]

theorem sum_trans (M : Model T X G) (hΨ : M.PsiMeasurable) (m : Flow T X) (φ : Strat T X G)
    (t : Fin T) (x : X) : ∑ x', trans M m φ t x x' = 1 := by
  unfold trans
  have hm : ∀ x', MeasurableSet {z : I | M.Ψ t x (m t.castSucc) (φ t x) z = x'} := fun x' =>
    (hΨ t).comp (f := fun z : I => (x, m t.castSucc, φ t x, z)) (by fun_prop)
      (measurableSet_singleton x')
  rw [← measure_biUnion_finset (fun a _ b _ hab => ?_) (fun x' _ => hm x')]
  · have : (⋃ x' ∈ (Finset.univ : Finset X), {z : I | M.Ψ t x (m t.castSucc) (φ t x) z = x'}) =
        Set.univ := by
      ext z; simp
    rw [this, measure_univ]
  · exact Set.disjoint_left.mpr fun z h1 h2 => hab (h1.symm.trans h2)

theorem sum_piRec (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (m : Flow T X) (φ : Strat T X G) (k : ℕ) :
    ∑ x, piRec M m₀ m φ k x = 1 := by
  induction k with
  | zero =>
    simp only [piRec]
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  | succ k ih =>
    simp only [piRec]
    split_ifs with h
    · rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_trans M hΨ, mul_one, ih]
    · exact ih

theorem piRec_le_one (M : Model T X G) (hΨ : M.PsiMeasurable) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (m : Flow T X) (φ : Strat T X G) (k : ℕ) (x : X) :
    piRec M m₀ m φ k x ≤ 1 := by
  rw [← sum_piRec M hΨ m₀ m φ k]
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ x)

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/CostDefs.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

instance instMSCCompN {T : ℕ} {X G : Type} [Fintype X] (n : ℕ) (t : Fin T) :
    MeasurableSingletonClass (CompN T X G n t) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

/-- The deviation actually used along `θ`. -/
def devOf (g : Dev T X G S N) (θ : Th T X S N) : (t : Fin T) → CompN T X G (N - 1) t :=
  fun t => g t (θ.2.2.1 t) (θ.2.2.2 0)

theorem measurable_devOf (hN : 2 ≤ N) (g : Dev T X G S N)
    (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) : Measurable (devOf g) := by
  apply measurable_pi_lambda
  intro t
  exact (hg t).comp (f := fun θ : Th T X S N => (θ.2.2.1 t, θ.2.2.2 0)) (by fun_prop)

/-- Player `0`'s cost as a function of a path of all players and the deviation. -/
noncomputable def costOfPath (M : Model T X G) (μ : (Fin (T + 1) → Fin N → X) → Fin (T + 1) → Meas X)
    (p : Fin (T + 1) → Fin N → X) (d : (t : Fin T) → CompN T X G (N - 1) t) : ℝ :=
  (∑ t : Fin T, M.f t (p t.castSucc 0) (μ p t.castSucc)
      ((d t).1 (fun s => p s 0) (fun s => empOthers (p s) 0))) +
    M.F (p (Fin.last T) 0) (μ p (Fin.last T))

theorem costAct_eq (M : Model T X G) (A : S → Strat T X G) (g : Dev T X G S N) (θ : Th T X S N) :
    costAct M A g θ = costOfPath M (fun p s => (empOthers (p s) 0).1) (xact M A g θ) (devOf g θ) := by
  simp [costAct, costOfPath, ctrl, devOf]

theorem costHat_eq (M : Model T X G) (m : Flow T X) (A : S → Strat T X G) (g : Dev T X G S N)
    (θ : Th T X S N) :
    costHat M m A g θ = costOfPath M (fun _ s => m s) (xhat M m A g θ) (devOf g θ) := by
  simp [costHat, costOfPath, ctrl, devOf]

theorem abs_costOfPath_le (M : Model T X G) (B : ℝ) (hfB : ∀ t x m g, |M.f t x m g| ≤ B)
    (hFB : ∀ x m, |M.F x m| ≤ B) (μ : (Fin (T + 1) → Fin N → X) → Fin (T + 1) → Meas X)
    (p : Fin (T + 1) → Fin N → X) (d : (t : Fin T) → CompN T X G (N - 1) t) :
    |costOfPath M μ p d| ≤ (T + 1) * B := by
  unfold costOfPath
  refine (abs_add_le _ _).trans ?_
  have h1 : |∑ t : Fin T, M.f t (p t.castSucc 0) (μ p t.castSucc)
      ((d t).1 (fun s => p s 0) (fun s => empOthers (p s) 0))| ≤ T * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hfB _ _ _ _).trans ?_
    simp
  have h2 := hFB (p (Fin.last T) 0) (μ p (Fin.last T))
  linarith

theorem measurable_costOfPath (M : Model T X G) (hN : 2 ≤ N)
    (μ : (Fin (T + 1) → Fin N → X) → Fin (T + 1) → Meas X) {Ω : Type} [MeasurableSpace Ω]
    (P : Ω → Fin (T + 1) → Fin N → X) (D : Ω → (t : Fin T) → CompN T X G (N - 1) t)
    (hP : Measurable P) (hD : Measurable D) :
    Measurable (fun ω => costOfPath M μ (P ω) (D ω)) := by
  haveI : ∀ t : Fin T, Countable (CompN T X G (N - 1) t) := fun t =>
    countable_compN (N - 1) (by omega) t
  exact (measurable_of_countable (fun q : (Fin (T + 1) → Fin N → X) ×
    ((t : Fin T) → CompN T X G (N - 1) t) => costOfPath M μ q.1 q.2)).comp (hP.prodMk hD)

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Rep.lean =====


/-! Representation of the cost of an arbitrary `N`-player realization on the canonical space. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

/-- The primitive variables of an `N`-player realization, with suggestions in `ℛ̂_N`. -/
abbrev ThN (T : ℕ) (X G : Type) [Fintype X] (N : ℕ) : Type :=
  (Fin T → Fin N → I) × ((Fin N → X) × ((Fin T → I) × (Fin N → ProgN T X G (N - 1))))

/-- A deviation of player `0` as a function of its suggestion and the coin. -/
abbrev DevH (T : ℕ) (X G : Type) [Fintype X] (N : ℕ) : Type :=
  (t : Fin T) → ProgN T X G (N - 1) × I → CompN T X G (N - 1) t

/-- The law of the primitive variables. -/
noncomputable def QN {T : ℕ} {X G : Type} [Fintype X] [MeasurableSpace X] {N : ℕ}
    (mN : Measure (Fin N → X)) (γ : Measure (Fin N → ProgN T X G (N - 1))) :
    Measure (ThN T X G N) :=
  (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)).prod
    (mN.prod ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod γ))

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

def devH (h : DevH T X G N) (θ : ThN T X G N) : (t : Fin T) → CompN T X G (N - 1) t :=
  fun t => h t (θ.2.2.2 0, θ.2.2.1 t)

def ctrlH (h : DevH T X G N) (θ : ThN T X G N) (t : Fin T) (j : Fin N) : CompN T X G (N - 1) t :=
  if j = 0 then devH h θ t else θ.2.2.2 j t

variable (M : Model T X G)

noncomputable def stepH (h : DevH T X G N) :
    Fin T → ThN T X G N → (Fin (T + 1) → Fin N → X) → (Fin N → X) :=
  fun t θ p j => M.Ψ t (p t.castSucc j) (empOthers (p t.castSucc) j).1
    ((ctrlH h θ t j).1 (fun s => p s j) (fun s => empOthers (p s) j)) (θ.1 t j)

theorem stepH_nonAnt (h : DevH T X G N) : NonAntStep (stepH M h) := by
  intro t θ p p' hp
  funext j
  simp only [stepH]
  rw [hp t.castSucc le_rfl]
  congr 2
  apply (ctrlH h θ t j).2
  intro s hs
  rw [hp s hs]
  exact ⟨rfl, rfl⟩

noncomputable def pathH (h : DevH T X G N) : ThN T X G N → Fin (T + 1) → Fin N → X :=
  gen (fun θ => θ.2.1) (stepH M h)

noncomputable def KH (h : DevH T X G N) (θ : ThN T X G N) : ℝ :=
  costOfPath M (fun p s => (empOthers (p s) 0).1) (pathH M h θ) (devH h θ)

theorem measurable_evalN' (t : Fin T) (j : Fin N) :
    Measurable (fun r : CompN T X G (N - 1) t × (Fin (T + 1) → Fin N → X) =>
      r.1.1 (fun s => r.2 s j) (fun s => empOthers (r.2 s) j)) :=
  measurable_from_prod_countable_left (fun _ => measurable_from_top)

theorem measurable_ctrlH (h : DevH T X G N) (hh : ∀ t, Measurable (h t)) (t : Fin T) (j : Fin N) :
    Measurable (fun θ : ThN T X G N => ctrlH h θ t j) := by
  unfold ctrlH devH
  split_ifs
  · exact (hh t).comp (by fun_prop)
  · fun_prop

theorem measurable_stepH (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (h : DevH T X G N)
    (hh : ∀ t, Measurable (h t)) (t : Fin T) :
    Measurable (fun q : ThN T X G N × (Fin (T + 1) → Fin N → X) => stepH M h t q.1 q.2) := by
  haveI : Finite (EmpMeas X (N - 1)) := finite_empMeas X (N - 1) (by omega)
  apply measurable_pi_lambda
  intro j
  have h2 : Measurable (fun q : ThN T X G N × (Fin (T + 1) → Fin N → X) =>
      (empOthers (q.2 t.castSucc) j).1) :=
    (measurable_of_countable (fun p : Fin (T + 1) → Fin N → X =>
      (empOthers (p t.castSucc) j).1)).comp measurable_snd
  have h3 : Measurable (fun q : ThN T X G N × (Fin (T + 1) → Fin N → X) =>
      (ctrlH h q.1 t j).1 (fun s => q.2 s j) (fun s => empOthers (q.2 s) j)) :=
    (measurable_evalN' t j).comp (f := fun q : ThN T X G N × (Fin (T + 1) → Fin N → X) =>
      (ctrlH h q.1 t j, q.2)) (((measurable_ctrlH h hh t j).comp measurable_fst).prodMk
        measurable_snd)
  exact (hΨ t).comp (f := fun q : ThN T X G N × (Fin (T + 1) → Fin N → X) =>
      (q.2 t.castSucc j, (empOthers (q.2 t.castSucc) j).1,
        (ctrlH h q.1 t j).1 (fun s => q.2 s j) (fun s => empOthers (q.2 s) j), q.1.1 t j))
    (Measurable.prodMk (by fun_prop) (Measurable.prodMk h2 (Measurable.prodMk h3 (by fun_prop))))

theorem measurable_pathH (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (h : DevH T X G N)
    (hh : ∀ t, Measurable (h t)) : Measurable (pathH M h) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepH M hΨ hN h hh)

theorem measurable_KH (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (h : DevH T X G N)
    (hh : ∀ t, Measurable (h t)) : Measurable (KH M h) := by
  haveI : ∀ t : Fin T, Countable (CompN T X G (N - 1) t) := fun t =>
    countable_compN (N - 1) (by omega) t
  unfold KH
  refine measurable_costOfPath M hN _ _ _ (measurable_pathH M hΨ hN h hh) ?_
  apply measurable_pi_lambda
  intro t
  exact (hh t).comp (by fun_prop)

/-- The cost of any realization in which player `0`'s deviation is `h(Φ_0, ϑ_t)`. -/
theorem rep (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (mN : Measure (Fin N → X))
    (γ : Measure (Fin N → ProgN T X G (N - 1)))
    (γ' : Measure (ProgN T X G (N - 1) × ProgN T X G (N - 1)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (R : NRealization M N 0 mN γ γ' P)
    (h : DevH T X G N) (hh : ∀ t, Measurable (h t))
    (hdev : ∀ᵐ ω ∂P, ∀ t, R.dev ω t = h t (R.sugg ω 0, R.coin ω t)) :
    R.cost = ∫ θ, KH M h θ ∂(QN mN γ) := by
  have hV : Measurable (fun ω => (R.noise ω, R.state ω 0, R.coin ω, R.sugg ω)) :=
    R.measurable_noise.prodMk (((measurable_pi_apply 0).comp R.measurable_state).prodMk
      (R.measurable_coin.prodMk R.measurable_sugg))
  unfold QN
  rw [← R.law, integral_map hV.aemeasurable (measurable_KH M hΨ hN h hh).aestronglyMeasurable]
  unfold NRealization.cost
  apply integral_congr_ae
  filter_upwards [R.dynamics, hdev] with ω hω hd
  have hs : R.state ω = pathH M h (R.noise ω, R.state ω 0, R.coin ω, R.sugg ω) := by
    refine gen_unique _ _ (stepH_nonAnt M h) _ (R.state ω) rfl (fun t => ?_)
    funext j
    rw [hω t j]
    simp only [stepH, ctrlH, devH, played]
    by_cases hj : j = 0
    · subst hj
      simp only [if_true]
      rw [hd t]
    · simp only [hj, if_false]
  have hdv : devH h (R.noise ω, R.state ω 0, R.coin ω, R.sugg ω) = R.dev ω :=
    funext fun t => (hd t).symm
  unfold KH
  rw [← hs, hdv]
  rfl

/-- The realization variables obtained from the canonical space of `Th`. -/
def embTh {S : Type} (A : S → Strat T X G) (θ : Th T X S N) : ThN T X G N :=
  (θ.1, (θ.2.1, (θ.2.2.1, fun j => embN (A (θ.2.2.2 j)))))

def gOf {S : Type} (A : S → Strat T X G) (h : DevH T X G N) : Dev T X G S N :=
  fun t c s => h t (embN (A s), c)

theorem KH_emb {S : Type} [MeasurableSpace S] (A : S → Strat T X G) (h : DevH T X G N) (θ : Th T X S N) :
    KH M h (embTh A θ) = costAct M A (gOf A h) θ := by
  rw [costAct_eq]
  have hp : pathH M h (embTh A θ) = xact M A (gOf A h) θ := by
    refine (gen_unique _ _ (stepH_nonAnt M h) _ (xact M A (gOf A h) θ) (xact_zero M A _ θ)
      (fun t => ?_)).symm
    funext j
    rw [xact_succ]
    simp only [stepH, ctrlH, devH, ctrl, embTh, gOf]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, embN]
  unfold KH
  rw [hp]
  rfl

theorem QN_map {S : Type} [MeasurableSpace S] (mN : Measure (Fin N → X)) [SFinite mN]
    (lam : Measure (Fin N → S)) [SFinite lam] (f : (Fin N → S) → Fin N → ProgN T X G (N - 1))
    (hf : Measurable f) :
    QN mN (lam.map f) =
      ((Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)).prod
        (mN.prod ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod lam))).map
        (Prod.map id (Prod.map id (Prod.map id f))) := by
  unfold QN
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (measurable_id.prodMap hf)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hf),
    ← Measure.map_prod_map _ _ measurable_id hf]
  simp only [Measure.map_id]

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/MFGRep.lean =====


/-! The player-`0` marginal of the canonical space, and the mean field game cost of a player
following its suggestion against a fixed flow. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

theorem map_shuffle {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μ1 : Measure α) (μ2 : Measure β) (μ3 : Measure γ) (μ4 : Measure δ)
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] [IsProbabilityMeasure μ3]
    [IsProbabilityMeasure μ4] :
    (μ1.prod (μ2.prod (μ3.prod μ4))).map (fun q => (q.2.1, (q.1, q.2.2.2))) =
      μ2.prod (μ1.prod μ4) := by
  have e1 : (μ1.prod (μ2.prod (μ3.prod μ4))).map (Prod.map id (Prod.map id Prod.snd)) =
      μ1.prod (μ2.prod μ4) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap measurable_snd),
      ← Measure.map_prod_map _ _ measurable_id measurable_snd]
    simp [Measure.map_id, Measure.map_snd_prod]
  have e2 : (μ1.prod (μ2.prod μ4)).map MeasurableEquiv.prodAssoc.symm = (μ1.prod μ2).prod μ4 := by
    rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map]
  have e3 : ((μ1.prod μ2).prod μ4).map (Prod.map Prod.swap id) = (μ2.prod μ1).prod μ4 := by
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap,
      Measure.map_id]
  have e4 : ((μ2.prod μ1).prod μ4).map MeasurableEquiv.prodAssoc = μ2.prod (μ1.prod μ4) :=
    Measure.prodAssoc_prod
  have hm1 : Measurable (Prod.map id (Prod.map id Prod.snd) : α × (β × (γ × δ)) → α × (β × δ)) :=
    measurable_id.prodMap (measurable_id.prodMap measurable_snd)
  have hm2 : Measurable (MeasurableEquiv.prodAssoc.symm : α × (β × δ) → (α × β) × δ) :=
    MeasurableEquiv.measurable _
  have hm3 : Measurable (Prod.map Prod.swap id : (α × β) × δ → (β × α) × δ) :=
    measurable_swap.prodMap measurable_id
  have hm4 : Measurable (MeasurableEquiv.prodAssoc : (β × α) × δ → β × (α × δ)) :=
    MeasurableEquiv.measurable _
  rw [← e4, ← e3, ← e2, ← e1, Measure.map_map hm2 hm1, Measure.map_map hm3 (hm2.comp hm1),
    Measure.map_map hm4 (hm3.comp (hm2.comp hm1))]
  rfl

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The primitive variables of player `0` have law `𝔪₀ ⊗ ν^{⊗T} ⊗ λ`. -/
theorem marg0 {S : Type} [MeasurableSpace S] (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (lam : Measure S) [IsProbabilityMeasure lam] (N : ℕ) [NeZero N] :
    (PTh (T := T) m₀ lam N).map (fun θ => (θ.2.1 0, ((fun t => θ.1 t 0), θ.2.2.2 0))) =
      m₀.prod ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod lam) := by
  have hA : Measurable (fun a : Fin T → Fin N → I => fun t => a t 0) := by fun_prop
  have hB : Measurable (fun b : Fin N → X => b 0) := measurable_pi_apply 0
  have hD : Measurable (fun d : Fin N → S => d 0) := measurable_pi_apply 0
  have h1 : (PTh (T := T) m₀ lam N).map
      (Prod.map (fun a : Fin T → Fin N → I => fun t => a t 0)
        (Prod.map (fun b : Fin N → X => b 0) (Prod.map id (fun d : Fin N → S => d 0)))) =
      (Measure.pi fun _ : Fin T => (volume : Measure I)).prod
        (m₀.prod ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod lam)) := by
    unfold PTh
    rw [← Measure.map_prod_map _ _ hA (hB.prodMap (measurable_id.prodMap hD)),
      ← Measure.map_prod_map _ _ hB (measurable_id.prodMap hD),
      ← Measure.map_prod_map _ _ measurable_id hD, Measure.map_id]
    have ev : ∀ {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ],
        (Measure.pi fun _ : Fin N => μ).map (fun b => b 0) = μ := fun μ _ =>
      (measurePreserving_eval (fun _ : Fin N => μ) 0).map_eq
    rw [ev, ev]
    congr 1
    rw [Measure.pi_map_pi (fun _ => (measurable_pi_apply 0).aemeasurable)]
    congr 1
    funext t
    exact ev _
  rw [← map_shuffle (Measure.pi fun _ : Fin T => (volume : Measure I)) m₀
    (Measure.pi fun _ : Fin T => (volume : Measure I)) lam, ← h1,
    Measure.map_map (by fun_prop) (hA.prodMap (hB.prodMap (measurable_id.prodMap hD)))]
  rfl

theorem costsRegular_of_A3 [Nonempty X] (M : Model T X G) (hA3 : M.A3) : M.CostsRegular := by
  obtain ⟨L, hf, hF⟩ := hA3
  obtain ⟨B, -, hfB, hFB⟩ := A3_bound M ⟨L, hf, hF⟩
  refine ⟨fun t x g => ?_, fun x => ?_, B, hfB, hFB⟩
  · exact (continuous_of_lip' _ L (fun m m' => hf t x g m m')).measurable
  · exact (continuous_of_lip' _ L (fun m m' => hF x m m')).measurable
where
  continuous_of_lip' (h : Meas X → ℝ) (L : ℝ)
      (hL : ∀ m m', |h m - h m'| ≤ L * distTV m m') : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro m
    have hd : Continuous (fun m' : Meas X => distTV m' m) := by
      show Continuous (fun m' : Meas X => (1 / 2 : ℝ) * ∑ x, |m'.1 x - m.1 x|)
      exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
        (((continuous_apply x).comp continuous_subtype_val).sub continuous_const).abs)
    have h0 : distTV m m = 0 := by simp [distTV]
    have hlim : Tendsto (fun m' => |L| * distTV m' m) (𝓝 m) (𝓝 0) := by
      have := (hd.tendsto m).const_mul |L|
      rwa [h0, mul_zero] at this
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m' => ?_) hlim
    rw [Real.norm_eq_abs]
    calc |h m' - h m| ≤ L * distTV m' m := hL m' m
      _ ≤ |L| * distTV m' m := mul_le_mul_of_nonneg_right (le_abs_self L) (distTV_nonneg _ _)

variable {N : ℕ} [NeZero N]

/-- The deviation "follow the suggestion". -/
def gFollow : Dev T X G (Strat T X G) N := fun t _ φ => embN φ t

theorem measurable_gFollow (t : Fin T) :
    Measurable (fun q : I × Strat T X G => (gFollow (N := N) t q.1 q.2)) :=
  (measurable_of_countable (fun φ : Strat T X G => (embN (n := N - 1) φ t))).comp measurable_snd

theorem ctrl_gFollow (θ : Th T X (Strat T X G) N) (t : Fin T) (p : Fin (T + 1) → Fin N → X) :
    ctrl id gFollow t θ p 0 = θ.2.2.2 0 t (p t.castSucc 0) := by
  simp [ctrl, gFollow, embN]

/-- The mean field cost of a player following its suggestion `Φ ∼ λ` against the fixed flow
`m` is the expected frozen-flow cost of player `0` on the canonical space. -/
theorem mfg_cost_follow [Nonempty X] [Nonempty G] (M : Model T X G) (hΨ : M.PsiMeasurable)
    (hA3 : M.A3) (hN : 2 ≤ N) (m₀ : Measure X) [IsProbabilityMeasure m₀] (m : Flow T X)
    (lam : Measure (Strat T X G)) [IsProbabilityMeasure lam]
    {Ωl : Type} [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (Rl : MFGRealization M m₀ (lam.prod (Measure.dirac m)) iotaMFG Pl) :
    Rl.cost = ∫ θ, costHat M m id (gFollow (N := N)) θ ∂(PTh m₀ lam N) := by
  have hxh := measurable_xhat M hΨ hN m id measurable_id (gFollow (N := N)) measurable_gFollow
  let R' : MFGRealization M m₀ (lam.prod (Measure.dirac m)) iotaMFG (PTh (T := T) m₀ lam N) :=
    { state := fun θ s => xhat M m id gFollow θ s 0
      sugg := fun θ => θ.2.2.2 0
      flow := fun _ => m
      noise := fun θ t => θ.1 t 0
      measurable_state := by
        apply measurable_pi_lambda
        intro s
        exact (measurable_pi_apply 0).comp ((measurable_pi_apply s).comp hxh)
      measurable_sugg := by fun_prop
      measurable_flow := measurable_const
      measurable_noise := by fun_prop
      law := by
        have e : (fun θ : Th T X (Strat T X G) N =>
            (xhat M m id gFollow θ 0 0, (fun t => θ.1 t 0), (θ.2.2.2 0, m))) =
            (Prod.map id (Prod.map id (fun φ => (φ, m)))) ∘
              (fun θ => (θ.2.1 0, ((fun t => θ.1 t 0), θ.2.2.2 0))) := by
          funext θ
          simp [xhat_zero]
        rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), marg0,
          ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (by fun_prop)),
          ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, Measure.map_id,
          Measure.prod_dirac]
      dynamics := by
        refine Eventually.of_forall fun θ t => ?_
        rw [xhat_succ, ctrl_gFollow]
        simp [iotaMFG] }
  have hcost : R'.cost = ∫ θ, costHat M m id (gFollow (N := N)) θ ∂(PTh m₀ lam N) := by
    unfold MFGRealization.cost costHat
    congr 1
  rw [← hcost]
  exact ProgCorrMFG.Approx.eq_4_3 M hΨ (costsRegular_of_A3 M hA3) m₀ _ iotaMFG Ωl Pl Rl _ _ R'

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/Consist.lean =====


/-! From (Con) to the consistency of `ρ₂`-almost every flow. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The canonical sample space of a realization of `(𝔪₀, ρ, ι)`. -/
abbrev OmC (T : ℕ) (X G : Type) [Fintype X] : Type :=
  (X × (Fin T → I)) × (Strat T X G × Flow T X)

variable (M : Model T X G)

noncomputable def stepC : Fin T → OmC T X G → (Fin (T + 1) → X) → X :=
  fun t ω p => M.Ψ t (p t.castSucc) (ω.2.2 t.castSucc) (ω.2.1 t (p t.castSucc)) (ω.1.2 t)

theorem stepC_nonAnt : NonAntStep (stepC M) := by
  intro t ω p p' h
  simp only [stepC, h t.castSucc le_rfl]

noncomputable def stateC : OmC T X G → Fin (T + 1) → X := gen (fun ω => ω.1.1) (stepC M)

theorem measurable_stepC (hΨ : M.PsiMeasurable) (t : Fin T) :
    Measurable (fun q : OmC T X G × (Fin (T + 1) → X) => stepC M t q.1 q.2) := by
  exact (hΨ t).comp (f := fun q : OmC T X G × (Fin (T + 1) → X) =>
    (q.2 t.castSucc, q.1.2.2 t.castSucc, q.1.2.1 t (q.2 t.castSucc), q.1.1.2 t))
    (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
      (Measurable.prodMk ((measurable_strat_eval t).comp
        (f := fun q : OmC T X G × (Fin (T + 1) → X) => (q.1.2.1, q.2 t.castSucc)) (by fun_prop))
        (by fun_prop))))

theorem measurable_stateC (hΨ : M.PsiMeasurable) : Measurable (stateC M) :=
  measurable_gen _ _ (by fun_prop) (measurable_stepC M hΨ)

/-- The canonical realization of `(𝔪₀, ρ, ι)`. -/
noncomputable def realC (hΨ : M.PsiMeasurable) (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ] :
    MFGRealization M m₀ ρ iotaMFG
      ((m₀.prod (Measure.pi fun _ : Fin T => (volume : Measure I))).prod ρ) where
  state := stateC M
  sugg := fun ω => ω.2.1
  flow := fun ω => ω.2.2
  noise := fun ω => ω.1.2
  measurable_state := measurable_stateC M hΨ
  measurable_sugg := by fun_prop
  measurable_flow := by fun_prop
  measurable_noise := by fun_prop
  law := by
    have e : (fun ω : OmC T X G => (stateC M ω 0, ω.1.2, (ω.2.1, ω.2.2))) =
        MeasurableEquiv.prodAssoc := by
      funext ω
      simp [stateC, gen_zero]
      rfl
    rw [e, Measure.prodAssoc_prod]
  dynamics := by
    refine Eventually.of_forall fun ω t => ?_
    unfold stateC
    rw [gen_succ _ _ (stepC_nonAnt M)]
    rfl

theorem stateC_update (ω : OmC T X G) (t : Fin T) (z : I) (s : Fin (T + 1))
    (hs : s ≤ t.castSucc) :
    stateC M ((ω.1.1, Function.update ω.1.2 t z), ω.2) s = stateC M ω s := by
  unfold stateC
  refine gen_congr_le (fun ω : OmC T X G => ω.1.1) (fun ω : OmC T X G => ω.1.1) (stepC M)
    (stepC M) ((ω.1.1, Function.update ω.1.2 t z), ω.2) ω t.1 rfl (fun s' hs' p => ?_) s hs
  have : s' ≠ t := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
  simp only [stepC]
  rw [Function.update_of_ne this]

theorem stateC_succ (ω : OmC T X G) (t : Fin T) :
    stateC M ω t.succ = M.Ψ t (stateC M ω t.castSucc) (ω.2.2 t.castSucc)
      (ω.2.1 t (stateC M ω t.castSucc)) (ω.1.2 t) := by
  unfold stateC
  rw [gen_succ _ _ (stepC_nonAnt M)]
  rfl

theorem lintegral_prod_pi_resample (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (H : X × (Fin T → I) → ENNReal) (hH : Measurable H) (t : Fin T) :
    ∫⁻ q, H q ∂(m₀.prod (Measure.pi fun _ : Fin T => (volume : Measure I))) =
      ∫⁻ q, ∫⁻ z, H (q.1, Function.update q.2 t z) ∂(volume : Measure I)
        ∂(m₀.prod (Measure.pi fun _ : Fin T => (volume : Measure I))) := by
  have hH' : Measurable (fun q : X × (Fin T → I) =>
      ∫⁻ z, H (q.1, Function.update q.2 t z) ∂(volume : Measure I)) := by
    refine Measurable.lintegral_prod_right ?_
    exact hH.comp (f := fun r : (X × (Fin T → I)) × I => (r.1.1, Function.update r.1.2 t r.2))
      (Measurable.prodMk (by fun_prop) ((measurable_update' (a := t)).comp
        (f := fun r : (X × (Fin T → I)) × I => (r.1.2, r.2)) (by fun_prop)))
  rw [lintegral_prod _ hH.aemeasurable, lintegral_prod _ hH'.aemeasurable]
  congr 1
  funext x
  exact lintegral_pi_resample (fun _ : Fin T => (volume : Measure I)) (fun ξ => H (x, ξ))
    (hH.comp (by fun_prop)) t

/-- The law of a single player's state: the recursion `piRec`. -/
theorem stateC_law (hΨ : M.PsiMeasurable) (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (p0 : Strat T X G × Flow T X) (k : ℕ) (hk : k < T + 1) (y : X) :
    (m₀.prod (Measure.pi fun _ : Fin T => (volume : Measure I)))
        {q | stateC M (q, p0) ⟨k, hk⟩ = y} = piRec M m₀ p0.2 p0.1 k y := by
  classical
  have hmS : ∀ (s : Fin (T + 1)) (y : X), MeasurableSet {q : X × (Fin T → I) | stateC M (q, p0) s = y} :=
    fun s y => ((measurable_pi_apply s).comp ((measurable_stateC M hΨ).comp
      (measurable_id.prodMk measurable_const))) (measurableSet_singleton y)
  induction k generalizing y with
  | zero =>
    have : {q : X × (Fin T → I) | stateC M (q, p0) ⟨0, hk⟩ = y} = {y} ×ˢ Set.univ := by
      ext q
      simp [stateC, gen_zero]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
    rfl
  | succ k ih =>
    have hkT : k < T := by omega
    set t : Fin T := ⟨k, hkT⟩ with ht
    have hts : (⟨k + 1, hk⟩ : Fin (T + 1)) = t.succ := rfl
    have htc : (⟨k, by omega⟩ : Fin (T + 1)) = t.castSucc := rfl
    rw [hts, ← lintegral_indicator_one (hmS _ _),
      lintegral_prod_pi_resample m₀ ({q : X × (Fin T → I) | stateC M (q, p0) t.succ = y}.indicator 1)
        (measurable_const.indicator (hmS _ _)) t]
    have inner : ∀ q : X × (Fin T → I), ∫⁻ z, {q : X × (Fin T → I) | stateC M (q, p0) t.succ = y}.indicator 1
        (q.1, Function.update q.2 t z) ∂(volume : Measure I) =
        trans M p0.2 p0.1 t (stateC M (q, p0) t.castSucc) y := by
      intro q
      have hset : {z : I | (q.1, Function.update q.2 t z) ∈
          {q : X × (Fin T → I) | stateC M (q, p0) t.succ = y}} =
          {z | M.Ψ t (stateC M (q, p0) t.castSucc) (p0.2 t.castSucc)
            (p0.1 t (stateC M (q, p0) t.castSucc)) z = y} := by
        ext z
        simp only [Set.mem_setOf_eq]
        rw [stateC_succ]
        have e := stateC_update M (q, p0) t z t.castSucc le_rfl
        simp only at e
        rw [e]
        dsimp only
        rw [Function.update_self]
      have hmz : MeasurableSet {z : I | (q.1, Function.update q.2 t z) ∈
          {q : X × (Fin T → I) | stateC M (q, p0) t.succ = y}} :=
        (hmS _ _).preimage (measurable_const.prodMk (measurable_update q.2 (a := t)))
      calc ∫⁻ z, {q : X × (Fin T → I) | stateC M (q, p0) t.succ = y}.indicator 1
            (q.1, Function.update q.2 t z) ∂(volume : Measure I)
          = (volume : Measure I) {z : I | (q.1, Function.update q.2 t z) ∈
              {q : X × (Fin T → I) | stateC M (q, p0) t.succ = y}} := by
            rw [← lintegral_indicator_one hmz]
            rfl
        _ = _ := by rw [hset]; rfl
    simp_rw [inner]
    have hS : Measurable (fun q : X × (Fin T → I) => stateC M (q, p0) t.castSucc) :=
      (measurable_pi_apply _).comp ((measurable_stateC M hΨ).comp
        (measurable_id.prodMk measurable_const))
    rw [← lintegral_map (f := fun x => trans M p0.2 p0.1 t x y) (measurable_of_countable _) hS,
      lintegral_fintype]
    simp only [piRec, hkT, dite_true]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.map_apply hS (measurableSet_singleton _), mul_comm]
    congr 1
    have := ih (by omega) x
    rw [htc] at this
    exact this

theorem measurable_trans_flow (hΨ : M.PsiMeasurable) (φ : Strat T X G) (t : Fin T) (x x' : X) :
    Measurable (fun m : Flow T X => trans M m φ t x x') := by
  unfold trans
  have hs : MeasurableSet {q : Flow T X × I | M.Ψ t x (q.1 t.castSucc) (φ t x) q.2 = x'} :=
    ((hΨ t).comp (f := fun q : Flow T X × I => (x, q.1 t.castSucc, φ t x, q.2)) (by fun_prop))
      (measurableSet_singleton x')
  exact measurable_measure_prodMk_left hs

theorem measurable_piRec_flow (hΨ : M.PsiMeasurable) (m₀ : Measure X) (φ : Strat T X G) (k : ℕ)
    (y : X) : Measurable (fun m : Flow T X => piRec M m₀ m φ k y) := by
  induction k generalizing y with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [piRec]
    split_ifs with h
    · exact Finset.measurable_sum _ fun x _ => (ih x).mul (measurable_trans_flow M hΨ φ _ x y)
    · exact ih y

theorem measurable_piRec_pair (hΨ : M.PsiMeasurable) (m₀ : Measure X) (k : ℕ) (y : X) :
    Measurable (fun p : Strat T X G × Flow T X => piRec M m₀ p.2 p.1 k y) :=
  measurable_from_prod_countable_right (fun φ => measurable_piRec_flow M hΨ m₀ φ k y)

/-- **Consistency from (Con).** For `ρ₂`-almost every flow `m`, the frozen flow `m` is
consistent for players whose suggestions are drawn from `ρ₁(· | m)`. -/
theorem consistent_ae (hΨ : M.PsiMeasurable) (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hsol : IsCorrelatedSolution M m₀ ρ)
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap) :
    ∀ᵐ m ∂(ρ.map Prod.snd), Consistent M m₀ (ρ₁ m) m id := by
  classical
  set ρ₂ := ρ.map Prod.snd with hρ₂
  haveI : IsProbabilityMeasure ρ₂ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set P := (m₀.prod (Measure.pi fun _ : Fin T => (volume : Measure I))).prod ρ with hP
  let R := realC M hΨ m₀ ρ
  -- the weights
  let S : Fin (T + 1) → X → Flow T X → ENNReal := fun t y m =>
    ∑ φ : Strat T X G, ρ₁ m {φ} * piRec M m₀ m φ t.1 y
  have hSm : ∀ t y, Measurable (S t y) := fun t y => Finset.measurable_sum _ fun φ _ =>
    (Kernel.measurable_coe ρ₁ (measurableSet_singleton φ)).mul (measurable_piRec_flow M hΨ m₀ φ _ y)
  have hSle : ∀ t y m, S t y m ≤ 1 := by
    intro t y m
    calc S t y m ≤ ∑ φ : Strat T X G, ρ₁ m {φ} * 1 :=
          Finset.sum_le_sum fun φ _ => mul_le_mul' le_rfl (piRec_le_one M hΨ m₀ m φ _ y)
      _ = 1 := by
          simp only [mul_one]
          rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hflowmap : P.map (fun ω => ω.2.2) = ρ₂ := by
    have e : (fun ω : OmC T X G => ω.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [e, hρ₂, ← Measure.map_map measurable_snd measurable_snd, hP, Measure.map_snd_prod]
    simp
  have key : ∀ (t : Fin (T + 1)) (y : X),
      (fun m : Flow T X => ((m t : Meas X) : X → ℝ) y) =ᵐ[ρ₂] fun m => (S t y m).toReal := by
    intro t y
    have hf : Measurable (fun m : Flow T X => ((m t : Meas X) : X → ℝ) y) :=
      (measurable_pi_apply y).comp (measurable_subtype_coe.comp (measurable_pi_apply t))
    have hg : Measurable (fun m => (S t y m).toReal) := (hSm t y).ennreal_toReal
    have hfb : ∀ m : Flow T X, ‖((m t : Meas X) : X → ℝ) y‖ ≤ 1 := fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (meas_nonneg _ _)]; exact meas_le_one _ _
    have hgb : ∀ m, ‖(S t y m).toReal‖ ≤ 1 := fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hSle t y m)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => (Integrable.of_bound hf.aestronglyMeasurable 1
        (Eventually.of_forall hfb)).integrableOn)
      (fun s _ _ => (Integrable.of_bound hg.aestronglyMeasurable 1
        (Eventually.of_forall hgb)).integrableOn) (fun B hB _ => ?_)
    -- left side: through (Con)
    have hCon := hsol.2 _ P R t y
    have hmle : MeasurableSpace.comap R.flow inferInstance ≤ (inferInstance : MeasurableSpace (OmC T X G)) :=
      R.measurable_flow.comap_le
    have hEm : MeasurableSet {ω : OmC T X G | R.state ω t = y} :=
      ((measurable_pi_apply t).comp R.measurable_state) (measurableSet_singleton y)
    have hind : Integrable ({ω : OmC T X G | R.state ω t = y}.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hEm
    have hsB : MeasurableSet[MeasurableSpace.comap R.flow inferInstance] (R.flow ⁻¹' B) :=
      ⟨B, hB, rfl⟩
    have hL : ∫ m in B, ((m t : Meas X) : X → ℝ) y ∂ρ₂ = P.real ({ω | R.state ω t = y} ∩ R.flow ⁻¹' B) := by
      rw [← hflowmap, setIntegral_map hB (by rw [hflowmap]; exact hf.aestronglyMeasurable)
        (by fun_prop)]
      change ∫ ω in R.flow ⁻¹' B, ((R.flow ω t : Meas X) : X → ℝ) y ∂P = _
      have h1 : ∫ ω in R.flow ⁻¹' B, ((R.flow ω t : Meas X) : X → ℝ) y ∂P =
          ∫ ω in R.flow ⁻¹' B, (condExp (MeasurableSpace.comap R.flow inferInstance) P
            ({ω | R.state ω t = y}.indicator (fun _ => (1 : ℝ)))) ω ∂P :=
        setIntegral_congr_ae (hmle _ hsB) (hCon.mono fun ω h _ => h)
      rw [h1,
        setIntegral_condExp hmle hind hsB, integral_indicator hEm,
        Measure.restrict_restrict hEm, setIntegral_const, smul_eq_mul, mul_one]
    -- right side: Fubini
    have hR : P ({ω | R.state ω t = y} ∩ R.flow ⁻¹' B) = ∫⁻ m in B, S t y m ∂ρ₂ := by
      have hmeas : MeasurableSet ({ω | R.state ω t = y} ∩ R.flow ⁻¹' B) :=
        hEm.inter (R.measurable_flow hB)
      rw [hP, Measure.prod_apply_symm hmeas]
      have hslice : ∀ p : Strat T X G × Flow T X,
          (m₀.prod (Measure.pi fun _ : Fin T => (volume : Measure I)))
            ((fun x => (x, p)) ⁻¹' ({ω | R.state ω t = y} ∩ R.flow ⁻¹' B)) =
          B.indicator (fun _ => 1) p.2 * piRec M m₀ p.2 p.1 t.1 y := by
        intro p
        by_cases hpB : p.2 ∈ B
        · rw [Set.indicator_of_mem hpB, one_mul, ← stateC_law M hΨ m₀ p t.1 t.2 y]
          congr 1
          ext q
          simp [R, realC, hpB]
        · rw [Set.indicator_of_notMem hpB, zero_mul]
          have : (fun x => (x, p)) ⁻¹' ({ω | R.state ω t = y} ∩ R.flow ⁻¹' B) = ∅ := by
            ext q
            simp [R, realC, hpB]
          rw [this, measure_empty]
      simp_rw [hslice]
      have hH : Measurable (fun p : Strat T X G × Flow T X =>
          B.indicator (fun _ => (1 : ENNReal)) p.2 * piRec M m₀ p.2 p.1 t.1 y) :=
        ((measurable_const.indicator hB).comp measurable_snd).mul
          (measurable_piRec_pair M hΨ m₀ t.1 y)
      calc ∫⁻ p, B.indicator (fun _ => (1 : ENNReal)) p.2 * piRec M m₀ p.2 p.1 t.1 y ∂ρ
          = ∫⁻ p, B.indicator (fun _ => (1 : ENNReal)) p.2 * piRec M m₀ p.2 p.1 t.1 y
              ∂((ρ₂ ⊗ₘ ρ₁).map Prod.swap) := by rw [← hρ₁]
        _ = ∫⁻ a, B.indicator (fun _ => (1 : ENNReal)) a.1 * piRec M m₀ a.1 a.2 t.1 y
              ∂(ρ₂ ⊗ₘ ρ₁) := lintegral_map hH measurable_swap
        _ = ∫⁻ m, ∫⁻ φ, B.indicator (fun _ => (1 : ENNReal)) m * piRec M m₀ m φ t.1 y ∂(ρ₁ m)
              ∂ρ₂ := Measure.lintegral_compProd (hH.comp measurable_swap)
        _ = ∫⁻ m in B, S t y m ∂ρ₂ := by
          rw [← lintegral_indicator hB]
          congr 1
          funext m
          rw [lintegral_fintype]
          by_cases hmB : m ∈ B
          · simp only [Set.indicator_of_mem hmB, one_mul, S]
            exact Finset.sum_congr rfl fun φ _ => mul_comm _ _
          · simp [Set.indicator_of_notMem hmB]
    rw [hL, measureReal_def, hR, integral_toReal (hSm t y).aemeasurable.restrict
      (Eventually.of_forall fun m => lt_of_le_of_lt (hSle t y m) ENNReal.one_lt_top)]
  have hall : ∀ᵐ m ∂ρ₂, ∀ (t : Fin (T + 1)) (y : X),
      ((m t : Meas X) : X → ℝ) y = (S t y m).toReal := by
    rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro y; exact key t y
  filter_upwards [hall] with m hm
  intro t y
  rw [hm t y]
  simp only [S, Set.preimage_id]
  rw [ENNReal.toReal_sum fun φ _ => ENNReal.mul_ne_top (measure_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (piRec_le_one M hΨ m₀ m φ _ y))]

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/E614.lean =====


namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace S] {N : ℕ} [NeZero N]

theorem integrable_costAct [Nonempty X] (M : Model T X G) (hΨ : M.PsiMeasurable) (hA3 : M.A3)
    (hN : 2 ≤ N) (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
    [IsProbabilityMeasure lam] (A : S → Strat T X G) (hA : Measurable A) (g : Dev T X G S N)
    (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) :
    Integrable (costAct M A g) (PTh m₀ lam N) := by
  obtain ⟨B, hB, hfB, hFB⟩ := A3_bound M hA3
  have hm : Measurable (costAct M A g) := by
    have : costAct M A g = fun θ => costOfPath M (fun p s => (empOthers (p s) 0).1)
        (xact M A g θ) (devOf g θ) := funext fun θ => costAct_eq M A g θ
    rw [this]
    exact measurable_costOfPath M hN _ _ _ (measurable_xact M hΨ hN A hA g hg)
      (measurable_devOf hN g hg)
  refine Integrable.of_bound hm.aestronglyMeasurable ((T + 1) * B)
    (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, costAct_eq]
  exact abs_costOfPath_le M B hfB hFB _ _ _

theorem integrable_costHat [Nonempty X] (M : Model T X G) (hΨ : M.PsiMeasurable) (hA3 : M.A3)
    (hN : 2 ≤ N) (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S)
    [IsProbabilityMeasure lam] (m : Flow T X) (A : S → Strat T X G) (hA : Measurable A)
    (g : Dev T X G S N) (hg : ∀ t, Measurable (fun q : I × S => g t q.1 q.2)) :
    Integrable (costHat M m A g) (PTh m₀ lam N) := by
  obtain ⟨B, hB, hfB, hFB⟩ := A3_bound M hA3
  have hm : Measurable (costHat M m A g) := by
    have : costHat M m A g = fun θ => costOfPath M (fun _ s => m s)
        (xhat M m A g θ) (devOf g θ) := funext fun θ => costHat_eq M m A g θ
    rw [this]
    exact measurable_costOfPath M hN _ _ _ (measurable_xhat M hΨ hN m A hA g hg)
      (measurable_devOf hN g hg)
  refine Integrable.of_bound hm.aestronglyMeasurable ((T + 1) * B)
    (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, costHat_eq]
  exact abs_costOfPath_le M B hfB hFB _ _ _

/-- In a realization of the `ι`-modification, the deviation is the suggestion, a.s. -/
theorem dev_eq_sugg_of_iota (M : Model T X G) (hN : 2 ≤ N) (mN : Measure (Fin N → X))
    (γ : Measure (Fin N → ProgN T X G (N - 1))) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (R : NRealization M N 0 mN γ (iotaN (γ.map (fun φ => φ 0))) P) :
    ∀ᵐ ω ∂P, R.dev ω = R.sugg ω 0 := by
  haveI : ∀ t : Fin T, Countable (CompN T X G (N - 1) t) := fun t =>
    countable_compN (N - 1) (by omega) t
  have hD : MeasurableSet {q : ProgN T X G (N - 1) × ProgN T X G (N - 1) | q.1 = q.2} := by
    have : {q : ProgN T X G (N - 1) × ProgN T X G (N - 1) | q.1 = q.2} =
        ⋃ a, ({a} ×ˢ {a} : Set (ProgN T X G (N - 1) × ProgN T X G (N - 1))) := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨q.2, h, rfl⟩
      · rintro ⟨a, h1, h2⟩; rw [h1, h2]
    rw [this]
    exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (measurableSet_singleton a)
  have hm : Measurable (fun ω => (R.sugg ω 0, R.dev ω)) :=
    ((measurable_pi_apply 0).comp R.measurable_sugg).prodMk R.measurable_dev
  have h0 : P ((fun ω => (R.sugg ω 0, R.dev ω)) ⁻¹'
      {q : ProgN T X G (N - 1) × ProgN T X G (N - 1) | q.1 = q.2}ᶜ) = 0 := by
    rw [← Measure.map_apply hm hD.compl, R.dev_law]
    unfold iotaN
    rw [Measure.map_apply (f := fun φ : ProgN T X G (N - 1) => (φ, φ)) (by fun_prop) hD.compl]
    have : (fun φ : ProgN T X G (N - 1) => (φ, φ)) ⁻¹'
        {q : ProgN T X G (N - 1) × ProgN T X G (N - 1) | q.1 = q.2}ᶜ = ∅ := by
      ext; simp
    rw [this, measure_empty]
  rw [ae_iff]
  convert h0 using 2
  ext ω
  simp [eq_comm]

/-- The suggestion-following deviation as a `DevH`. -/
def hFollow : DevH T X G N := fun t q => q.1 t

theorem cost_rep_follow [Nonempty X] (M : Model T X G) (hΨ : M.PsiMeasurable) (hN : 2 ≤ N)
    (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure (Strat T X G))
    [IsProbabilityMeasure lam] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (R : NRealization M N 0 (Measure.pi fun _ : Fin N => m₀)
      (liftSugg (Measure.pi fun _ : Fin N => lam))
      (iotaN ((liftSugg (Measure.pi fun _ : Fin N => lam)).map (fun φ => φ 0))) P) :
    R.cost = ∫ θ, costAct M id (gFollow (N := N)) θ ∂(PTh m₀ lam N) := by
  haveI : ∀ t : Fin T, Countable (CompN T X G (N - 1) t) := fun t =>
    countable_compN (N - 1) (by omega) t
  have hh : ∀ t, Measurable ((hFollow (T := T) (X := X) (G := G) (N := N)) t) := fun t =>
    (measurable_pi_apply t).comp measurable_fst
  have hdev : ∀ᵐ ω ∂P, ∀ t, R.dev ω t = hFollow t (R.sugg ω 0, R.coin ω t) := by
    filter_upwards [dev_eq_sugg_of_iota M hN _ _ P R] with ω hω t
    rw [hω]
    rfl
  rw [rep M hΨ hN _ _ _ P R hFollow hh hdev]
  unfold liftSugg
  have hf : Measurable (fun (φs : Fin N → Strat T X G) (j : Fin N) =>
      (embN (φs j) : ProgN T X G (N - 1))) := measurable_of_countable _
  rw [QN_map _ _ _ hf, integral_map
    (measurable_id.prodMap (measurable_id.prodMap (measurable_id.prodMap hf))).aemeasurable
    (measurable_KH M hΨ hN hFollow hh).aestronglyMeasurable]
  unfold PTh
  congr 1
  funext θ
  exact KH_emb M id hFollow θ

/-- (6.14) for a consistent flow. -/
theorem tendsto_cost_follow [Nonempty X] [Nonempty G] (M : Model T X G) (hΨ : M.PsiMeasurable)
    (hA2 : M.A2) (hA3 : M.A3) (m₀ : Measure X) [IsProbabilityMeasure m₀] (m : Flow T X)
    (lam : Measure (Strat T X G)) [IsProbabilityMeasure lam]
    (hcons : Consistent M m₀ lam m id)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (R : ∀ n, NRealization M (n + 2) 0 (Measure.pi fun _ : Fin (n + 2) => m₀)
      (liftSugg (Measure.pi fun _ : Fin (n + 2) => lam))
      (iotaN ((liftSugg (Measure.pi fun _ : Fin (n + 2) => lam)).map (fun φ => φ 0))) (P n))
    (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (Rl : MFGRealization M m₀ (lam.prod (Measure.dirac m)) iotaMFG Pl) :
    Tendsto (fun n => (R n).cost) atTop (𝓝 Rl.cost) := by
  have hcore := frozen_flow_cost_gap M hΨ hA2 hA3 m₀ lam m id measurable_id hcons
    (fun n => gFollow (N := n + 2)) (fun n t => measurable_gFollow t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hcore
  rw [cost_rep_follow M hΨ (by omega) m₀ lam (P n) (R n),
    mfg_cost_follow M hΨ hA3 (N := n + 2) (by omega) m₀ m lam Pl Rl, Real.norm_eq_abs,
    ← integral_sub (integrable_costAct M hΨ hA3 (by omega) m₀ lam id measurable_id _
      (fun t => measurable_gFollow t))
      (integrable_costHat M hΨ hA3 (by omega) m₀ lam m id measurable_id _
      (fun t => measurable_gFollow t))]
  exact abs_integral_le_integral_abs

end ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology ProgCorrMFG.Approx
  ProgCorrMFG.Approx.Cpl

theorem eq_6_14_sol {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype G] [Nonempty G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G]
    (M : Model T X G) (hΨ : M.PsiMeasurable) (hA1 : M.A1) (hA2 : M.A2) (hA3 : M.A3)
    (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hsol : IsCorrelatedSolution M m₀ ρ) (hR1 : R1 ρ) (hR2 : R2 ρ)
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap) :
    ∀ᵐ m ∂(ρ.map Prod.snd),
      ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
        [∀ n, IsProbabilityMeasure (P n)]
        (R : ∀ n, NRealization M (n + 2) 0 (Measure.pi fun _ : Fin (n + 2) => m₀)
          (liftSugg (Measure.pi fun _ : Fin (n + 2) => ρ₁ m))
          (iotaN ((liftSugg (Measure.pi fun _ : Fin (n + 2) => ρ₁ m)).map (fun φ => φ 0))) (P n))
        (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
        (Rl : MFGRealization M m₀ ((ρ₁ m).prod (Measure.dirac m)) iotaMFG Pl),
        Tendsto (fun n => (R n).cost) atTop (𝓝 Rl.cost) := by
  filter_upwards [consistent_ae M hΨ m₀ ρ hsol ρ₁ hρ₁] with m hcons
  intro Ω _ P _ R Ωl _ Pl _ Rl
  exact tendsto_cost_follow M hΨ hA2 hA3 m₀ m (ρ₁ m) hcons Ω P R Ωl Pl Rl

-- ===== Solutions/Cpl/E63a.lean =====


/-! Infrastructure for (6.3): factorization of the deviation, suggestions generated from seeds
via (R2), measurability in the flow, and the representation of the `N`-player cost. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

instance instDMSCompN {T : ℕ} {X G : Type} [Fintype X] (n : ℕ) (t : Fin T) :
    DiscreteMeasurableSpace (CompN T X G n t) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

/-- The deviation of a realization is `h_t(Φ_0, ϑ_t)` for measurable maps `h_t`. -/
theorem dev_factor [Nonempty G] (M : Model T X G) (hN : 2 ≤ N) (mN : Measure (Fin N → X))
    (γ : Measure (Fin N → ProgN T X G (N - 1)))
    (γ' : Measure (ProgN T X G (N - 1) × ProgN T X G (N - 1)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (R : NRealization M N 0 mN γ γ' P) :
    ∃ h : DevH T X G N, (∀ t, Measurable (h t)) ∧
      ∀ ω t, R.dev ω t = h t (R.sugg ω 0, R.coin ω t) := by
  haveI : ∀ t : Fin T, Countable (CompN T X G (N - 1) t) := fun t =>
    countable_compN (N - 1) (by omega) t
  haveI : ∀ t : Fin T, Nonempty (CompN T X G (N - 1) t) := fun t =>
    ⟨embN (fun _ _ => Classical.arbitrary G) t⟩
  have := fun t => (R.dev_adapted t).exists_eq_measurable_comp
  choose h hh he using this
  exact ⟨h, hh, fun ω t => congrFun (he t) ω⟩

/-- The strategy generated by the seed `z` along the flow `m` through (R2). -/
def Aal (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G)) (m : Flow T X) (z : I) :
    Strat T X G :=
  fun t => α t z (histSucc m t)

theorem measurable_histSucc (t : Fin T) :
    Measurable (fun m : Flow T X => histSucc m t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem measurable_Aal (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G))
    (hα : ∀ t, Measurable (fun p : I × (Fin (t.1 + 2) → Meas X) => α t p.1 p.2)) :
    Measurable (fun q : I × Flow T X => Aal α q.2 q.1) := by
  apply measurable_pi_lambda
  intro t
  exact (hα t).comp (measurable_fst.prodMk ((measurable_histSucc t).comp measurable_snd))

theorem genPath_param {Θ C Y : Type} (x₀ : Θ → Y) (S : C → Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (θ : Θ) (c : C) (k : ℕ) :
    genPath (fun q : Θ × C => x₀ q.1) (fun t q p => S q.2 t q.1 p) (θ, c) k =
      genPath x₀ (S c) θ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [genPath, ih]

theorem gen_param {Θ C Y : Type} (x₀ : Θ → Y) (S : C → Fin T → Θ → (Fin (T + 1) → Y) → Y)
    (θ : Θ) (c : C) :
    gen (fun q : Θ × C => x₀ q.1) (fun t q p => S q.2 t q.1 p) (θ, c) = gen x₀ (S c) θ :=
  genPath_param x₀ S θ c T

variable (M : Model T X G) (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G))

/-- The hatted process as a function of the primitive variables and the flow. -/
noncomputable def xhatJ (h : DevH T X G N) (q : Th T X I N × Flow T X) : Fin (T + 1) → Fin N → X :=
  xhat M q.2 (Aal α q.2) (gOf (Aal α q.2) h) q.1

noncomputable def costHatJ (h : DevH T X G N) (q : Th T X I N × Flow T X) : ℝ :=
  costHat M q.2 (Aal α q.2) (gOf (Aal α q.2) h) q.1

noncomputable def costActJ (h : DevH T X G N) (q : Th T X I N × Flow T X) : ℝ :=
  costAct M (Aal α q.2) (gOf (Aal α q.2) h) q.1

variable (hα : ∀ t, Measurable (fun p : I × (Fin (t.1 + 2) → Meas X) => α t p.1 p.2))
include hα

theorem measurable_ctrlJ (hN : 2 ≤ N) (h : DevH T X G N) (hh : ∀ t, Measurable (h t))
    (t : Fin T) (j : Fin N) :
    Measurable (fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
      ctrl (Aal α r.1.2) (gOf (Aal α r.1.2) h) t r.1.1 r.2 j) := by
  haveI : Countable (CompN T X G (N - 1) t) := countable_compN (N - 1) (by omega) t
  have hA := measurable_Aal α hα
  have hemb : Measurable (fun φ : Strat T X G => (embN φ : ProgN T X G (N - 1))) :=
    measurable_of_countable _
  unfold ctrl gOf
  split_ifs
  · have hev : Measurable (fun r : CompN T X G (N - 1) t × (Fin (T + 1) → Fin N → X) =>
        r.1.1 (fun s => r.2 s 0) (fun s => empOthers (r.2 s) 0)) :=
      measurable_from_prod_countable_left (fun _ => measurable_from_top)
    refine hev.comp (f := fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
      (h t (embN (Aal α r.1.2 (r.1.1.2.2.2 0)), r.1.1.2.2.1 t), r.2))
      (Measurable.prodMk ?_ measurable_snd)
    refine (hh t).comp (Measurable.prodMk ?_ (by fun_prop))
    exact hemb.comp (hA.comp (f := fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
      (r.1.1.2.2.2 0, r.1.2)) (by fun_prop))
  · exact (measurable_strat_eval t).comp
      (f := fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
        (Aal α r.1.2 (r.1.1.2.2.2 j), r.2 t.castSucc j))
      ((hA.comp (f := fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
        (r.1.1.2.2.2 j, r.1.2)) (by fun_prop)).prodMk (by fun_prop))

theorem measurable_xhatJ (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (h : DevH T X G N)
    (hh : ∀ t, Measurable (h t)) : Measurable (xhatJ M α h) := by
  have e : xhatJ M α h = gen (fun q : Th T X I N × Flow T X => q.1.2.1)
      (fun t q p => stepHat M q.2 (Aal α q.2) (gOf (Aal α q.2) h) t q.1 p) := by
    funext q
    exact (gen_param (fun θ : Th T X I N => θ.2.1)
      (fun m => stepHat M m (Aal α m) (gOf (Aal α m) h)) q.1 q.2).symm
  rw [e]
  refine measurable_gen _ _ (by fun_prop) (fun t => ?_)
  apply measurable_pi_lambda
  intro j
  have hm : Measurable (fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
      (if j = 0 then r.1.2 t.castSucc else (empOthers (r.2 t.castSucc) j).1)) := by
    split_ifs
    · fun_prop
    · exact (measurable_emp_path j t.castSucc).comp measurable_snd
  exact (hΨ t).comp (f := fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
    (r.2 t.castSucc j, (if j = 0 then r.1.2 t.castSucc else (empOthers (r.2 t.castSucc) j).1),
      ctrl (Aal α r.1.2) (gOf (Aal α r.1.2) h) t r.1.1 r.2 j, r.1.1.1 t j))
    ((by fun_prop : Measurable fun r : (Th T X I N × Flow T X) × (Fin (T + 1) → Fin N → X) =>
      r.2 t.castSucc j).prodMk
      (hm.prodMk ((measurable_ctrlJ α hα hN h hh t j).prodMk (by fun_prop))))

theorem measurable_costHatJ [Nonempty X] (hΨ : M.PsiMeasurable) (hA3 : M.A3) (hN : 2 ≤ N)
    (h : DevH T X G N) (hh : ∀ t, Measurable (h t)) : Measurable (costHatJ M α h) := by
  obtain ⟨hfm, hFm, -⟩ := costsRegular_of_A3 M hA3
  have hx := measurable_xhatJ M α hα hΨ hN h hh
  have hf : ∀ t : Fin T, Measurable (fun q : Meas X × (X × G) => M.f t q.2.1 q.1 q.2.2) :=
    fun t => measurable_from_prod_countable_left (fun y => hfm t y.1 y.2)
  have hF : Measurable (fun q : Meas X × X => M.F q.2 q.1) :=
    measurable_from_prod_countable_left (fun y => hFm y)
  unfold costHatJ costHat
  refine Measurable.add (Finset.measurable_sum _ fun t _ => ?_) ?_
  · have hc := (measurable_ctrlJ α hα hN h hh t 0).comp
      (f := fun q : Th T X I N × Flow T X => (q, xhatJ M α h q)) (measurable_id.prodMk hx)
    exact (hf t).comp (f := fun q : Th T X I N × Flow T X =>
      (q.2 t.castSucc, (xhatJ M α h q t.castSucc 0,
        ctrl (Aal α q.2) (gOf (Aal α q.2) h) t q.1 (xhatJ M α h q) 0)))
      ((by fun_prop : Measurable fun q : Th T X I N × Flow T X => q.2 t.castSucc).prodMk
        (((measurable_pi_apply 0).comp ((measurable_pi_apply t.castSucc).comp hx)).prodMk hc))
  · exact hF.comp (f := fun q : Th T X I N × Flow T X =>
      (q.2 (Fin.last T), xhatJ M α h q (Fin.last T) 0))
      ((by fun_prop : Measurable fun q : Th T X I N × Flow T X => q.2 (Fin.last T)).prodMk
        ((measurable_pi_apply 0).comp ((measurable_pi_apply (Fin.last T)).comp hx)))

theorem costActJ_eq (h : DevH T X G N) (q : Th T X I N × Flow T X) :
    costActJ M α h q = KH M h (embTh (Aal α q.2) q.1) :=
  (KH_emb M (Aal α q.2) h q.1).symm

theorem measurable_costActJ (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (h : DevH T X G N)
    (hh : ∀ t, Measurable (h t)) : Measurable (costActJ M α h) := by
  have hA := measurable_Aal α hα
  have hemb : Measurable (fun φ : Strat T X G => (embN φ : ProgN T X G (N - 1))) :=
    measurable_of_countable _
  have e : costActJ M α h = fun q => KH M h (embTh (Aal α q.2) q.1) :=
    funext (costActJ_eq M α hα h)
  rw [e]
  refine (measurable_KH M hΨ hN h hh).comp ?_
  unfold embTh
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
    (Measurable.prodMk (by fun_prop) ?_))
  apply measurable_pi_lambda
  intro j
  exact hemb.comp (hA.comp (f := fun q : Th T X I N × Flow T X => (q.1.2.2.2 j, q.2))
    (by fun_prop))

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/E63b.lean =====


/-! The `N`-player cost under a deviation as an integral over flows, and consistency of the
seed-generated suggestions. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

theorem assoc4 {A B C D E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace E] (μA : Measure A) (μB : Measure B) (μC : Measure C)
    (μD : Measure D) (ν : Measure E) [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD]
    [SFinite ν] :
    ((μA.prod (μB.prod (μC.prod μD))).prod ν).map
        (fun q => (q.1.1, (q.1.2.1, (q.1.2.2.1, (q.1.2.2.2, q.2))))) =
      μA.prod (μB.prod (μC.prod (μD.prod ν))) := by
  have e1 : ((μA.prod (μB.prod (μC.prod μD))).prod ν).map MeasurableEquiv.prodAssoc =
      μA.prod ((μB.prod (μC.prod μD)).prod ν) := Measure.prodAssoc_prod
  have e2 : (μA.prod ((μB.prod (μC.prod μD)).prod ν)).map
      (Prod.map id MeasurableEquiv.prodAssoc) = μA.prod (μB.prod ((μC.prod μD).prod ν)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
      Measure.prodAssoc_prod]
  have e3 : (μA.prod (μB.prod ((μC.prod μD).prod ν))).map
      (Prod.map id (Prod.map id MeasurableEquiv.prodAssoc)) =
      μA.prod (μB.prod (μC.prod (μD.prod ν))) := by
    rw [← Measure.map_prod_map _ _ measurable_id
        (measurable_id.prodMap (MeasurableEquiv.measurable _)),
      ← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
      Measure.map_id, Measure.prodAssoc_prod]
  rw [← e3, ← e2, ← e1, Measure.map_map (measurable_id.prodMap (MeasurableEquiv.measurable _))
    (MeasurableEquiv.measurable _), Measure.map_map
    (measurable_id.prodMap (measurable_id.prodMap (MeasurableEquiv.measurable _)))
    ((measurable_id.prodMap (MeasurableEquiv.measurable _)).comp (MeasurableEquiv.measurable _))]
  rfl

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

theorem QN_map' {L : Type} [MeasurableSpace L] (mN : Measure (Fin N → X)) [SFinite mN]
    (lam : Measure L) [SFinite lam] (f : L → Fin N → ProgN T X G (N - 1)) (hf : Measurable f) :
    QN mN (lam.map f) =
      ((Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)).prod
        (mN.prod ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod lam))).map
        (Prod.map id (Prod.map id (Prod.map id f))) := by
  unfold QN
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (measurable_id.prodMap hf)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hf),
    ← Measure.map_prod_map _ _ measurable_id hf]
  simp only [Measure.map_id]

variable (M : Model T X G) (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G))
  (hα : ∀ t, Measurable (fun p : I × (Fin (t.1 + 2) → Meas X) => α t p.1 p.2))
include hα

/-- The cost of a realization with deviation `h(Φ_0, ϑ_t)` and suggestion law `γ^N`, as an
integral over the canonical space and the flow. -/
theorem cost_rep_dev [Nonempty X] [Nonempty G] (hΨ : M.PsiMeasurable) (hN : 2 ≤ N)
    (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hαρ : ρ = ((volume : Measure I).prod (ρ.map Prod.snd)).map
      (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t)), p.2)))
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap)
    (γ' : Measure (ProgN T X G (N - 1) × ProgN T X G (N - 1)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (R : NRealization M N 0 (Measure.pi fun _ : Fin N => m₀)
      (liftSugg (gammaN (ρ.map Prod.snd) ρ₁ N)) γ' P)
    (h : DevH T X G N) (hh : ∀ t, Measurable (h t))
    (hdev : ∀ ω t, R.dev ω t = h t (R.sugg ω 0, R.coin ω t)) :
    R.cost = ∫ q, costActJ M α h q ∂((PTh m₀ (volume : Measure I) N).prod (ρ.map Prod.snd)) := by
  haveI : IsProbabilityMeasure (ρ.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  rw [rep M hΨ hN _ _ _ P R h hh (Eventually.of_forall hdev)]
  have hF : Measurable (fun p : (Fin N → I) × Flow T X => fun j => Aal α p.2 (p.1 j)) := by
    apply measurable_pi_lambda
    intro j
    exact (measurable_Aal α hα).comp (f := fun p : (Fin N → I) × Flow T X => (p.1 j, p.2))
      (by fun_prop)
  have hg : gammaN (ρ.map Prod.snd) ρ₁ N =
      ((Measure.pi fun _ : Fin N => (volume : Measure I)).prod (ρ.map Prod.snd)).map
        (fun p : (Fin N → I) × Flow T X => fun j => Aal α p.2 (p.1 j)) := by
    refine (ProgCorrMFG.Approx.remark_6_3 ρ α hα hαρ ρ₁ hρ₁ N _
      ((Measure.pi fun _ : Fin N => (volume : Measure I)).prod (ρ.map Prod.snd)) Prod.fst Prod.snd
      measurable_fst measurable_snd ?_).symm
    have : (fun ω : (Fin N → I) × Flow T X => (ω.1, ω.2)) = id := rfl
    rw [this, Measure.map_id]
  have hemb : Measurable (fun (φs : Fin N → Strat T X G) (j : Fin N) =>
      (embN (φs j) : ProgN T X G (N - 1))) := measurable_of_countable _
  unfold liftSugg
  rw [hg, Measure.map_map hemb hF, QN_map' _ _ _ (hemb.comp hF)]
  have hKH := measurable_KH M hΨ hN h hh
  rw [integral_map (measurable_id.prodMap (measurable_id.prodMap (measurable_id.prodMap
    (hemb.comp hF)))).aemeasurable hKH.aestronglyMeasurable]
  rw [← assoc4, integral_map (by fun_prop)
    (f := fun x => KH M h (Prod.map id (Prod.map id (Prod.map id
      ((fun (φs : Fin N → Strat T X G) (j : Fin N) => (embN (φs j) : ProgN T X G (N - 1))) ∘
        fun p : (Fin N → I) × Flow T X => fun j => Aal α p.2 (p.1 j)))) x))
    (hKH.comp (measurable_id.prodMap (measurable_id.prodMap (measurable_id.prodMap
      (hemb.comp hF))))).aestronglyMeasurable]
  unfold PTh
  congr 1
  funext q
  exact (costActJ_eq M α hα h q).symm

/-- For `ρ₂`-a.e. flow the seed-generated suggestions have the law `ρ₁(· | m)`. -/
theorem seed_law_ae (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hαρ : ρ = ((volume : Measure I).prod (ρ.map Prod.snd)).map
      (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t)), p.2)))
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap) :
    ∀ᵐ m ∂(ρ.map Prod.snd), ∀ φ : Strat T X G,
      (volume : Measure I) (Aal α m ⁻¹' {φ}) = ρ₁ m {φ} := by
  set ρ₂ := ρ.map Prod.snd with hρ₂
  haveI : IsProbabilityMeasure ρ₂ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hA := measurable_Aal α hα
  rw [ae_all_iff]
  intro φ
  have hS : MeasurableSet {q : Flow T X × I | Aal α q.1 q.2 = φ} :=
    (hA.comp measurable_swap) (measurableSet_singleton φ)
  have hf : Measurable (fun m : Flow T X => (volume : Measure I) (Aal α m ⁻¹' {φ})) :=
    measurable_measure_prodMk_left hS
  have hg : Measurable (fun m : Flow T X => ρ₁ m {φ}) :=
    Kernel.measurable_coe ρ₁ (measurableSet_singleton φ)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hf.aemeasurable hg.aemeasurable
    (fun B hB _ => ?_)
  have hE : MeasurableSet ({φ} ×ˢ B : Set (Strat T X G × Flow T X)) :=
    (measurableSet_singleton φ).prod hB
  have hF : Measurable (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t) : Strat T X G),
      p.2)) := (measurable_Aal α hα).prodMk measurable_snd
  have h1 : ρ ({φ} ×ˢ B) = ∫⁻ m in B, (volume : Measure I) (Aal α m ⁻¹' {φ}) ∂ρ₂ := by
    calc ρ ({φ} ×ˢ B) = (((volume : Measure I).prod ρ₂).map
          (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t) : Strat T X G), p.2)))
            ({φ} ×ˢ B) := by rw [← hαρ]
      _ = ∫⁻ m in B, (volume : Measure I) (Aal α m ⁻¹' {φ}) ∂ρ₂ := by
        rw [Measure.map_apply hF hE, Measure.prod_apply_symm (hF hE), ← lintegral_indicator hB]
        congr 1
        funext m
        by_cases hm : m ∈ B
        · rw [Set.indicator_of_mem hm]
          refine congrArg _ ?_
          ext z
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hm, and_true]
          rfl
        · rw [Set.indicator_of_notMem hm]
          have : (fun z : I => (z, m)) ⁻¹' ((fun p : I × Flow T X =>
              ((fun t => α t p.1 (histSucc p.2 t) : Strat T X G), p.2)) ⁻¹' ({φ} ×ˢ B)) = ∅ := by
            ext z; simp [hm]
          rw [this, measure_empty]
  have h2 : ρ ({φ} ×ˢ B) = ∫⁻ m in B, ρ₁ m {φ} ∂ρ₂ := by
    calc ρ ({φ} ×ˢ B) = ((ρ₂ ⊗ₘ ρ₁).map Prod.swap) ({φ} ×ˢ B) := by rw [← hρ₁]
      _ = ∫⁻ m in B, ρ₁ m {φ} ∂ρ₂ := by
        rw [Measure.map_apply measurable_swap hE, Measure.compProd_apply (measurable_swap hE),
          ← lintegral_indicator hB]
        congr 1
        funext m
        by_cases hm : m ∈ B
        · rw [Set.indicator_of_mem hm]
          refine congrArg _ ?_
          ext φ'
          simp [hm]
        · rw [Set.indicator_of_notMem hm]
          have : Prod.mk m ⁻¹' (Prod.swap ⁻¹' ({φ} ×ˢ B)) = (∅ : Set (Strat T X G)) := by
            ext φ'; simp [hm]
          rw [this, measure_empty]
  rw [← h1, h2]

/-- Consistency for the seed-generated suggestions. -/
theorem consistent_seed_ae (hΨ : M.PsiMeasurable) (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hsol : IsCorrelatedSolution M m₀ ρ)
    (hαρ : ρ = ((volume : Measure I).prod (ρ.map Prod.snd)).map
      (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t)), p.2)))
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap) :
    ∀ᵐ m ∂(ρ.map Prod.snd), Consistent M m₀ (volume : Measure I) m (Aal α m) := by
  filter_upwards [consistent_ae M hΨ m₀ ρ hsol ρ₁ hρ₁, seed_law_ae α hα ρ hαρ ρ₁ hρ₁]
    with m hc hl
  intro t y
  rw [← hc t y]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [hl φ, Set.preimage_id]

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/E63c.lean =====


/-! Resampling the primitive variables of player `0` preserves the canonical law. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

theorem mp_zip {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem mp_update {δ : Type} [Fintype δ] [DecidableEq δ] {E : δ → Type}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : δ) :
    MeasurePreserving (fun p : (∀ j, E j) × E i => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable (fun p : (∀ j, E j) × E i => Function.update p.1 i p.2) :=
    measurable_update' (a := i)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs),
    lintegral_prod (((fun p : (∀ j, E j) × E i => Function.update p.1 i p.2) ⁻¹' s).indicator 1)
      ((measurable_const.indicator (hm hs))).aemeasurable,
    ← lintegral_indicator_one hs,
    lintegral_pi_resample μ (s.indicator 1) (measurable_const.indicator hs) i]
  rfl

theorem mp_colUpd {T N : ℕ} [NeZero N] :
    MeasurePreserving (fun p : (Fin T → Fin N → I) × (Fin T → I) =>
        fun t => Function.update (p.1 t) 0 (p.2 t))
      ((Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)).prod
        (Measure.pi fun _ : Fin T => (volume : Measure I)))
      (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Fin N → I) I (Fin T)
    (fun _ => Measure.pi fun _ : Fin N => (volume : Measure I))
    (fun _ => (volume : Measure I))).symm
  have h2 := measurePreserving_pi (fun _ : Fin T => (Measure.pi fun _ : Fin N =>
      (volume : Measure I)).prod (volume : Measure I))
    (fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I))
    (f := fun _ (p : (Fin N → I) × I) => Function.update p.1 0 p.2)
    (fun _ => mp_update (fun _ : Fin N => (volume : Measure I)) 0)
  exact h2.comp h1

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

/-- Player `0`'s primitive variables: initial state, noises, seed. -/
abbrev U0 (T : ℕ) (X : Type) : Type := X × ((Fin T → I) × I)

noncomputable def muU (T : ℕ) (m₀ : Measure X) : Measure (U0 T X) :=
  m₀.prod ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod (volume : Measure I))

instance (m₀ : Measure X) [IsProbabilityMeasure m₀] : IsProbabilityMeasure (muU T m₀) := by
  unfold muU; infer_instance

/-- Replace player `0`'s primitive variables. -/
def Upd (q : Th T X I N × U0 T X) : Th T X I N :=
  (fun t => Function.update (q.1.1 t) 0 (q.2.2.1 t),
    (Function.update q.1.2.1 0 q.2.1, (q.1.2.2.1, Function.update q.1.2.2.2 0 q.2.2.2)))

theorem mp_Upd (m₀ : Measure X) [IsProbabilityMeasure m₀] :
    MeasurePreserving (Upd (T := T) (X := X) (N := N))
      ((PTh m₀ (volume : Measure I) N).prod (muU T m₀)) (PTh m₀ (volume : Measure I) N) := by
  set A := Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin N => (volume : Measure I)
  set B := Measure.pi fun _ : Fin N => m₀
  set C := Measure.pi fun _ : Fin T => (volume : Measure I)
  set D := Measure.pi fun _ : Fin N => (volume : Measure I)
  -- reorder player 0's variables: (x, (ξ, z)) ↦ (ξ, (x, z))
  have s1 : MeasurePreserving (fun u : U0 T X => (u.2.1, (u.1, u.2.2))) (muU T m₀)
      (C.prod (m₀.prod (volume : Measure I))) := by
    have a1 := (measurePreserving_prodAssoc m₀ C (volume : Measure I)).symm
    have a2 := (Measure.measurePreserving_swap (μ := m₀) (ν := C)).prod
      (MeasurePreserving.id (volume : Measure I))
    have a3 := measurePreserving_prodAssoc C m₀ (volume : Measure I)
    exact a3.comp (a2.comp a1)
  have s1' := (MeasurePreserving.id (PTh (T := T) m₀ (volume : Measure I) N)).prod s1
  have s2 := mp_zip A (B.prod (C.prod D)) C (m₀.prod (volume : Measure I))
  have s3 := (MeasurePreserving.id (A.prod C)).prod
    (mp_zip B (C.prod D) m₀ (volume : Measure I))
  have s4 := (MeasurePreserving.id (A.prod C)).prod ((MeasurePreserving.id (B.prod m₀)).prod
    (measurePreserving_prodAssoc C D (volume : Measure I)))
  have s5 := (mp_colUpd (T := T) (N := N)).prod
    ((mp_update (fun _ : Fin N => m₀) 0).prod ((MeasurePreserving.id C).prod
      (mp_update (fun _ : Fin N => (volume : Measure I)) 0)))
  have := s5.comp (s4.comp (s3.comp (s2.comp s1')))
  unfold PTh
  exact this

/-- Resampling identity. -/
theorem integral_resample (m₀ : Measure X) [IsProbabilityMeasure m₀] (F : Th T X I N → ℝ)
    (hF : Integrable F (PTh m₀ (volume : Measure I) N)) :
    ∫ θ, ∫ u, F (Upd (θ, u)) ∂(muU T m₀) ∂(PTh m₀ (volume : Measure I) N) =
      ∫ θ, F θ ∂(PTh m₀ (volume : Measure I) N) := by
  have hmp := mp_Upd (T := T) (N := N) m₀
  rw [← integral_prod (fun q => F (Upd q)) (hmp.integrable_comp_of_integrable hF)]
  rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable),
    hmp.map_eq]

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/E63d.lean =====


/-! (Opt) applied to the strategy modification induced by a deviation in the `N`-player game. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

variable (M : Model T X G) (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G))

/-- The dynamics of the other players, given player `0`'s path and the flow. -/
noncomputable def stepY (θ : Th T X I N) :
    Fin T → (Fin (T + 1) → X) × Flow T X → (Fin (T + 1) → Fin N → X) → (Fin N → X) :=
  fun t q p j => if j = 0 then q.1 t.succ else
    M.Ψ t (p t.castSucc j) (empOthers (p t.castSucc) j).1
      (Aal α q.2 (θ.2.2.2 j) t (p t.castSucc j)) (θ.1 t j)

noncomputable def Yf (θ : Th T X I N) (q : (Fin (T + 1) → X) × Flow T X) :
    Fin (T + 1) → Fin N → X :=
  gen (fun q : (Fin (T + 1) → X) × Flow T X => Function.update θ.2.1 0 (q.1 0)) (stepY M α θ) q

theorem stepY_nonAnt (θ : Th T X I N) : NonAntStep (stepY M α θ) := by
  intro t q p p' hp
  funext j
  simp only [stepY, hp t.castSucc le_rfl]

theorem Yf_congr (θ : Th T X I N) (q q' : (Fin (T + 1) → X) × Flow T X) (k : ℕ)
    (hq : ∀ s : Fin (T + 1), s.1 ≤ k → q.1 s = q'.1 s ∧ q.2 s = q'.2 s) :
    ∀ s : Fin (T + 1), s.1 ≤ k → Yf M α θ q s = Yf M α θ q' s := by
  unfold Yf
  refine gen_congr_le _ _ (stepY M α θ) (stepY M α θ) q q' k ?_ (fun s hs p => ?_)
  · simp only [(hq 0 (by simp)).1]
  · funext j
    simp only [stepY]
    split_ifs
    · exact (hq s.succ (by simp; omega)).1
    · have : histSucc q.2 s = histSucc q'.2 s := by
        funext i
        simp only [histSucc]
        exact (hq _ (by have := i.2; simp only [Fin.val_mk]; omega)).2
      simp only [Aal, this]

variable (hα : ∀ t, Measurable (fun p : I × (Fin (t.1 + 2) → Meas X) => α t p.1 p.2))
include hα

theorem measurable_Yf (hΨ : M.PsiMeasurable) (θ : Th T X I N) : Measurable (Yf M α θ) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine measurable_gen _ _ ?_ (fun t => ?_)
  · exact (measurable_of_countable (fun x : Fin (T + 1) → X => Function.update θ.2.1 0 (x 0))).comp
      measurable_fst
  · apply measurable_pi_lambda
    intro j
    unfold stepY
    split_ifs
    · fun_prop
    · exact (hΨ t).comp (f := fun r : ((Fin (T + 1) → X) × Flow T X) × (Fin (T + 1) → Fin N → X) =>
        (r.2 t.castSucc j, (empOthers (r.2 t.castSucc) j).1,
          Aal α r.1.2 (θ.2.2.2 j) t (r.2 t.castSucc j), θ.1 t j))
        ((by fun_prop : Measurable fun r : ((Fin (T + 1) → X) × Flow T X) ×
            (Fin (T + 1) → Fin N → X) => r.2 t.castSucc j).prodMk
          (((measurable_emp_path j t.castSucc).comp measurable_snd).prodMk
            (((measurable_strat_eval t).comp
              (f := fun r : ((Fin (T + 1) → X) × Flow T X) × (Fin (T + 1) → Fin N → X) =>
                (Aal α r.1.2 (θ.2.2.2 j), r.2 t.castSucc j))
              (((measurable_Aal α hα).comp
                (f := fun r : ((Fin (T + 1) → X) × Flow T X) × (Fin (T + 1) → Fin N → X) =>
                  (θ.2.2.2 j, r.1.2)) (by fun_prop)).prodMk (by fun_prop))).prodMk
              measurable_const)))

/-- The strategy modification induced by the deviation `h` and the other players' data `θ`. -/
noncomputable def wθ (hΨ : M.PsiMeasurable) (h : DevH T X G N) (θ : Th T X I N)
    (φ : Strat T X G) : Prog T X G := fun t =>
  ⟨fun x μ => (h t (embN φ, θ.2.2.1 t)).1 x (fun s => empOthers (Yf M α θ (x, μ) s) 0),
    by
      intro x x' μ μ' hxm
      apply (h t (embN φ, θ.2.2.1 t)).2
      intro s hs
      refine ⟨(hxm s hs).1, ?_⟩
      have := Yf_congr M α θ (x, μ) (x', μ') t.1 (fun s' hs' => hxm s' hs') s hs
      rw [this],
    by
      exact measurable_from_prod_countable_right (fun x =>
        (measurable_of_countable (fun e : Fin (T + 1) → Fin N → X =>
          (h t (embN φ, θ.2.2.1 t)).1 x (fun s => empOthers (e s) 0))).comp
          ((measurable_Yf M α hα hΨ θ).comp (measurable_const.prodMk measurable_id)))⟩

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/E63e.lean =====


/-! The realization of `(𝔪₀, ρ, w_θ)` and the optimality bound. -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

variable (M : Model T X G) (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G))

theorem Upd_zero_state (θ : Th T X I N) (u : U0 T X) : (Upd (θ, u)).2.1 0 = u.1 := by
  simp [Upd]

theorem Yf_eq_xhat (h : DevH T X G N) (θ : Th T X I N) (u : U0 T X) (μ : Flow T X) :
    Yf M α θ ((fun s => xhatJ M α h (Upd (θ, u), μ) s 0), μ) = xhatJ M α h (Upd (θ, u), μ) := by
  have hz : xhatJ M α h (Upd (θ, u), μ) 0 = (Upd (θ, u)).2.1 := xhat_zero _ _ _ _ _
  refine (gen_unique _ (stepY M α θ) (stepY_nonAnt M α θ) _ (xhatJ M α h (Upd (θ, u), μ))
    ?_ (fun t => ?_)).symm
  · show xhatJ M α h (Upd (θ, u), μ) 0 = Function.update θ.2.1 0 (xhatJ M α h (Upd (θ, u), μ) 0 0)
    rw [hz]
    simp [Upd]
  · funext j
    by_cases hj : j = 0
    · subst hj
      simp [stepY]
    · simp only [stepY, hj, if_false]
      unfold xhatJ
      rw [xhat_succ]
      simp only [hj, if_false, ctrl, Upd, Function.update_of_ne hj]

variable (hα : ∀ t, Measurable (fun p : I × (Fin (t.1 + 2) → Meas X) => α t p.1 p.2))
include hα

theorem ctrl_Upd (hΨ : M.PsiMeasurable) (h : DevH T X G N) (θ : Th T X I N) (u : U0 T X)
    (μ : Flow T X) (t : Fin T) :
    ctrl (Aal α μ) (gOf (Aal α μ) h) t (Upd (θ, u)) (xhatJ M α h (Upd (θ, u), μ)) 0 =
      (wθ M α hα hΨ h θ (Aal α μ u.2.2) t).1 (fun s => xhatJ M α h (Upd (θ, u), μ) s 0) μ := by
  show _ = (h t (embN (Aal α μ u.2.2), θ.2.2.1 t)).1 (fun s => xhatJ M α h (Upd (θ, u), μ) s 0)
    (fun s => empOthers (Yf M α θ ((fun s => xhatJ M α h (Upd (θ, u), μ) s 0), μ) s) 0)
  rw [Yf_eq_xhat]
  simp [ctrl, gOf, Upd]

/-- The realization of `(𝔪₀, ρ, w_θ)` built from player `0`'s resampled variables. -/
noncomputable def realθ (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hαρ : ρ = ((volume : Measure I).prod (ρ.map Prod.snd)).map
      (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t)), p.2)))
    (h : DevH T X G N) (hh : ∀ t, Measurable (h t)) (θ : Th T X I N) :
    MFGRealization M m₀ ρ (wθ M α hα hΨ h θ) ((muU T m₀).prod (ρ.map Prod.snd)) where
  state := fun ω s => xhatJ M α h (Upd (θ, ω.1), ω.2) s 0
  sugg := fun ω => Aal α ω.2 ω.1.2.2
  flow := fun ω => ω.2
  noise := fun ω => ω.1.2.1
  measurable_state := by
    have hU : Measurable (fun ω : U0 T X × Flow T X => (Upd (θ, ω.1), ω.2)) :=
      ((mp_Upd (T := T) (N := N) m₀).measurable.comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
    apply measurable_pi_lambda
    intro s
    exact (measurable_pi_apply 0).comp ((measurable_pi_apply s).comp
      ((measurable_xhatJ M α hα hΨ hN h hh).comp hU))
  measurable_sugg := (measurable_Aal α hα).comp
    (f := fun ω : U0 T X × Flow T X => (ω.1.2.2, ω.2)) (by fun_prop)
  measurable_flow := measurable_snd
  measurable_noise := by fun_prop
  law := by
    haveI : IsProbabilityMeasure (ρ.map Prod.snd) :=
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    have hG : MeasurePreserving (fun p : I × Flow T X => (Aal α p.2 p.1, p.2))
        ((volume : Measure I).prod (ρ.map Prod.snd)) ρ :=
      ⟨(measurable_Aal α hα).prodMk measurable_snd, hαρ.symm⟩
    have c1 := measurePreserving_prodAssoc m₀
      ((Measure.pi fun _ : Fin T => (volume : Measure I)).prod (volume : Measure I))
      (ρ.map Prod.snd)
    have c2 := (MeasurePreserving.id m₀).prod (measurePreserving_prodAssoc
      (Measure.pi fun _ : Fin T => (volume : Measure I)) (volume : Measure I) (ρ.map Prod.snd))
    have c3 := (MeasurePreserving.id m₀).prod
      ((MeasurePreserving.id (Measure.pi fun _ : Fin T => (volume : Measure I))).prod hG)
    have e : (fun ω : U0 T X × Flow T X =>
        (xhatJ M α h (Upd (θ, ω.1), ω.2) 0 0, ω.1.2.1, (Aal α ω.2 ω.1.2.2, ω.2))) =
        (Prod.map id (Prod.map id (fun p : I × Flow T X => (Aal α p.2 p.1, p.2)))) ∘
          (Prod.map id MeasurableEquiv.prodAssoc) ∘ MeasurableEquiv.prodAssoc := by
      funext ω
      have hz : xhatJ M α h (Upd (θ, ω.1), ω.2) 0 = (Upd (θ, ω.1)).2.1 := xhat_zero _ _ _ _ _
      simp only [Function.comp, hz, Upd_zero_state]
      rfl
    unfold muU
    rw [e]
    exact (c3.comp (c2.comp c1)).map_eq
  dynamics := by
    refine Eventually.of_forall fun ω t => ?_
    show xhatJ M α h (Upd (θ, ω.1), ω.2) t.succ 0 = _
    have := ctrl_Upd M α hα hΨ h θ ω.1 ω.2 t
    unfold xhatJ at this ⊢
    rw [xhat_succ, this]
    simp [Upd]

theorem realθ_cost (hΨ : M.PsiMeasurable) (hN : 2 ≤ N) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hαρ : ρ = ((volume : Measure I).prod (ρ.map Prod.snd)).map
      (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t)), p.2)))
    (h : DevH T X G N) (hh : ∀ t, Measurable (h t)) (θ : Th T X I N) :
    (realθ M α hα hΨ hN m₀ ρ hαρ h hh θ).cost =
      ∫ q, costHatJ M α h (Upd (θ, q.1), q.2) ∂((muU T m₀).prod (ρ.map Prod.snd)) := by
  unfold MFGRealization.cost
  congr 1
  funext ω
  unfold costHatJ costHat
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have := ctrl_Upd M α hα hΨ h θ ω.1 ω.2 t
  unfold xhatJ at this
  rw [this]
  rfl

theorem abs_costHatJ_le (hA3 : M.A3) [Nonempty X] (h : DevH T X G N) :
    ∃ B : ℝ, ∀ q, |costHatJ M α h q| ≤ B := by
  obtain ⟨B, hB, hfB, hFB⟩ := A3_bound M hA3
  refine ⟨(T + 1) * B, fun q => ?_⟩
  unfold costHatJ
  rw [costHat_eq]
  exact abs_costOfPath_le M B hfB hFB _ _ _

/-- **Optimality bound.** The expected frozen-flow cost of the deviating player is at least the
cost of the correlated solution. -/
theorem opt_bound [Nonempty X] (hΨ : M.PsiMeasurable) (hA3 : M.A3) (hN : 2 ≤ N) (m₀ : Measure X)
    [IsProbabilityMeasure m₀] (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hsol : IsCorrelatedSolution M m₀ ρ)
    (hαρ : ρ = ((volume : Measure I).prod (ρ.map Prod.snd)).map
      (fun p : I × Flow T X => ((fun t => α t p.1 (histSucc p.2 t)), p.2)))
    (h : DevH T X G N) (hh : ∀ t, Measurable (h t))
    (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (Rl : MFGRealization M m₀ ρ iotaMFG Pl) :
    Rl.cost ≤ ∫ m, ∫ θ, costHatJ M α h (θ, m) ∂(PTh m₀ (volume : Measure I) N)
      ∂(ρ.map Prod.snd) := by
  set ρ₂ := ρ.map Prod.snd with hρ₂
  haveI : IsProbabilityMeasure ρ₂ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  obtain ⟨B, hB⟩ := abs_costHatJ_le M α hα hA3 h
  have hC := measurable_costHatJ M α hα hΨ hA3 hN h hh
  have hUpd := (mp_Upd (T := T) (N := N) m₀).measurable
  -- K(θ, (u, m)) = costHatJ (Upd (θ, u), m)
  let K : Th T X I N × (U0 T X × Flow T X) → ℝ := fun r => costHatJ M α h (Upd (r.1, r.2.1), r.2.2)
  have hK : Measurable K := hC.comp ((hUpd.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  have hKb : ∀ r, ‖K r‖ ≤ B := fun r => by rw [Real.norm_eq_abs]; exact hB _
  have hKi : ∀ (μ : Measure (Th T X I N × (U0 T X × Flow T X))) [IsFiniteMeasure μ],
      Integrable K μ := fun μ _ =>
    Integrable.of_bound hK.aestronglyMeasurable B (Eventually.of_forall hKb)
  -- (Opt) for every θ
  have H1 : ∀ θ : Th T X I N, Rl.cost ≤ ∫ q, K (θ, q) ∂((muU T m₀).prod ρ₂) := by
    intro θ
    have := hsol.1 (wθ M α hα hΨ h θ) Ωl Pl Rl _ _ (realθ M α hα hΨ hN m₀ ρ hαρ h hh θ)
    rw [realθ_cost] at this
    exact this
  have hsec : ∀ θ, Integrable (fun q => K (θ, q)) ((muU T m₀).prod ρ₂) := fun θ =>
    Integrable.of_bound (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Eventually.of_forall fun q => hKb _)
  have hint1 : Integrable (fun θ => ∫ q, K (θ, q) ∂((muU T m₀).prod ρ₂))
      (PTh m₀ (volume : Measure I) N) :=
    (hKi ((PTh m₀ (volume : Measure I) N).prod ((muU T m₀).prod ρ₂))).integral_prod_left
  have step1 : Rl.cost ≤ ∫ θ, ∫ q, K (θ, q) ∂((muU T m₀).prod ρ₂) ∂(PTh m₀ (volume : Measure I) N) := by
    have := integral_mono (integrable_const Rl.cost) hint1 H1
    simpa using this
  refine step1.trans (le_of_eq ?_)
  -- reorder the integrals and resample
  have e1 : ∀ θ, ∫ q, K (θ, q) ∂((muU T m₀).prod ρ₂) =
      ∫ m, ∫ u, K (θ, (u, m)) ∂(muU T m₀) ∂ρ₂ := fun θ => integral_prod_symm _ (hsec θ)
  simp_rw [e1]
  let L : Th T X I N → Flow T X → ℝ := fun θ m => ∫ u, K (θ, (u, m)) ∂(muU T m₀)
  have hL : Integrable (Function.uncurry L) ((PTh m₀ (volume : Measure I) N).prod ρ₂) := by
    have hm : StronglyMeasurable (Function.uncurry L) := by
      have : StronglyMeasurable (fun r : (Th T X I N × Flow T X) × U0 T X => K (r.1.1, (r.2, r.1.2))) :=
        (hK.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
      exact this.integral_prod_right'
    refine Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun r => ?_)
    refine (norm_integral_le_of_norm_le_const (C := B) (Eventually.of_forall fun u => hKb _)).trans ?_
    simp
  rw [integral_integral_swap hL]
  congr 1
  funext m
  exact integral_resample m₀ (fun θ => costHatJ M α h (θ, m))
    (Integrable.of_bound (hC.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hB _))

end ProgCorrMFG.Approx.Cpl

-- ===== Solutions/Cpl/E63f.lean =====


/-! Assembly of the lower bound (6.3). -/

namespace ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {N : ℕ} [NeZero N]

theorem abs_costActJ_le' (M : Model T X G)
    (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G)) (B : ℝ)
    (hfB : ∀ t x m g, |M.f t x m g| ≤ B) (hFB : ∀ x m, |M.F x m| ≤ B) (h : DevH T X G N)
    (q : Th T X I N × Flow T X) : |costActJ M α h q| ≤ (T + 1) * B := by
  unfold costActJ
  rw [costAct_eq]
  exact abs_costOfPath_le M B hfB hFB _ _ _

theorem abs_costHatJ_le' (M : Model T X G)
    (α : (t : Fin T) → I → (Fin (t.1 + 2) → Meas X) → (X → G)) (B : ℝ)
    (hfB : ∀ t x m g, |M.f t x m g| ≤ B) (hFB : ∀ x m, |M.F x m| ≤ B) (h : DevH T X G N)
    (q : Th T X I N × Flow T X) : |costHatJ M α h q| ≤ (T + 1) * B := by
  unfold costHatJ
  rw [costHat_eq]
  exact abs_costOfPath_le M B hfB hFB _ _ _

end ProgCorrMFG.Approx.Cpl

open MeasureTheory ProbabilityTheory unitInterval Filter Topology ProgCorrMFG.Approx
  ProgCorrMFG.Approx.Cpl

theorem eq_6_3_sol {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype G] [Nonempty G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G]
    (M : Model T X G) (hΨ : M.PsiMeasurable) (hA1 : M.A1) (hA2 : M.A2) (hA3 : M.A3)
    (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hsol : IsCorrelatedSolution M m₀ ρ) (hR1 : R1 ρ) (hR2 : R2 ρ)
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap)
    (γ' : ∀ n, Measure (ProgN T X G (n + 2 - 1) × ProgN T X G (n + 2 - 1)))
    (hγ' : ∀ n, γ' n ∈ StratModSet ((liftSugg (gammaN (ρ.map Prod.snd) ρ₁ (n + 2))).map (fun φ => φ 0)))
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, NRealization M (n + 2) 0 (Measure.pi fun _ : Fin (n + 2) => m₀)
      (liftSugg (gammaN (ρ.map Prod.snd) ρ₁ (n + 2))) (γ' n) (P n))
    (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (Rl : MFGRealization M m₀ ρ iotaMFG Pl) :
    ∀ δ > 0, ∀ᶠ n in atTop, Rl.cost - δ ≤ (R n).cost := by
  obtain ⟨α, hα, hαρ⟩ := hR2
  haveI : IsProbabilityMeasure (ρ.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hfac := fun n => dev_factor M (N := n + 2) (by omega) _ _ _ (P n) (R n)
  choose h hh hdev using hfac
  obtain ⟨B, hB0, hfB, hFB⟩ := A3_bound M hA3
  have hAm : ∀ m, Measurable (Aal α m) := fun m =>
    (measurable_Aal α hα).comp (measurable_id.prodMk measurable_const)
  have hg : ∀ (m : Flow T X) (n : ℕ) (t : Fin T),
      Measurable (fun q : I × I => gOf (Aal α m) (h n) t q.1 q.2) := by
    intro m n t
    have hemb : Measurable (fun φ : Strat T X G => (embN φ : ProgN T X G (n + 2 - 1))) :=
      measurable_of_countable _
    exact (hh n t).comp ((hemb.comp ((hAm m).comp measurable_snd)).prodMk measurable_fst)
  -- the per-flow gap
  let e : ℕ → Flow T X → ℝ := fun n m =>
    ∫ θ, |costActJ M α (h n) (θ, m) - costHatJ M α (h n) (θ, m)| ∂(PTh m₀ (volume : Measure I) (n + 2))
  have hD : ∀ n (q : Th T X I (n + 2) × Flow T X),
      |costActJ M α (h n) q - costHatJ M α (h n) q| ≤ 2 * ((T + 1) * B) := fun n q => by
    have := abs_sub (costActJ M α (h n) q) (costHatJ M α (h n) q)
    linarith [abs_costActJ_le' M α B hfB hFB (h n) q, abs_costHatJ_le' M α B hfB hFB (h n) q]
  have hDm : ∀ n, Measurable (fun q : Th T X I (n + 2) × Flow T X =>
      |costActJ M α (h n) q - costHatJ M α (h n) q|) := fun n =>
    ((measurable_costActJ M α hα hΨ (by omega) (h n) (hh n)).sub
      (measurable_costHatJ M α hα hΨ hA3 (by omega) (h n) (hh n))).abs
  have hlim : ∀ᵐ m ∂(ρ.map Prod.snd), Tendsto (fun n => e n m) atTop (𝓝 0) := by
    filter_upwards [consistent_seed_ae M α hα hΨ m₀ ρ hsol hαρ ρ₁ hρ₁] with m hm
    exact frozen_flow_cost_gap M hΨ hA2 hA3 m₀ (volume : Measure I) m (Aal α m) (hAm m) hm
      (fun n => gOf (Aal α m) (h n)) (fun n t => hg m n t)
  have hemeas : ∀ n, StronglyMeasurable (e n) := fun n =>
    (hDm n).stronglyMeasurable.integral_prod_left'
  have hebound : ∀ n m, ‖e n m‖ ≤ 2 * ((T + 1) * B) := fun n m => by
    refine (norm_integral_le_of_norm_le_const (C := 2 * ((T + 1) * B))
      (Eventually.of_forall fun θ => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_abs]; exact hD n _
    · simp
  have hconv : Tendsto (fun n => ∫ m, e n m ∂(ρ.map Prod.snd)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun _ => 2 * ((T + 1) * B))
      (fun n => (hemeas n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun m => hebound n m) hlim
    simpa using this
  have hkey : ∀ n, Rl.cost - (R n).cost ≤ ∫ m, e n m ∂(ρ.map Prod.snd) := by
    intro n
    have hN : 2 ≤ n + 2 := by omega
    have h1 := opt_bound M α hα hΨ hA3 hN m₀ ρ hsol hαρ (h n) (hh n) Ωl Pl Rl
    have h2 := cost_rep_dev M α hα hΨ hN m₀ ρ hαρ ρ₁ hρ₁ (γ' n) (P n) (R n) (h n) (hh n) (hdev n)
    have iA : Integrable (costActJ M α (h n))
        ((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd)) :=
      Integrable.of_bound (measurable_costActJ M α hα hΨ hN (h n) (hh n)).aestronglyMeasurable
        ((T + 1) * B) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]; exact abs_costActJ_le' M α B hfB hFB (h n) q)
    have iH : Integrable (costHatJ M α (h n))
        ((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd)) :=
      Integrable.of_bound (measurable_costHatJ M α hα hΨ hA3 hN (h n) (hh n)).aestronglyMeasurable
        ((T + 1) * B) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs]; exact abs_costHatJ_le' M α B hfB hFB (h n) q)
    have iD : Integrable (fun q => |costActJ M α (h n) q - costHatJ M α (h n) q|)
        ((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd)) :=
      Integrable.of_bound (hDm n).aestronglyMeasurable (2 * ((T + 1) * B))
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_abs]; exact hD n q)
    rw [← integral_prod_symm (costHatJ M α (h n)) iH] at h1
    have h3 : ∫ m, e n m ∂(ρ.map Prod.snd) =
        ∫ q, |costActJ M α (h n) q - costHatJ M α (h n) q|
          ∂((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd)) :=
      (integral_prod_symm _ iD).symm
    rw [h2, h3]
    calc Rl.cost - ∫ q, costActJ M α (h n) q
          ∂((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd))
        ≤ (∫ q, costHatJ M α (h n) q
            ∂((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd))) -
          ∫ q, costActJ M α (h n) q
            ∂((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd)) := by linarith
      _ = ∫ q, (costHatJ M α (h n) q - costActJ M α (h n) q)
            ∂((PTh m₀ (volume : Measure I) (n + 2)).prod (ρ.map Prod.snd)) :=
          (integral_sub iH iA).symm
      _ ≤ _ := integral_mono (iH.sub iA) iD fun q => by
          rw [abs_sub_comm]; exact le_abs_self _
  intro δ hδ
  filter_upwards [hconv.eventually (gt_mem_nhds hδ)] with n hn
  linarith [hkey n]

theorem solution {T : ℕ} {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype G] [Nonempty G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G]
    (M : Model T X G) (hΨ : M.PsiMeasurable) (hA1 : M.A1) (hA2 : M.A2) (hA3 : M.A3)
    (m₀ : Measure X) [IsProbabilityMeasure m₀]
    (ρ : Measure (Strat T X G × Flow T X)) [IsProbabilityMeasure ρ]
    (hsol : IsCorrelatedSolution M m₀ ρ) (hR1 : R1 ρ) (hR2 : R2 ρ)
    (ρ₁ : Kernel (Flow T X) (Strat T X G)) [IsMarkovKernel ρ₁]
    (hρ₁ : ρ = ((ρ.map Prod.snd) ⊗ₘ ρ₁).map Prod.swap)
    (γ' : ∀ n, Measure (ProgN T X G (n + 2 - 1) × ProgN T X G (n + 2 - 1)))
    (hγ' : ∀ n, γ' n ∈ StratModSet ((liftSugg (gammaN (ρ.map Prod.snd) ρ₁ (n + 2))).map (fun φ => φ 0)))
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, NRealization M (n + 2) 0 (Measure.pi fun _ : Fin (n + 2) => m₀)
      (liftSugg (gammaN (ρ.map Prod.snd) ρ₁ (n + 2))) (γ' n) (P n))
    (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (Rl : MFGRealization M m₀ ρ iotaMFG Pl) :
    ∀ δ > 0, ∀ᶠ n in atTop, Rl.cost - δ ≤ (R n).cost :=
  eq_6_3_sol M hΨ hA1 hA2 hA3 m₀ ρ hsol hR1 hR2 ρ₁ hρ₁ γ' hγ' Ω P R Ωl Pl Rl
