-- Prove2me | solution 1 for MonoIncExtrap.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:26:48.031861+00:00
-- url     : https://prove2.me/submissions/08ee4c4f-d060-4ceb-8b7b-d395261ca5ad

import Definitions.hex_df.hex_3a.Def_MonoIncExtrap_Algorithm1
import Theorems.hex_1a.hex_a2.Thm_MonoIncExtrap_lemma_1
import Theorems.hex_a2.hex_e0.Thm_MonoIncExtrap_lemma_3
import Theorems.hex_28.hex_a6.Thm_MonoIncExtrap_lemma_5
import Theorems.hex_c5.hex_e5.Thm_MonoIncExtrap_lemma_7
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap
open MonoIncExtrap.Alg1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem step_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) :
    ∀ i ≤ k, 0 < γ i ∧ γ i ≤ I.γ0 := by
  intro i
  induction i with
  | zero => simp [hx.γ_zero, h.γ0_pos]
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    rw [hx.γ_succ i (by omega), Input.step]
    have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
    exact ⟨mul_pos hm (pow_pos h.δ_pos _),
      (mul_le_of_le_one_right hm.le (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)⟩

private theorem eta_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : I.η < 1 / 3 := by
  have hν := h.ν_le
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hη := (lt_div_iff₀ hp).mp h.η_lt
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]

private theorem prefix_le {n : ℕ} {I : Input (E n)} {x γ N k j}
    (h : IsPrefix I x γ N k) (hj : j ≤ k) : IsPrefix I x γ N j :=
  ⟨h.x_zero, h.x_one, h.γ_zero, fun i hi => h.least i (by omega),
    fun i hi => h.γ_succ i (by omega), fun i hi => h.x_succ i (by omega),
    fun i hi => h.no_stop i (by omega)⟩

private theorem all_mem {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N s} (hx : IsPrefix I x γ N s) :
    ∀ j ≤ s+1, x j ∈ setS B z (I.r0 z) I.ν := by
  let q := 1-2*I.ν^2
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [h.ν_le, mul_nonneg (sub_nonneg.mpr h.ν_le) (show 0 ≤ 1/2 + I.ν by linarith [h.ν_pos])]
  have hr := Real.sqrt_pos.2 hq
  have hsqrt := Real.sq_sqrt hq.le
  have hsmall : Real.sqrt q ≤ 1 := by nlinarith [show q ≤ 1 by dsimp [q]; nlinarith [sq_nonneg I.ν]]
  have hinit : I.x0 ∈ setS B z (I.r0 z) I.ν := by
    refine ⟨h.x0_mem, (le_div_iff₀ hr).2 ?_⟩
    exact mul_le_of_le_one_right (norm_nonneg _) hsmall
  intro j hj
  rcases j with _ | j
  · simpa [hx.x_zero] using hinit
  by_cases hz : j = 0
  · simpa [hz, hx.x_one] using hinit
  have hjs : j ≤ s := by omega
  have ht : 1 ≤ j := by omega
  have pre := prefix_le hx hjs
  obtain ⟨b,hb,_⟩ := (MonoIncExtrap.lemma_3 h pre ht).1
  have he : 0 < 1-I.η := by linarith [eta_bound h]
  have hθ : 1 ≤ theta I γ j := by
    apply Finset.one_le_prod
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have := (step_bounds h hx i (by omega)).1
    have := h.μ_pos
    exact le_add_of_nonneg_right (by positivity)
  have hd := MonoIncExtrap.lemma_5 h pre ht
  rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hq (by linarith : 0 < theta I γ j)), hx.x_zero] at hd
  refine ⟨⟨b,hb⟩, (le_div_iff₀ hr).2 ?_⟩
  change ‖x (j+1)-z‖ * Real.sqrt q ≤ ‖I.x0-z‖
  have h2 : (‖x (j+1)-z‖ * Real.sqrt q)^2 ≤ ‖I.x0-z‖^2 := by
    rw [mul_pow, hsqrt]
    change ‖x (j+1)-z‖^2 * (q*theta I γ j) ≤ _ at hd
    nlinarith only [hd,mul_nonneg (mul_nonneg (sq_nonneg ‖x (j+1)-z‖) hq.le) (sub_nonneg.mpr hθ)]
  nlinarith [norm_nonneg (I.x0-z), mul_nonneg (norm_nonneg (x (j+1)-z)) hr.le]

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar) :
    (∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ) (n' : ℕ → ℕ) (t : ℕ),
      Alg1.IsPrefix I x γ n' t → (1 ≤ t → ¬ Alg1.StoppedAt I x γ t) →
        ∃ m : ℕ, IsLeast {m | I.Accepts (x t) (x (t + 1)) (γ t) m} m) ∧
    (∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (γ : ℕ → ℝ) (n' : ℕ → ℕ) (t : ℕ),
      Alg1.IsPrefix I x γ n' t →
        (∀ i ≤ t + 1, x i ∈ Alg1.setS B xstar (I.r0 xstar) I.ν) ∧
        ∀ LS LShat : ℝ, Alg1.ValidS B I xstar LS LShat →
          ∑ i ∈ Finset.Icc 1 t, n' i ≤ I.Mconst LShat + t) := by
  constructor
  · intro x γ N t hx hstop
    obtain ⟨LS,LH,hv⟩ := MonoIncExtrap.lemma_1 hI
    have mem := all_mem hI hx
    obtain ⟨m,hm,_⟩ := MonoIncExtrap.lemma_7 hI hx hstop (mem t (by omega)) (mem (t+1) le_rfl) hv
    exact ⟨m,hm⟩
  · intro x γ N t hx
    have mem := all_mem hI hx
    refine ⟨mem,?_⟩
    intro LS LH hv
    cases t with
    | zero => simp
    | succ j =>
      have ns : 1 ≤ j → ¬StoppedAt I x γ j := by
        intro hj
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simpa [StoppedAt] using hx.no_stop i (by omega)
      obtain ⟨m,hm,hbound⟩ := MonoIncExtrap.lemma_7 hI (prefix_le hx (Nat.le_succ j)) ns
        (mem j (by omega)) (mem (j+1) (by omega)) hv
      have hle := (hx.least j (by omega)).2 hm.1
      rw [Finset.sum_Icc_succ_top (by omega)]
      omega
