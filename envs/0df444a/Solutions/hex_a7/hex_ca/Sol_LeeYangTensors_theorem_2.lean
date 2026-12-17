-- Prove2me | solution 1 for LeeYangTensors.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:35:55.013605+00:00
-- url     : https://prove2.me/submissions/87137ee8-cc8d-4484-8058-bd14bdf8928c

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Theorems.hex_b7.hex_17.Thm_LeeYangTensors_corollary_1
import Theorems.hex_a4.hex_ed.Thm_LeeYangTensors_lemma_15

open ComplexConjugate
open Filter Topology

open LeeYangTensors

namespace LYT2

/-- Splitting off the first bit of a bit string. -/
def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

/-- Expansion of the generating polynomial in the first variable:
`f_ψ(z) = A_0(z') + z_0 A_1(z')`. -/
lemma genPoly_cons {k : ℕ} (ψ : Tensor (k + 1)) (z : Fin (k + 1) → ℂ) :
    genPoly ψ z = genPoly (slice ψ 0) (Fin.tail z) + z 0 * genPoly (slice ψ 1) (Fin.tail z) := by
  unfold genPoly slice
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [if_neg (by decide), one_mul]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, if_true]
    ring

/-- The strict case (89) of the Suzuki–Fisher criterion, from Lemma 15. -/
lemma strict_case {k : ℕ} (ψ : Tensor (k + 1)) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (h6 : ∀ x, ψ (flipBits x) = σ * conj (ψ x))
    (h89 : (1 / 4 : ℝ) * ∑ y, ‖ψ y‖ < ‖ψ 0‖) : IsLY 1 ψ := by
  obtain ⟨hA0, hquot, -⟩ := LeeYangTensors.lemma_15 ψ σ hσ h6 h89
  refine ⟨one_pos, fun _ => one_pos, ?_⟩
  intro z hz hzero
  rw [genPoly_cons] at hzero
  have hz' : ∀ a, ‖Fin.tail z a‖ ≤ 1 := fun a => (hz a.succ).le
  have h0 := hA0 _ hz'
  have h1 := hquot _ hz'
  have hA1 : genPoly (slice ψ 1) (Fin.tail z) ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at hzero
    exact h0 hzero
  have hz0 : z 0 * genPoly (slice ψ 1) (Fin.tail z) = -genPoly (slice ψ 0) (Fin.tail z) := by
    linear_combination hzero
  have hn := congrArg norm hz0
  rw [norm_mul, norm_neg] at hn
  rw [norm_div, div_le_one (norm_pos_iff.mpr h0)] at h1
  have hpos : 0 < ‖genPoly (slice ψ 1) (Fin.tail z)‖ := norm_pos_iff.mpr hA1
  have hz0n : ‖z 0‖ < 1 := hz 0
  nlinarith

end LYT2

open LYT2 in
theorem solution {m : ℕ} (ψ : Tensor m) (hψ : ψ ≠ 0) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (h6 : ∀ x, ψ (flipBits x) = σ * conj (ψ x))
    (h7 : (1 / 4 : ℝ) * ∑ y, ‖ψ y‖ ≤ ‖ψ 0‖) :
    IsLY 1 ψ := by
  -- the all-zero entry is nonzero
  have hψ0 : ψ 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h7
    have hnn : 0 ≤ ∑ y, ‖ψ y‖ := Finset.sum_nonneg (fun y _ => norm_nonneg (ψ y))
    have hsum : ∑ y, ‖ψ y‖ = 0 := by linarith
    apply hψ
    funext y
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => norm_nonneg (ψ y))).mp hsum y
      (Finset.mem_univ y)
    simpa using this
  cases m with
  | zero =>
    refine ⟨one_pos, fun a => a.elim0, ?_⟩
    intro z _ hz
    unfold genPoly at hz
    rw [Finset.sum_eq_single (0 : Fin 0 → Fin 2)
      (fun y _ hy => absurd (Subsingleton.elim y 0) hy)
      (fun h => absurd (Finset.mem_univ _) h)] at hz
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hz
    exact hψ0 hz
  | succ k =>
    have hσc : conj σ = σ := by
      rcases hσ with h | h <;> simp [h]
    have hσσ : σ * σ = 1 := by
      rcases hσ with h | h <;> simp [h]
    have hσn : ‖σ‖ = 1 := by
      rcases hσ with h | h <;> simp [h]
    have h01 : (0 : Fin (k + 1) → Fin 2) ≠ 1 := by
      intro h
      have := congrFun h 0
      simp at this
    have hflip0 : ∀ x : Fin (k + 1) → Fin 2, flipBits x = 0 ↔ x = 1 := by
      intro x
      constructor
      · intro h
        funext a
        have := congrFun h a
        simp only [flipBits, Pi.zero_apply, Pi.one_apply] at this ⊢
        revert this
        generalize x a = u
        fin_cases u <;> simp
      · intro h
        subst h
        funext a
        simp [flipBits]
    have hflip1 : ∀ x : Fin (k + 1) → Fin 2, flipBits x = 1 ↔ x = 0 := by
      intro x
      constructor
      · intro h
        funext a
        have := congrFun h a
        simp only [flipBits, Pi.zero_apply, Pi.one_apply] at this ⊢
        revert this
        generalize x a = u
        fin_cases u <;> simp
      · intro h
        subst h
        funext a
        simp [flipBits]
    -- the perturbation `e = u|0⟩ + σ ū|1⟩` with `u` the phase of `ψ_0`
    have hψ0n : 0 < ‖ψ 0‖ := norm_pos_iff.mpr hψ0
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ψ 0 / (‖ψ 0‖ : ℂ) := ⟨_, rfl⟩
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ0n,
        div_self hψ0n.ne']
    obtain ⟨e, he⟩ : ∃ e : Tensor (k + 1),
        e = fun x => (if x = 0 then u else 0) + (if x = 1 then σ * conj u else 0) := ⟨_, rfl⟩
    have he0 : e 0 = u := by
      rw [he]
      simp [h01]
    have he1 : e 1 = σ * conj u := by
      rw [he]
      simp [h01.symm]
    have heo : ∀ x, x ≠ 0 → x ≠ 1 → e x = 0 := by
      intro x hx0 hx1
      rw [he]
      simp [hx0, hx1]
    have he_sym : ∀ x, e (flipBits x) = σ * conj (e x) := by
      intro x
      by_cases hx0 : x = 0
      · have hf : flipBits x = 1 := (hflip1 x).mpr hx0
        rw [hf, hx0, he1, he0]
      · by_cases hx1 : x = 1
        · have hf : flipBits x = 0 := (hflip0 x).mpr hx1
          rw [hf, hx1, he0, he1, map_mul, hσc, Complex.conj_conj, ← mul_assoc, hσσ, one_mul]
        · have hf0 : flipBits x ≠ 0 := fun h => hx1 ((hflip0 x).mp h)
          have hf1 : flipBits x ≠ 1 := fun h => hx0 ((hflip1 x).mp h)
          rw [heo _ hf0 hf1, heo _ hx0 hx1, map_zero, mul_zero]
    -- perturbed tensors `ψ_j = ψ + ε_j e`
    obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun j : ℕ => 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
    have hεpos : ∀ j, 0 < ε j := fun j => by rw [hε]; positivity
    obtain ⟨ψs, hψs⟩ : ∃ ψs : ℕ → Tensor (k + 1),
        ψs = fun j x => ψ x + (ε j : ℂ) * e x := ⟨_, rfl⟩
    have hψsx : ∀ j x, ψs j x = ψ x + (ε j : ℂ) * e x := by
      intro j x
      rw [hψs]
    have hsymj : ∀ j x, ψs j (flipBits x) = σ * conj (ψs j x) := by
      intro j x
      rw [hψsx, hψsx, h6, he_sym, map_add, map_mul, Complex.conj_ofReal]
      ring
    have hsum_e : ∑ y, ‖e y‖ = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1) → Fin 2)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
      have hrest : ∑ y ∈ (Finset.univ.erase (0 : Fin (k + 1) → Fin 2)).erase 1, ‖e y‖ = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy
        rw [heo y hy.2.1 hy.1, norm_zero]
      rw [hrest, he0, he1, norm_mul, Complex.norm_conj, hσn, hun]
      norm_num
    have hstrict : ∀ j, (1 / 4 : ℝ) * ∑ y, ‖ψs j y‖ < ‖ψs j 0‖ := by
      intro j
      have hεj := hεpos j
      have h0j : ‖ψs j 0‖ = ‖ψ 0‖ + ε j := by
        rw [hψsx, he0]
        have hne : ((‖ψ 0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hψ0n.ne'
        have : ψ 0 + (ε j : ℂ) * u = (((‖ψ 0‖ + ε j) / ‖ψ 0‖ : ℝ) : ℂ) * ψ 0 := by
          rw [hu]
          push_cast
          field_simp
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        field_simp
      have hsumj : ∑ y, ‖ψs j y‖ ≤ ∑ y, ‖ψ y‖ + ε j * 2 := by
        calc ∑ y, ‖ψs j y‖ ≤ ∑ y, (‖ψ y‖ + ε j * ‖e y‖) := by
              refine Finset.sum_le_sum (fun y _ => ?_)
              rw [hψsx]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεj]
          _ = ∑ y, ‖ψ y‖ + ε j * ∑ y, ‖e y‖ := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ = ∑ y, ‖ψ y‖ + ε j * 2 := by rw [hsum_e]
      rw [h0j]
      linarith
    have hLYj : ∀ j, 1 ≤ j → IsLYn (fun _ => (1 : ℝ)) (ψs j) := by
      intro j _
      exact (strict_case (ψs j) σ hσ (hsymj j) (hstrict j)).2
    have hlim : ∀ x, Tendsto (fun j => ψs j x) atTop (𝓝 (ψ x)) := by
      intro x
      have hε0 : Tendsto ε atTop (𝓝 0) := by
        rw [hε]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun j => ((ε j : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp hε0
        rw [Complex.ofReal_zero] at this
        exact this
      have h2 := (tendsto_const_nhds (x := ψ x)).add (h1.mul (tendsto_const_nhds (x := e x)))
      rw [zero_mul, add_zero] at h2
      refine h2.congr (fun j => ?_)
      rw [hψsx]
    exact ⟨one_pos, LeeYangTensors.corollary_1 (by omega) (fun _ => 1) ψs ψ hlim hLYj hψ⟩
