-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:43:17.262864+00:00
-- url     : https://prove2.me/submissions/7e090dee-c31f-4e67-b846-a3f741a381e6

import Mathlib

namespace L5Aux

lemma lse_shift {ℓ : ℕ} (hℓ : 0 < ℓ) (η c : ℝ) (hη : 0 < η) (a b : Fin ℓ → ℝ)
    (hab : ∀ s, a s ≤ b s + c) :
    (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s)) ≤
      (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s)) + c := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hB : 0 < (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s) :=
    mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hA : 0 < (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s) :=
    mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hle : (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s) ≤
      Real.exp (η * c) * ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s)) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 1 / (ℓ : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hab s]
  have := Real.log_le_log hA hle
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at this
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / η)
  calc (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s))
      ≤ 1 / η * (η * c + Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s))) := h2
    _ = _ := by field_simp; ring

end L5Aux

open L5Aux in
theorem solution {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (f g : Fin ℓ → ℝ) (hg : ∀ s, |g s| ≤ 1) (ε : ℝ) (hfg : ∀ s, |f s - g s| ≤ ε)
    (η η' : ℝ) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε)
    (y : Y) :
    |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M y s * f s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))))) -
      (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M y s * g s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η' * (M r s * g s))))))| ≤ 2 * ε := by
  set nf : Y → ℝ := fun r =>
    -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))) with hnf
  set ng0 : Y → ℝ := fun r =>
    -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * g s)))) with hng0
  set ng : Y → ℝ := fun r =>
    -(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M r s * g s)))) with hng
  -- Lipschitz in f at fixed scale
  have hlip : ∀ r, |nf r - ng0 r| ≤ ε := by
    intro r
    have hrw : ∀ u : Fin ℓ → ℝ, (∑ s, Real.exp (-(η * (M r s * u s)))) =
        ∑ s, Real.exp (η * (-(M r s * u s))) := fun u =>
      Finset.sum_congr rfl fun s _ => by ring_nf
    have k : ∀ s, |M r s * f s - M r s * g s| ≤ ε := by
      intro s
      rw [← mul_sub, abs_mul]
      calc |M r s| * |f s - g s| ≤ 1 * ε :=
            mul_le_mul (hM r s) (hfg s) (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have a1 := lse_shift hℓ η ε hη (fun s => -(M r s * f s)) (fun s => -(M r s * g s))
      (fun s => by have := abs_le.1 (k s); linarith)
    have a2 := lse_shift hℓ η ε hη (fun s => -(M r s * g s)) (fun s => -(M r s * f s))
      (fun s => by have := abs_le.1 (k s); linarith)
    simp only [hnf, hng0, hrw]
    rw [abs_le]; constructor <;> linarith
  have hscale : ∀ r, |ng0 r - ng r| ≤ ε := fun r => h4 (M r) g (hM r) hg
  have hall : ∀ r, |nf r - ng r| ≤ 2 * ε := by
    intro r
    calc |nf r - ng r| = |(nf r - ng0 r) + (ng0 r - ng r)| := by ring_nf
      _ ≤ |nf r - ng0 r| + |ng0 r - ng r| := abs_add_le _ _
      _ ≤ ε + ε := add_le_add (hlip r) (hscale r)
      _ = 2 * ε := by ring
  have hne := Finset.univ_nontrivial.erase_nonempty (a := y) (s := (Finset.univ : Finset Y))
  have hsup1 : (Finset.univ.erase y).sup' hne nf ≤ (Finset.univ.erase y).sup' hne ng + 2 * ε := by
    apply Finset.sup'_le
    intro r hr
    have := (abs_le.1 (hall r)).2
    have h2 := Finset.le_sup' ng hr
    linarith
  have hsup2 : (Finset.univ.erase y).sup' hne ng ≤ (Finset.univ.erase y).sup' hne nf + 2 * ε := by
    apply Finset.sup'_le
    intro r hr
    have := (abs_le.1 (hall r)).1
    have h2 := Finset.le_sup' nf hr
    linarith
  have hy := abs_le.1 (hall y)
  change |(1 / 2) * (nf y - (Finset.univ.erase y).sup' hne nf) -
    (1 / 2) * (ng y - (Finset.univ.erase y).sup' hne ng)| ≤ 2 * ε
  rw [abs_le]; constructor <;> linarith
