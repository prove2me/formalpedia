-- Prove2me | solution 1 for PathRecording.omega_reweightPlus
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:53:44.25248+00:00
-- url     : https://prove2.me/submissions/8b0e7b44-84c1-409e-b167-3f33f1aaf888

import Mathlib
import Definitions.hex_17.hex_b2.Def_PathRecording_reweight

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open PathRecording
open Matrix
open scoped ComplexOrder

section aux

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma dS_mul_dSH : S.doubleSchur * S.doubleSchurᴴ = 1 := by
  unfold SchurWeylData.doubleSchur
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, S.schur_coisometry]
  have h2 : S.schur.map star * (S.schur.map star)ᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun S.schur_coisometry i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
    have e : ∑ k, star (S.schur i k) * star (star (S.schur j k)) =
        star (∑ k, S.schur i k * star (S.schur j k)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star]
      ring
    rw [e, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h2, Matrix.one_kronecker_one]

/-- The diagonal weight attached to a label function. -/
private def dg (f : S.ι → ℂ) : S.SchurIdx × S.SchurIdx → ℂ :=
  fun p => if p.1.1 = p.2.1 then f p.1.1 else 0

private lemma blockProj2_eq (l : S.ι) : S.blockProj2 l = S.doubleSchurᴴ *
    diagonal (fun p : S.SchurIdx × S.SchurIdx => if p.1.1 = l ∧ p.2.1 = l then (1 : ℂ) else 0) *
    S.doubleSchur := by
  unfold SchurWeylData.blockProj2 SchurWeylData.blockProjHat
  congr 2
  rw [Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  by_cases h1 : p.1.1 = l <;> by_cases h2 : p.2.1 = l <;> simp [h1, h2]

private lemma sum_smul_blockProj2 (c : S.ι → ℂ) :
    ∑ l, c l • S.blockProj2 l = S.doubleSchurᴴ * diagonal (dg S c) * S.doubleSchur := by
  have key : ∑ l, c l • diagonal (fun p : S.SchurIdx × S.SchurIdx =>
      if p.1.1 = l ∧ p.2.1 = l then (1 : ℂ) else 0) = diagonal (dg S c) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, dg]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      by_cases h : p.1.1 = p.2.1
      · rw [if_pos h, Finset.sum_eq_single p.1.1]
        · simp [h]
        · intro b _ hb
          have : ¬ (p.1.1 = b ∧ p.2.1 = b) := fun hh => hb hh.1.symm
          simp [this]
        · simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro l _
        have : ¬ (p.1.1 = l ∧ p.2.1 = l) := fun hh => h (hh.1.trans hh.2.symm)
        simp [this]
    · simp [hpq]
  simp_rw [blockProj2_eq]
  rw [← key, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma conj_mul_conj (a b : S.SchurIdx × S.SchurIdx → ℂ) :
    (S.doubleSchurᴴ * diagonal a * S.doubleSchur) * (S.doubleSchurᴴ * diagonal b * S.doubleSchur) =
      S.doubleSchurᴴ * diagonal (fun p => a p * b p) * S.doubleSchur := by
  calc (S.doubleSchurᴴ * diagonal a * S.doubleSchur) * (S.doubleSchurᴴ * diagonal b * S.doubleSchur)
      = S.doubleSchurᴴ * diagonal a * (S.doubleSchur * S.doubleSchurᴴ) * diagonal b *
          S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * diagonal (fun p => a p * b p) * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, Matrix.mul_assoc (S.doubleSchurᴴ),
            Matrix.diagonal_mul_diagonal]

private lemma reweight_eq : S.reweight = S.doubleSchurᴴ *
    diagonal (dg S fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) * S.doubleSchur := by
  unfold SchurWeylData.reweight
  exact sum_smul_blockProj2 S _

private lemma reweightPlus_eq : S.reweightPlus = S.doubleSchurᴴ *
    diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) * S.doubleSchur := by
  unfold SchurWeylData.reweightPlus
  exact sum_smul_blockProj2 S _

private lemma projDiag_eq : S.projDiag = S.doubleSchurᴴ * diagonal (dg S fun _ => 1) * S.doubleSchur := by
  unfold SchurWeylData.projDiag
  rw [← sum_smul_blockProj2]
  simp

private lemma sqrt_prod (p : S.SchurIdx × S.SchurIdx) :
    dg S (fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) p *
      dg S (fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) p = dg S (fun _ => 1) p := by
  unfold dg
  split_ifs with h
  · have hG : (0 : ℝ) < S.dG p.1.1 := by exact_mod_cast p.1.2.1.pos
    have hA : (0 : ℝ) < S.dA p.1.1 := by exact_mod_cast S.dA_pos p.1.1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hG.le hA.le)]
    rw [div_mul_div_comm, mul_comm (S.dG p.1.1 : ℝ), div_self (by positivity)]
    simp
  · simp

private lemma sqrt_prod' (p : S.SchurIdx × S.SchurIdx) :
    dg S (fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) p *
      dg S (fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) p = dg S (fun _ => 1) p := by
  rw [mul_comm]; exact sqrt_prod S p

private lemma rP_mul_r : S.reweightPlus * S.reweight = S.projDiag := by
  rw [reweightPlus_eq, reweight_eq, conj_mul_conj, projDiag_eq, funext (sqrt_prod S)]

private lemma r_mul_rP : S.reweight * S.reweightPlus = S.projDiag := by
  rw [reweightPlus_eq, reweight_eq, conj_mul_conj, projDiag_eq, funext (sqrt_prod' S)]

/-- `Ω̂ · diag(dg f) = diag(dg f) · Ω̂`, both equal to `Ω̂_{ab} f(λ_a)`. -/
private lemma epr_mul_diag (f : S.ι → ℂ) :
    S.eprProjHat * diagonal (dg S f) = Matrix.of fun a b => S.eprProjHat a b * f a.1.1 := by
  ext a b
  rw [Matrix.mul_diagonal]
  simp only [SchurWeylData.eprProjHat, Matrix.of_apply, dg]
  split_ifs with h1 h2
  · rw [← h1.2.2.1]
  · exact absurd h1.2.1 h2
  · simp
  · simp

private lemma diag_mul_epr (f : S.ι → ℂ) :
    diagonal (dg S f) * S.eprProjHat = Matrix.of fun a b => S.eprProjHat a b * f a.1.1 := by
  ext a b
  rw [Matrix.diagonal_mul]
  simp only [SchurWeylData.eprProjHat, Matrix.of_apply, dg]
  split_ifs with h1 h2 h2
  · ring
  · simp
  · exact absurd h2.1 h1
  · simp

private lemma omega_rP_comm : S.omega * S.reweightPlus = S.reweightPlus * S.omega := by
  rw [reweightPlus_eq]
  unfold SchurWeylData.omega
  calc S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur *
        (S.doubleSchurᴴ * diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) *
          S.doubleSchur)
      = S.doubleSchurᴴ * (S.eprProjHat * (S.doubleSchur * S.doubleSchurᴴ) *
          diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ))) *
          S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * (diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) *
          (S.doubleSchur * S.doubleSchurᴴ) * S.eprProjHat) * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, Matrix.mul_one, epr_mul_diag, diag_mul_epr]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma projDiag_omega : S.projDiag * S.omega = S.omega := by
  rw [projDiag_eq]
  unfold SchurWeylData.omega
  calc S.doubleSchurᴴ * diagonal (dg S fun _ => 1) * S.doubleSchur *
        (S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur)
      = S.doubleSchurᴴ * (diagonal (dg S fun _ => 1) * (S.doubleSchur * S.doubleSchurᴴ) *
          S.eprProjHat) * S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, diag_mul_epr]
          congr 2
          ext a b
          simp

end aux

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, p.66, the step from (5.21) to (5.22): "`Ω_{𝒜_t}` and `W_t^+` commute and
`W_t^+ W_t Ω_{𝒜_t} = Ω_{𝒜_t}`". -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t) :
    S.omega * S.reweightPlus = S.reweightPlus * S.omega ∧
    S.reweightPlus * S.reweight * S.omega = S.omega :=
  ⟨omega_rP_comm S, by rw [rP_mul_r, projDiag_omega]⟩
