-- Prove2me | solution 1 for GlobalTheory.HolDict.TorusLaw.torEl_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:18:44.79115+00:00
-- url     : https://prove2.me/submissions/e67fa267-19c9-4778-b9c5-89618f33ff2f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
omit [Fintype ι] [DecidableEq ι]
theorem solution (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) (s s' : ι → Fin n → ℝ) :
    torEl x₀ (s + s') = torEl x₀ s * torEl x₀ s' := by
  have hu : ∀ τ, IsUnit (x₀ τ).det := by
    intro τ
    have h1 := congrArg Matrix.det (h τ).2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have hne : ∏ a : Fin n, -((ReciprocityTheory.ChartRestriction.G.FD.sgn (q τ) (a : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a _ => by
        unfold ReciprocityTheory.ChartRestriction.G.FD.sgn; split_ifs <;> norm_num
    refine isUnit_iff_ne_zero.2 fun h0 => hne ?_
    rw [← h1, h0, mul_zero]
  funext τ
  simp only [torEl, Pi.mul_apply]
  rw [show (x₀ τ * diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) * (x₀ τ)⁻¹) *
      (x₀ τ * diagonal (fun a => Complex.exp ((s' τ a : ℂ) * Complex.I)) * (x₀ τ)⁻¹) =
      x₀ τ * diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) * ((x₀ τ)⁻¹ * x₀ τ) *
      diagonal (fun a => Complex.exp ((s' τ a : ℂ) * Complex.I)) * (x₀ τ)⁻¹ by simp only [Matrix.mul_assoc]]
  rw [Matrix.nonsing_inv_mul _ (hu τ), Matrix.mul_one]
  rw [show (fun a => Complex.exp (((s + s') τ a : ℝ) * Complex.I)) =
      fun a => Complex.exp ((s τ a : ℂ) * Complex.I) * Complex.exp ((s' τ a : ℂ) * Complex.I) from
      funext fun a => by rw [← Complex.exp_add]; simp only [Pi.add_apply, Complex.ofReal_add]; ring_nf]
  rw [← Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
