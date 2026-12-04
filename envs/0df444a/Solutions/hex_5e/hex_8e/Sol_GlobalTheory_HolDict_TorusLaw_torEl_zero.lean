-- Prove2me | solution 1 for GlobalTheory.HolDict.TorusLaw.torEl_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:17:29.910254+00:00
-- url     : https://prove2.me/submissions/3f9b9a1a-a79f-40b6-a88f-836fba54fb0a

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
theorem solution (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) : torEl x₀ 0 = 1 := by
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
  simp only [torEl, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Pi.one_apply]
  rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_nonsing_inv _ (hu τ)]
