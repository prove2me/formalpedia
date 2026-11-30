-- Prove2me | solution 1 for BookProof.ChapterH8.compress_aeval_comp_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T17:54:51.207547+00:00
-- url     : https://prove2.me/submissions/ff7b48a5-550a-429d-a88d-dc6234466ac6

-- Generated from ChapterH8.lean — solution of BookProof.ChapterH8.compress_aeval_comp_intertwine
import Mathlib
import Definitions.hex_70.hex_ed.Def_ChapterH8
import Theorems.hex_dd.hex_80.Thm_BookProof_ChapterH8_compress_pow_comp_intertwine
import Definitions.hex_f7.hex_12.Def_ChapterH5
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Definitions.hex_99.hex_7d.Def_ChapterH4
open BookProof.ChapterH8



open ContinuousLinearMap

noncomputable section


open BookProof.ChapterH4 BookProof.ChapterH5 BookProof.ChapterH6
open BookProof.ChapterH4

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
theorem solution (Vn : F →L[ℂ] E) (Vm : G →L[ℂ] E) (J : F →L[ℂ] G)
    (X : E →L[ℂ] E) (hJ : Vn = Vm.comp J)
    (hVm : (adjoint Vm).comp Vm = ContinuousLinearMap.id ℂ G)
    (hJJ : (adjoint J).comp J = ContinuousLinearMap.id ℂ F)
    (hinvn : ∀ x : F, ∃ y : F, X (Vn x) = Vn y) (p : Polynomial ℂ) :
    (Polynomial.aeval (compress Vm X) p).comp J
      = J.comp (Polynomial.aeval (compress Vn X) p) := by

  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hq]
  | monomial k c =>
      have h := compress_pow_comp_intertwine Vn Vm J X hJ hVm hJJ hinvn k
      ext x
      have hx := congrArg (fun f : F →L[ℂ] G => f x) h
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at hx
      simp only [Polynomial.aeval_monomial, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.mul_apply]
      rw [hx]
      simp [Algebra.algebraMap_eq_smul_one]
