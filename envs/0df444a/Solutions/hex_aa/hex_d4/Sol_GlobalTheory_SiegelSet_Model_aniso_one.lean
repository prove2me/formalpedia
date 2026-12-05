-- Prove2me | solution 1 for GlobalTheory.SiegelSet.Model.aniso_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:40:23.697311+00:00
-- url     : https://prove2.me/submissions/6e5cc5ef-a5c4-4753-87f6-d92a3c92b953

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
theorem solution (h : IsCMExt F E σ) (z : Fin n → E) (hz : hE σ (1 : Matrix (Fin n) (Fin n) E) z z = 0) : z = 0 := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have e : ∑ i, σ (z i) * z i = 0 := by
    simpa [hE, Formalism.UG.hform, Matrix.one_apply] using hz
  have e2 := congrArg (fun x => (τ x).re) e
  simp only [map_sum, map_mul, h.2.2.2, map_zero, Complex.zero_re, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at e2
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (τ (z i))).1 e2 i (Finset.mem_univ i)
  exact τ.injective (by simpa using this)
