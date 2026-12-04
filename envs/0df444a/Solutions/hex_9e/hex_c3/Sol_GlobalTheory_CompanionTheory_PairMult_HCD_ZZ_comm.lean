-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.HCD.ZZ_comm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:22:24.530206+00:00
-- url     : https://prove2.me/submissions/292811a2-633a-4025-a3de-85ce02c7dc3e

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}
theorem solution (h : PairRel E1 E2) (x : Bool × Fin n × Fin n) :
    adZ (ZZ lev E1 E2) (op E1 E2 x) =
      (((lev x.2.1 : ℕ) : ℂ) - ((lev x.2.2 : ℕ) : ℂ)) • op E1 E2 x := by
  obtain ⟨h1, h2, hc⟩ := h
  obtain ⟨b, i, j⟩ := x
  have hE : ∀ (E F : Fin n → Fin n → Module.End ℂ V), GlRel E → (∀ c, Commute (F c c) (E i j)) →
      ∑ c : Fin n, ((lev c : ℕ) : ℂ) • ((E c c + F c c) * E i j - E i j * (E c c + F c c)) =
        (((lev i : ℕ) : ℂ) - ((lev j : ℕ) : ℂ)) • E i j := by
    intro E F hE hF
    have e : ∀ c, (E c c + F c c) * E i j - E i j * (E c c + F c c) =
        (if c = i then E c j else 0) - (if j = c then E i c else 0) := by
      intro c
      rw [← hE c c i j, add_mul, mul_add, (hF c).eq]
      abel
    simp_rw [e, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_smul]
  have hZ : ∀ T : Module.End ℂ V, adZ (ZZ lev E1 E2) T =
      ∑ c : Fin n, ((lev c : ℕ) : ℂ) • ((E1 c c + E2 c c) * T - T * (E1 c c + E2 c c)) := by
    intro T
    simp only [adZ, ZZ, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  cases b
  · simp only [op, Bool.false_eq_true, ↓reduceIte]
    rw [hZ]
    have := hE E2 E1 h2 (fun c => hc c c i j)
    simp_rw [add_comm (E1 _ _) (E2 _ _)]
    exact this
  · simp only [op, ↓reduceIte]
    rw [hZ]
    exact hE E1 E2 h1 (fun c => (hc i j c c).symm)
