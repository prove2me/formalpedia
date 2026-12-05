-- Prove2me | solution 1 for PositivityTheory.RL.Fock.exists_fock
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:31:44.756583+00:00
-- url     : https://prove2.me/submissions/6aebf18c-5518-4c87-9bfb-5ffdedfcd8ac

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_00.hex_01.Thm_PositivityTheory_RL_Fock_eq_zero_of_stable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open MvPolynomial
variable {L : Type} {S : Type} [AddCommGroup S] [Module ℂ S]
theorem solution [DecidableEq L] (Z d : L → Module.End ℂ S) (hZ : ∀ l l', Z l * Z l' = Z l' * Z l)
    (hd : ∀ l l', d l * Z l' = Z l' * d l + if l = l' then 1 else 0) (G : S) (hG : G ≠ 0) (h0 : ∀ l, d l G = 0) :
    ∃ φ : MvPolynomial L ℂ →ₗ[ℂ] S, Function.Injective φ ∧ (∀ l P, φ (X l * P) = Z l (φ P)) ∧
      ∀ l P, φ (pderiv l P) = d l (φ P) := by
  have hc : ∀ a ∈ Set.range Z, ∀ b ∈ Set.range Z, a * b = b * a := by
    rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩
    exact hZ l l'
  letI : CommRing (Algebra.adjoin ℂ (Set.range Z)) := Algebra.adjoinCommRingOfComm ℂ hc
  let e : MvPolynomial L ℂ →ₐ[ℂ] Module.End ℂ S := (Algebra.adjoin ℂ (Set.range Z)).val.comp
    (aeval fun l => (⟨Z l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range Z)))
  have he : ∀ l, e (X l) = Z l := fun l => by simp [e]
  let φ : MvPolynomial L ℂ →ₗ[ℂ] S := (LinearMap.applyₗ G).comp e.toLinearMap
  have hφ : ∀ P, φ P = e P G := fun P => rfl
  have hX : ∀ l P, φ (X l * P) = Z l (φ P) := fun l P => by rw [hφ, hφ, map_mul, he]; rfl
  have hCa : ∀ a : ℂ, φ (C a) = a • G := fun a => by
    rw [hφ, ← algebraMap_eq, AlgHom.commutes]; rfl
  have hp : ∀ l P, φ (pderiv l P) = d l (φ P) := fun l P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [pderiv_C, map_zero, hCa, map_smul, h0, smul_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [mul_comm p, hX, pderiv_mul, map_add, hX, hp, ← Module.End.mul_apply (d l), hd, add_comm]
      by_cases h : l = j
      · subst h; simp
      · simp [h, pderiv_X_of_ne (Ne.symm h)]
  refine ⟨φ, ?_, hX, hp⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro P hP
  refine eq_zero_of_stable (LinearMap.ker φ) (fun l P hP => ?_) (fun a ha => ?_) (P.totalDegree + 1) P hP fun α hα => ?_
  · rw [LinearMap.mem_ker] at hP ⊢
    rw [hp, hP, map_zero]
  · rw [LinearMap.mem_ker, hCa] at ha
    exact (smul_eq_zero.1 ha).resolve_right hG
  · exact Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 hα))
