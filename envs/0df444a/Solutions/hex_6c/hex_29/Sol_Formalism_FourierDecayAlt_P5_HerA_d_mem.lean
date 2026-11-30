-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.d_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:40:08.210838+00:00
-- url     : https://prove2.me/submissions/2ef95bdb-d422-45a3-9bec-c7eacc439481

import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr

namespace Aux
section
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}

theorem eU_mem (a : S) (i j : Fin 2) : (eU a i j : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 := by
  intro x y
  unfold Wd.eU
  rw [Matrix.of_apply]
  split_ifs
  · exact 𝒜.one_mem
  · exact 𝒜.zero_mem

theorem io_mem {x : A} (hx : x ∈ 𝒜) : (Wd.io x : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 := by
  intro i j
  rw [show (Wd.io x : SlopeTestRemainingChoices S A) = Matrix.diagonal (fun _ => x) from rfl, Matrix.diagonal_apply]
  split_ifs
  · exact hx
  · exact 𝒜.zero_mem

theorem e2_mul {M N : M2 (SlopeTestRemainingChoices S A)} (hM : E2 𝒜 M) (hN : E2 𝒜 N) : E2 𝒜 (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem (fun k _ => mul_mem (hM i k) (hN k j))

theorem e2_one : E2 𝒜 (1 : M2 (SlopeTestRemainingChoices S A)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem e2_refl (D : ℂ) (P : M2 (SlopeTestRemainingChoices S A)) (hP : E2 𝒜 P) :
    E2 𝒜 ((D - 1)⁻¹ • (D • (1 : M2 (SlopeTestRemainingChoices S A)) - P)) := by
  intro i j
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
  exact (entSub 𝒜).smul_mem (sub_mem ((entSub 𝒜).smul_mem (e2_one i j) D) (hP i j)) _

theorem rh (a : S) (D : ℂ) : E2 𝒜 (Rh0 (K := ℂ) a D : M2 (SlopeTestRemainingChoices S A)) :=
  e2_refl D _ (fun _ _ => eU_mem a _ _)

theorem rht (b : S) (D : ℂ) : E2 𝒜 (Rht0 (K := ℂ) b D : M2 (SlopeTestRemainingChoices S A)) :=
  e2_refl D _ (fun _ _ => eU_mem b _ _)

theorem ttw (QQ : ℂ → M2 A) (hQ : ∀ Y : ℂ, star Y = Y → ∀ a b, QQ Y a b ∈ 𝒜) (w : List (Letter ℂ S))
    (hw : ∀ Y : ℂ, star Y = Y → E2 𝒜 (lift0 (QQ Y) : M2 (SlopeTestRemainingChoices S A)))
    : True := trivial

theorem lift (QQ : ℂ → M2 A) (hQ : ∀ Y : ℂ, star Y = Y → ∀ a b, QQ Y a b ∈ 𝒜) (Y : ℂ) (hY : star Y = Y) :
    E2 𝒜 (lift0 (QQ Y) : M2 (SlopeTestRemainingChoices S A)) := fun i j => io_mem (hQ Y hY i j)

theorem word (QQ : ℂ → M2 A) (hQ : ∀ Y : ℂ, star Y = Y → ∀ a b, QQ Y a b ∈ 𝒜) (w : List (Letter ℂ S))
    (Y : ℂ) (hY : star Y = Y) : E2 𝒜 (TTw QQ w Y : M2 (SlopeTestRemainingChoices S A)) := by
  induction w with
  | nil => exact lift QQ hQ Y hY
  | cons l w ih =>
    show E2 𝒜 (if l.plus then TTw QQ w Y * Rh0 l.intersection_update_fsHerm_neg_one (Y - l.pt)
      else Rht0 l.intersection_update_fsHerm_neg_one (l.pt - Y) * TTw QQ w Y)
    split_ifs
    · exact e2_mul ih (rh _ _)
    · exact e2_mul (rht _ _) ih

theorem ins_mem (a : S) (M : M2 (SlopeTestRemainingChoices S A)) (hM : E2 𝒜 M) : ins a M ∈ entSub 𝒜 := by
  unfold Wd.ins
  exact sum_mem (fun i _ => sum_mem (fun j _ => mul_mem (eU_mem a i j) (hM i j)))
end
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}
theorem _root_.solution (L : LevelData A r) (st : Start A) (f : FrameData S A) (hC : Cl 𝒜 st f)
    (hz : ∀ g ∈ zfns L, g ∈ 𝒜) : f.d L ∈ entSub 𝒜  := by
  unfold Formalism.FourierDecayAlt.Fr.FrameData.d Formalism.FourierDecayAlt.Fr.wt
  refine mul_mem (pow_mem (Aux.io_mem ?_) _) hC.2.2.1
  refine mul_mem (mul_mem (hz _ ?_) (hz _ ?_)) (hz _ ?_)
  all_goals simp [Formalism.FourierDecayAlt.Fr.zfns]

