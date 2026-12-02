-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.prW_cvec
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:18:54.795884+00:00
-- url     : https://prove2.me/submissions/2c133a76-af27-4b1c-ab2f-083c5341956a

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}
theorem _root_.solution (hz' : inWb k r z') (hν : inWb k r ν') (hνz : herm (Hpk k r) ν' z' = 0)
    (hzz0 : herm (Hpk k r) z' z' ≠ 0) (c : Co r) : D.prW k r z' (cvec k z' ν' c) = c.2.2.2 • ν'  := by
  have hvb : (fun i : Fin (2 * r + k + 1) => if r ≤ i.val ∧ i.val ≤ r + k then cvec k z' ν' c i else 0)
      = c.2.2.1 • z' + c.2.2.2 • ν' := by
    funext i
    by_cases hi : r ≤ i.val ∧ i.val ≤ r + k
    · rw [if_pos hi]
      have h1 : ∀ a : Fin r, ee k r a i = 0 := by
        intro a
        have hne : i ≠ eI k r a := by
          intro h; have := congrArg Fin.val h; simp [eI] at this; have := a.isLt; omega
        simp [ee, bvec, Pi.single_apply, hne]
      have h2 : ∀ a : Fin r, es k r a i = 0 := by
        intro a
        have hne : i ≠ esI k r a := by
          intro h; have := congrArg Fin.val h; simp [esI] at this; have := a.isLt; omega
        simp [es, bvec, Pi.single_apply, hne]
      simp [cvec, Finset.sum_apply, h1, h2]
    · rw [if_neg hi]
      have := hz' i (by omega)
      have := hν i (by omega)
      simp [*]
  have hh : herm (Hpk k r) (c.2.2.1 • z' + c.2.2.2 • ν') z' = c.2.2.1 * herm (Hpk k r) z' z' := by
    unfold herm at hνz hzz0 ⊢
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, hνz]
  simp only [D.prW]
  rw [hvb, hh, mul_div_cancel_right₀ _ hzz0]
  abel

