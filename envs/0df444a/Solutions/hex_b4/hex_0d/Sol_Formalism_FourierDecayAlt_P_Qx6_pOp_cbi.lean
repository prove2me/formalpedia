-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.pOp_cbi
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:12:37.202807+00:00
-- url     : https://prove2.me/submissions/a6bb2f7f-3899-4a9b-885c-615746641e19

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace Aux
theorem sk1e {k r : ℕ} (l : Fin r) (hh : mdim k r l.castSucc - 1 = mdim k r l.succ + 1) :
    skip1 (e0 k l) = bS (v0 k l) (es0 k l) ∘ Fin.cast hh := by
  funext j
  apply Fin.ext
  have hm := mdim_eq k l
  have hj := j.isLt
  rw [Function.comp_apply]
  unfold Q.skip1 Q.bS
  rw [if_neg (by simp [Qx6.e0])]
  by_cases h : j.val < mdim k r l.succ
  · have e : Fin.cast hh j = (⟨j.val, h⟩ : Fin (mdim k r l.succ)).castSucc := Fin.ext rfl
    rw [e, Fin.snoc_castSucc]
    rfl
  · have e : Fin.cast hh j = Fin.last _ := Fin.ext (by simp; omega)
    rw [e, Fin.snoc_last]
    show j.val + 1 = mdim k r l.succ + 1
    omega

theorem sk1es {k r : ℕ} (l : Fin r) (hh : mdim k r l.castSucc - 1 = mdim k r l.succ + 1) :
    skip1 (es0 k l) = bE (e0 k l) (v0 k l) ∘ Fin.cast hh := by
  funext j
  apply Fin.ext
  have hm := mdim_eq k l
  have hj := j.isLt
  rw [Function.comp_apply]
  unfold Q.skip1 Q.bE
  have hlt : j.val < (es0 k l).val := by show j.val < mdim k r l.succ + 1; omega
  rw [if_pos hlt]
  rcases Nat.eq_zero_or_pos j.val with h | h
  · have e : Fin.cast hh j = 0 := Fin.ext (by simp [h])
    rw [e, Fin.cons_zero]
    exact h
  · have e : Fin.cast hh j = (⟨j.val - 1, by omega⟩ : Fin (mdim k r l.succ)).succ := Fin.ext (by simp; omega)
    rw [e, Fin.cons_succ]
    show j.val = j.val - 1 + 1
    omega

theorem sk2 {k r : ℕ} (l : Fin r) (hh : mdim k r l.castSucc - 2 = mdim k r l.succ) :
    skip2 (e0 k l) (es0 k l) = v0 k l ∘ Fin.cast hh := by
  funext j
  apply Fin.ext
  have hm := mdim_eq k l
  have hj := j.isLt
  rw [Function.comp_apply]
  unfold Q.skip2
  rw [if_neg (by simp [Qx6.e0]), if_pos (by show j.val + 1 < mdim k r l.succ + 1; omega)]
  rfl

theorem idb {k r : ℕ} (l : Fin r) :
    (id : Fin (mdim k r l.castSucc) → Fin (mdim k r l.castSucc)) =
      bE (e0 k l) (bS (v0 k l) (es0 k l)) ∘ Fin.cast (mdim_eq k l) := by
  funext j
  have hm := mdim_eq k l
  have hj := j.isLt
  rw [Function.comp_apply]
  unfold Q.bE Q.bS
  rcases Nat.eq_zero_or_pos j.val with h | h
  · have e : Fin.cast (mdim_eq k l) j = 0 := Fin.ext (by simp [h])
    rw [e, Fin.cons_zero]
    exact Fin.ext h
  · have e : Fin.cast (mdim_eq k l) j = (⟨j.val - 1, by omega⟩ : Fin (mdim k r l.succ + 1)).succ :=
      Fin.ext (by simp; omega)
    rw [e, Fin.cons_succ]
    by_cases h2 : j.val - 1 < mdim k r l.succ
    · have e2 : (⟨j.val - 1, by omega⟩ : Fin (mdim k r l.succ + 1))
          = (⟨j.val - 1, h2⟩ : Fin (mdim k r l.succ)).castSucc := Fin.ext rfl
      rw [e2, Fin.snoc_castSucc]
      apply Fin.ext
      show j.val = j.val - 1 + 1
      omega
    · have e2 : (⟨j.val - 1, by omega⟩ : Fin (mdim k r l.succ + 1)) = Fin.last _ := Fin.ext (by simp; omega)
      rw [e2, Fin.snoc_last]
      apply Fin.ext
      show j.val = mdim k r l.succ + 1
      omega

theorem qc {A : Type*} [Ring A] [Algebra ℂ A] {n t t' : ℕ} (E : Fin n → Fin n → A) (h : t = t')
    (a b : Fin t' → Fin n) (u : ℂ) :
    qminor E (a ∘ Fin.cast h) (b ∘ Fin.cast h) u = qminor E a b u := by
  subst h; rfl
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
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem _root_.solution (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) :
    pOp l (fun x : Fin r → ℂ => (star (x l))⁻¹) c = 0  := by
  have hl : c l ≠ 0 := hc l
  have hp : HasFDerivAt (fun x : Fin r → ℂ => x l) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) l) c :=
    hasFDerivAt_apply l c
  have hs : HasFDerivAt (fun x : Fin r → ℂ => star (x l))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) l)) c :=
    (Complex.conjCLE.hasFDerivAt).comp c hp
  have h0 : star (c l) ≠ 0 := star_ne_zero.2 hl
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) h0).comp c hs
  have hf : fderiv ℝ (fun x : Fin r → ℂ => (star (x l))⁻¹) c = _ := hi.fderiv
  unfold pOp
  rw [if_pos hc]
  unfold wirt
  rw [hf]
  simp [ContinuousLinearMap.mulLeftRight_apply, Complex.star_def]
  right
  linear_combination (-(((starRingEnd ℂ) (c l))⁻¹) ^ 2) * Complex.I_sq

