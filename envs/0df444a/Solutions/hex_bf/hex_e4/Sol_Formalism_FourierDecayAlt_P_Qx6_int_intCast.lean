-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.int_intCast
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:12:36.72572+00:00
-- url     : https://prove2.me/submissions/c30eb160-a75f-42db-aefb-61793955c381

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
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀)
variable {ρ VL}
theorem _root_.solution (n : ℤ) : IntQ ρ VL (n : Module.End ℂ V₀) (n : Module.End ℂ V₁)  := by
  refine ⟨fun F hF => ?_, fun F _ => ?_⟩
  · rw [Module.End.intCast_apply]
    exact VL.toAddSubgroup.zsmul_mem hF n
  · rw [Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul]

