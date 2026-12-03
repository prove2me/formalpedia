-- Prove2me | solution 1 for HKOT23.BHH.fix_finite_columns
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:03.92442+00:00
-- url     : https://prove2.me/submissions/69d1c917-534d-4f3f-b52e-b527902df5c0

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_c3.hex_0c.Thm_HKOT23_BHH_eliminate_vector_coordinates
import Theorems.hex_d2.hex_e9.Thm_HKOT23_BHH_phase_on_coordinate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix

namespace HKOT23.BHH



/-- A fixed unitary column forces the corresponding row to be fixed. -/
theorem unitary_row_of_fixed_column {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (i : α)
    (hi : U.val*ᵥ(Pi.single i (1:ℂ))=Pi.single i 1) (j : α) :
    U.val i j=(1:Matrix α α ℂ) i j := by
  classical
  have hcol (k : α) : U.val k i=(Pi.single i (1:ℂ) : α → ℂ) k := by
    simpa using congrFun hi k
  have h := congrArg (fun M : Matrix α α ℂ => M i j)
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  simpa [Matrix.mul_apply,Matrix.star_apply,hcol,Pi.single_apply] using h

theorem unitary_single_column_phase {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (i : α) (hzero : ∀ k,k ≠ i → U.val k i=0) :
    star (U.val i i)*U.val i i=1 := by
  classical
  have h := congrArg (fun M : Matrix α α ℂ => M i i)
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,ite_true] at h
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro k _ hki
    rw [hzero k hki,mul_zero]
  · simp

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (s : Finset α) (U : Matrix.unitaryGroup α ℂ) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      ∀ i ∈ s,(W*U).val*ᵥ(Pi.single i (1:ℂ))=Pi.single i 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,K.one_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨W,hW,hfixed⟩ := ih
    let R := W*U
    let target : Finset α := Finset.univ \ insert i s
    have hit : i ∉ target := by simp [target]
    obtain ⟨V,hV,hzero,hVfix⟩ := HKOT23.BHH.eliminate_vector_coordinates K hK i target hit
      (R.val*ᵥ(Pi.single i (1:ℂ)))
    let T := V*R
    have hTfixed (k : α) (hk : k ∈ s) : T.val*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1 := by
      have hki : k ≠ i := by intro he; subst k; exact hi hk
      have hkt : k ∉ insert i target := by simp [target,hki,hk]
      change (V.val*R.val)*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1
      rw [← Matrix.mulVec_mulVec,hfixed k hk,hVfix k hkt]
    have hTzero (k : α) (hki : k ≠ i) : T.val k i=0 := by
      by_cases hk : k ∈ s
      · have hh := HKOT23.BHH.unitary_row_of_fixed_column T k (hTfixed k hk) i
        simpa [Matrix.one_apply,hki] using hh
      · have hkt : k ∈ target := by simp [target,hki,hk]
        have hh := hzero k hkt
        change (V.val*ᵥR.val*ᵥ(Pi.single i (1:ℂ))) k=0 at hh
        rw [Matrix.mulVec_mulVec] at hh
        simpa [T] using hh
    have hphase := HKOT23.BHH.unitary_single_column_phase T i hTzero
    have hphase' : star (T.val i i)*star (star (T.val i i))=1 := by simpa using hphase
    obtain ⟨Q,hQ,hQmat⟩ := HKOT23.BHH.phase_on_coordinate K hK i (star (T.val i i)) hphase'
    let Z := Q*V*W
    have hZ : Z ∈ K := K.mul_mem (K.mul_mem hQ hV) hW
    have hprod : Z*U=Q*T := by simp only [Z,T,R,mul_assoc]
    refine ⟨Z,hZ,?_⟩
    intro k hk
    rw [hprod]
    change (Q.val*T.val)*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1
    rw [← Matrix.mulVec_mulVec]
    rcases Finset.mem_insert.mp hk with hki | hk
    · subst k
      have hcol : T.val*ᵥ(Pi.single i (1:ℂ))=Pi.single i (T.val i i) := by
        ext k
        by_cases hki : k=i
        · subst k; simp
        · simp [Pi.single_apply,hki,hTzero k hki]
      rw [hcol,hQmat]
      ext k
      by_cases hki : k=i
      · subst k; simpa [Matrix.mulVec_diagonal,Pi.single_apply] using hphase
      · simp [Matrix.mulVec_diagonal,Pi.single_apply,hki]
    · rw [hTfixed k hk,hQmat]
      have hki : k ≠ i := by intro he; subst k; exact hi hk
      ext l
      by_cases hlk : l=k
      · subst l; simp [Matrix.mulVec_diagonal,Pi.single_apply,hki]
      · simp [Matrix.mulVec_diagonal,Pi.single_apply,hlk]
