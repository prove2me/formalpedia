-- Prove2me | solution 1 for HKOT23.BHH.twoLevel_unitary_realization
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:41.910039+00:00
-- url     : https://prove2.me/submissions/d05aff74-c5c3-44d1-8864-611e5173eaaf

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_3d.hex_0d.Def_HKOT23Verified_HKOT23HypercubeSwaps
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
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
import Theorems.hex_d9.hex_00.Thm_HKOT23_BHH_basis_swap_mem_of_support
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_fa.hex_76.Thm_HKOT23_BHH_patternControlUnitary_entry
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH



theorem basis_swap_mem {b : ℕ} (x y : Qubits b) :
    Equiv.swap x y ∈ generatedBasisPermutations b := by
  cases b with
  | zero =>
    have he : x=y := Subsingleton.elim _ _
    subst y
    rw [Equiv.swap_self]
    exact Subgroup.one_mem _
  | succ n => exact basis_swap_mem_of_support Finset.univ x y (by simp)

theorem generatedBasisPermutations_eq_top (b : ℕ) : generatedBasisPermutations b=⊤ := by
  apply top_unique
  rw [← Equiv.Perm.closure_isSwap]
  apply (Subgroup.closure_le _).mpr
  rintro σ ⟨x,y,_,rfl⟩
  exact basis_swap_mem x y

/-- Every computational-basis permutation is exactly realizable by a
finite circuit of one- and two-qubit gates, with no ancilla. No size estimate is asserted. -/
theorem basisPermutation_mem_smallGate {b : ℕ} (σ : Equiv.Perm (Qubits b)) :
    basisPermutationHom σ ∈ smallGateGeneratedGroup b := by
  change σ ∈ generatedBasisPermutations b
  rw [generatedBasisPermutations_eq_top]
  exact Subgroup.mem_top σ



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH









theorem small_gate_mem_generated {k b : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (U : Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin b) :
    registerEmbeddingHom w U ∈ smallGateGeneratedGroup b := by
  exact Subgroup.subset_closure ⟨k,hk,hk2,U,w,rfl⟩





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH



theorem basisPermutationHom_entry {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    (basisPermutationHom σ).val x y=if x=σ y then 1 else 0 := by
  classical
  simp [basisPermutationHom,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,
    PEquiv.toMatrix,Equiv.eq_symm_apply,eq_comm]



theorem basisPermutationHom_conjugate {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (A : Matrix α α ℂ) :
    (basisPermutationHom σ).val*A*(basisPermutationHom σ⁻¹).val=
      A.submatrix σ.symm σ.symm := by
  change σ.symm.toPEquiv.toMatrix*A*σ.toPEquiv.toMatrix=_
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl



theorem flipSetEquiv_empty (b : ℕ) : flipSetEquiv (∅ : Finset (Fin b))=1 := by
  ext x i
  simp [flipSetEquiv]

theorem flipSetEquiv_insert {b : ℕ} (s : Finset (Fin b)) (i : Fin b) (hi : i ∉ s) :
    flipSetEquiv (insert i s)=flipSetEquiv {i}*flipSetEquiv s := by
  ext x j
  by_cases h : j=i
  · subst j; simp [flipSetEquiv,hi]
  · simp [flipSetEquiv,h]

theorem flipSetEquiv_singleton_mem_smallGate {b : ℕ} (i : Fin b) :
    basisPermutationHom (flipSetEquiv {i}) ∈ smallGateGeneratedGroup b := by
  classical
  let g := pauliXApp i
  have hg := small_gate_mem_generated (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (⟨g.gate.mat,g.mem.1⟩ : Matrix.unitaryGroup (Qubits 1) ℂ) g.wires
  have he : basisPermutationHom (flipSetEquiv {i})=
      registerEmbeddingHom g.wires ⟨g.gate.mat,g.mem.1⟩ := by
    apply Subtype.ext
    ext x y
    rw [basisPermutationHom_entry]
    change (if x=flipSetEquiv {i} y then (1:ℂ) else 0)=
      embedOp (pauliXApp i).gate.mat (pauliXApp i).wires x y
    rw [pauliXApp,embedOp_gate1App_entry]
    have heq : x=flipSetEquiv {i} y ↔
        (∀ j,j ≠ i → x j=y j) ∧ x i= !y i := by
      constructor
      · intro h; subst x; simp [flipSetEquiv]
      · rintro ⟨hoff,hi⟩
        funext j
        by_cases h : j=i
        · subst j; simpa [flipSetEquiv] using hi
        · simpa [flipSetEquiv,h] using hoff j h
    simp only [heq]
    by_cases hoff : ∀ j,j ≠ i → x j=y j
    · rw [if_pos hoff]
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy,pauliX] <;> exact hoff
    · simp [hoff]
  exact he.symm ▸ hg

/-- Arbitrary positive/negative control patterns can be selected using
only one-qubit X gates; no extra qubit is used. -/
theorem flipSetEquiv_mem_smallGate {b : ℕ} (s : Finset (Fin b)) :
    basisPermutationHom (flipSetEquiv s) ∈ smallGateGeneratedGroup b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [flipSetEquiv_empty,map_one]; exact Subgroup.one_mem _
  | @insert i s hi ih =>
    rw [flipSetEquiv_insert s i hi,map_mul]
    exact Subgroup.mul_mem _ (flipSetEquiv_singleton_mem_smallGate i) ih

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

















theorem patternControlUnitary_mem_smallGate {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    patternControlUnitary pat U ∈ smallGateGeneratedGroup (n+1) := by
  have h := flipSetEquiv_mem_smallGate (patternFlipSet pat)
  have h' : basisPermutationHom ((flipSetEquiv (patternFlipSet pat))⁻¹) ∈
      smallGateGeneratedGroup (n+1) := by
    rw [map_inv]
    exact Subgroup.inv_mem _ h
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (flipSetEquiv_mem_smallGate _) (multiControlUnitary_mem_smallGate n U))
    h'





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

theorem patternControlUnitary_off {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) (x y : Qubits (n+1))
    (h : Fin.tail x ≠ pat ∨ Fin.tail y ≠ pat) :
    (patternControlUnitary pat U).val x y=(1:Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ) x y := by
  classical
  obtain ⟨t,r,rfl⟩ : ∃ t r,x=Fin.cons t r := ⟨x 0,Fin.tail x,(Fin.cons_self_tail x).symm⟩
  obtain ⟨u,s,rfl⟩ : ∃ u s,y=Fin.cons u s := ⟨y 0,Fin.tail y,(Fin.cons_self_tail y).symm⟩
  simp only [Fin.tail_cons] at h
  rw [patternControlUnitary_entry]
  by_cases hrs : r=s
  · subst s
    have hr : r ≠ pat := h.elim id id
    simp [hr,Matrix.one_apply,Fin.cons_inj]
  · simp [hrs,Matrix.one_apply,Fin.cons_inj]



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {n : ℕ} (e : Bool ↪ Qubits (n+1))
    (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ W : Matrix.unitaryGroup (Qubits (n+1)) ℂ,
      W ∈ HKOT23.BHH.smallGateGeneratedGroup (n+1) ∧
      (∀ t u,W.val (e t) (e u)=U.val t u) ∧
      (∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e →
        W.val x y=(1:Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ) x y) := by
  classical
  let pat : Qubits n := fun _ => true
  let e₀ : Bool ↪ Qubits (n+1) := ⟨fun t => Fin.cons t pat,by
    intro t u h
    exact congrFun h 0⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
  let W := HKOT23.BHH.basisPermutationHom σ*HKOT23.BHH.patternControlUnitary pat U*HKOT23.BHH.basisPermutationHom σ⁻¹
  have hW : W ∈ HKOT23.BHH.smallGateGeneratedGroup (n+1) := by
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (HKOT23.BHH.basisPermutation_mem_smallGate σ)
      (HKOT23.BHH.patternControlUnitary_mem_smallGate pat U)) (HKOT23.BHH.basisPermutation_mem_smallGate σ⁻¹)
  have hentry (x y : Qubits (n+1)) :
      W.val x y=(HKOT23.BHH.patternControlUnitary pat U).val (σ.symm x) (σ.symm y) := by
    change ((HKOT23.BHH.basisPermutationHom σ).val*(HKOT23.BHH.patternControlUnitary pat U).val*
      (HKOT23.BHH.basisPermutationHom σ⁻¹).val) x y=_
    rw [HKOT23.BHH.basisPermutationHom_conjugate]
    rfl
  have hσ' (t : Bool) : σ.symm (e t)=Fin.cons t pat := by
    rw [← hσ t,σ.symm_apply_apply]
    rfl
  refine ⟨W,hW,?_,?_⟩
  · intro t u
    rw [hentry,hσ',hσ',HKOT23.BHH.patternControlUnitary_entry]
    simp
  · intro x y h
    rw [hentry]
    have hoff (z : Qubits (n+1)) (hz : z ∉ Set.range e) : Fin.tail (σ.symm z) ≠ pat := by
      intro he
      apply hz
      refine ⟨(σ.symm z) 0,?_⟩
      have hh := hσ ((σ.symm z) 0)
      change σ (Fin.cons ((σ.symm z) 0) pat)=e ((σ.symm z) 0) at hh
      rw [← he,Fin.cons_self_tail,σ.apply_symm_apply] at hh
      exact hh.symm
    rw [HKOT23.BHH.patternControlUnitary_off pat U _ _ (h.imp (hoff x) (hoff y))]
    simp [Matrix.one_apply]
