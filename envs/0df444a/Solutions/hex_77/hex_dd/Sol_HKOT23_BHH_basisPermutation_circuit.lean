-- Prove2me | solution 1 for HKOT23.BHH.basisPermutation_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:41.277764+00:00
-- url     : https://prove2.me/submissions/310c4b0d-f6df-4cd8-8084-134f808d1465

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_3d.hex_0d.Def_HKOT23Verified_HKOT23HypercubeSwaps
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
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_d9.hex_00.Thm_HKOT23_BHH_basis_swap_mem_of_support
import Theorems.hex_4b.hex_b2.Thm_HKOT23_BHH_generated_small_gate_circuit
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {b : ℕ} (σ : Equiv.Perm (Qubits b)) :
    ∃ c : Circuit QuantumLTF.Membership.gates12 b,c.unitary=(HKOT23.BHH.basisPermutationHom σ).val :=
  HKOT23.BHH.generated_small_gate_circuit _ (HKOT23.BHH.basisPermutation_mem_smallGate σ)
