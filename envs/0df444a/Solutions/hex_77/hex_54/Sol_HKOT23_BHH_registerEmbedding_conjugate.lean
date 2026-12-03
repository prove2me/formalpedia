-- Prove2me | solution 1 for HKOT23.BHH.registerEmbedding_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:50.513188+00:00
-- url     : https://prove2.me/submissions/0c8896c7-ecca-4746-adba-1a75e5aef081

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH







theorem basisPermutationHom_conjugate {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (A : Matrix α α ℂ) :
    (basisPermutationHom σ).val*A*(basisPermutationHom σ⁻¹).val=
      A.submatrix σ.symm σ.symm := by
  change σ.symm.toPEquiv.toMatrix*A*σ.toPEquiv.toMatrix=_
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl











end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {k b : ℕ} (w : Fin k ↪ Fin b)
    (σ : Equiv.Perm (Fin b)) (U : Matrix.unitaryGroup (Qubits k) ℂ) :
    HKOT23.BHH.basisPermutationHom (HKOT23.BHH.wirePermutation σ)*HKOT23.BHH.registerEmbeddingHom w U*
      HKOT23.BHH.basisPermutationHom ((HKOT23.BHH.wirePermutation σ)⁻¹)=
        HKOT23.BHH.registerEmbeddingHom (w.trans σ.toEmbedding) U := by
  classical
  apply Subtype.ext
  change (HKOT23.BHH.basisPermutationHom (HKOT23.BHH.wirePermutation σ)).val*(HKOT23.BHH.registerEmbeddingHom w U).val*
    (HKOT23.BHH.basisPermutationHom ((HKOT23.BHH.wirePermutation σ)⁻¹)).val=_
  rw [HKOT23.BHH.basisPermutationHom_conjugate]
  ext x y
  change embedOp U.val w (x ∘ σ) (y ∘ σ)=embedOp U.val (w.trans σ.toEmbedding) x y
  have hrange (a : Fin b) : σ a ∈ Set.range (w.trans σ.toEmbedding) ↔ a ∈ Set.range w := by
    change (∃ j,σ (w j)=σ a) ↔ ∃ j,w j=a
    simp only [σ.injective.eq_iff]
  have hrest : (∀ a,a ∉ Set.range w → (x ∘ σ) a=(y ∘ σ) a) ↔
      (∀ a,a ∉ Set.range (w.trans σ.toEmbedding) → x a=y a) := by
    constructor
    · intro h a ha
      have hh := h (σ.symm a) (by intro hm; exact ha (by simpa using (hrange (σ.symm a)).mpr hm))
      simpa only [Function.comp_apply,σ.apply_symm_apply] using hh
    · intro h a ha
      exact h (σ a) (fun hm => ha ((hrange a).mp hm))
  simp only [embedOp,Matrix.of_apply,hrest]
  rfl
