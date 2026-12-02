-- Prove2me | solution 1 for JensenOperatorInequality.finite_compression_spectrum_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:42.741543+00:00
-- url     : https://prove2.me/submissions/8e4b6055-14dd-4769-9448-17842255f54e

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Theorems.hex_34.hex_96.Thm_JensenOperatorInequality_finite_compression_order_bounds
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace JensenOperatorInequality
theorem _root_.solution {ι : Type v} [Fintype ι] {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (A X : ι → ℋ →L[ℂ] ℋ)
    (hA : ∀ i, IsSelfAdjoint (A i)) (hAs : ∀ i, spectrum ℝ (A i) ⊆ I)
    (hX : ∑ i, star (X i) * X i ≤ 1) :
    IsSelfAdjoint (∑ i, star (X i) * A i * X i) ∧
      spectrum ℝ (∑ i, star (X i) * A i * X i) ⊆ I := by
  classical
  let S : Set ℝ := insert 0 (⋃ i, spectrum ℝ (A i))
  have hS : IsCompact S := (isCompact_iUnion fun i ↦ spectrum.isCompact (A i)).insert 0
  have hS0 : (0 : ℝ) ∈ S := Set.mem_insert _ _
  have hSne : S.Nonempty := ⟨0, hS0⟩
  have hSI : S ⊆ I := by
    intro x hx
    rcases hx with rfl | hx
    · exact h0
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact hAs i hi
  have hlow := hS.isLeast_sInf hSne
  have hhigh := hS.isGreatest_sSup hSne
  have hspec (i : ι) : spectrum ℝ (A i) ⊆ S :=
    fun _ hx ↦ Set.mem_insert_of_mem 0 (Set.mem_iUnion.mpr ⟨i, hx⟩)
  have hb := finite_compression_order_bounds (hlow.2 hS0) (hhigh.2 hS0) A X
    (fun i ↦ (algebraMap_le_iff_le_spectrum (hA i)).mpr
      (fun _ hx ↦ hlow.2 (hspec i hx)))
    (fun i ↦ (le_algebraMap_iff_spectrum_le (hA i)).mpr
      (fun _ hx ↦ hhigh.2 (hspec i hx))) hX
  have hsa : IsSelfAdjoint (∑ i, star (X i) * A i * X i) := by
    apply isSelfAdjoint_sum
    intro i _
    simpa using (hA i).conjugate (star (X i))
  refine ⟨hsa, ?_⟩
  intro x hx
  exact hI.out (hSI hlow.1) (hSI hhigh.1)
    ⟨(algebraMap_le_iff_le_spectrum hsa).mp hb.1 x hx,
      (le_algebraMap_iff_spectrum_le hsa).mp hb.2 x hx⟩
end JensenOperatorInequality
