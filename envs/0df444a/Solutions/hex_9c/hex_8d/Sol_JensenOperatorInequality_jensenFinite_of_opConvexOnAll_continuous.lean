-- Prove2me | solution 1 for JensenOperatorInequality.jensenFinite_of_opConvexOnAll_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:17.409154+00:00
-- url     : https://prove2.me/submissions/d77c14da-2f48-42c2-9e35-9759fb5a5cd2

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
import Theorems.hex_f5.hex_13.Thm_JensenOperatorInequality_jensenColumn_of_opConvexOnAll_continuous
import Theorems.hex_19.hex_e2.Thm_JensenOperatorInequality_jensenFinite_of_binary_interval

set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_501
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_502
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_503
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_504
namespace JensenOperatorInequality
theorem _root_.solution {ι : Type v} [Fintype ι]
    {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I)
    {f : ℝ → ℝ} (hf : OperatorConvexOnAll.{u} I f)
    (hc : ContinuousOn f I) (hf0 : f 0 ≤ 0)
    (A X : ι → ℋ →L[ℂ] ℋ) (hA : ∀ i, IsSelfAdjoint (A i))
    (hAs : ∀ i, spectrum ℝ (A i) ⊆ I) (hX : ∑ i, star (X i) * X i ≤ 1) :
    cfcR f (∑ i, star (X i) * A i * X i) ≤
      ∑ i, star (X i) * cfcR f (A i) * X i := by
  exact jensenFinite_of_binary_interval hI h0 hc hf0
    (jensenColumn_of_opConvexOnAll_continuous hI h0 (@hf) hc hf0) A X hA hAs hX
end JensenOperatorInequality
