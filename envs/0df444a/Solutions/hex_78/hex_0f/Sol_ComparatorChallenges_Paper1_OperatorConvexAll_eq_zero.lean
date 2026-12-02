-- Prove2me | solution 1 for ComparatorChallenges.Paper1.OperatorConvexAll.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:54:19.320153+00:00
-- url     : https://prove2.me/submissions/03b51ac7-42d5-4271-ab45-2ae682ccae17

import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_50.hex_45.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneLimit
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_95.hex_31.Def_ComparatorChallenges_Paper1Solution
import Theorems.hex_ad.hex_2e.Thm_LownerHeinzCore_OperatorConcaveAll_eq_zero
import Theorems.hex_fd.hex_bc.Thm_LownerHeinzCore_OperatorConvexAll_eq_zero
import Theorems.hex_14.hex_3b.Thm_LownerHeinzTheorem_OperatorConcaveAll_eq_zero
import Theorems.hex_3a.hex_9b.Thm_LownerHeinzTheorem_OperatorConvexAll_eq_zero


set_option autoImplicit true
open ComparatorChallenges ComparatorChallenges.Paper1
open QuantumState
open TensorProduct
open scoped ComplexOrder MatrixOrder Topology
universe u v w
attribute [local instance 2000] NormedAlgebra.toAlgebra
open QuantumChannel LownerHeinzTheorem
namespace ComparatorChallenges.Paper1
namespace OperatorConvexAll
theorem _root_.solution {f : ℝ → ℝ} (hf : OperatorConvexAll.{u} f) : f = 0 := by
  exact LownerHeinzTheorem.OperatorConvexAll.eq_zero (@hf)
end OperatorConvexAll
end ComparatorChallenges.Paper1
