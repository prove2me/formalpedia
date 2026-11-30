-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieDecompositionLocal.EZ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T17:09:39.263345+00:00
-- url     : https://prove2.me/submissions/8c88208a-1828-41a7-abe7-d06e867c1d02

import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_55.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieDecompositionLocal
import Theorems.hex_78.hex_f2.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_rdV_add
import Theorems.hex_4b.hex_06.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hermitian_part_mem_lie
import Theorems.hex_e5.hex_d7.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_antihermitian_part_mem_lie
import Theorems.hex_86.hex_ab.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hpart1_add
import Theorems.hex_5e.hex_fe.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hpart2_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LieDecompositionLocal
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B5 Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.LieDecompositionLocal
theorem _root_.solution {Φ : Mat k r → E} {g : Mat k r} (hloc : Loc 1 Φ g) (hgG : g ∈ GV k r) (Z W : Mat k r) :
    EZ (Z + W) Φ g = EZ Z Φ g + EZ W Φ g := by
  unfold EZ
  rw [hpart1_add, hpart2_add, rdV_add hloc hgG (hermitian_part_mem_lie Z) (hermitian_part_mem_lie W), rdV_add hloc hgG (antihermitian_part_mem_lie Z) (antihermitian_part_mem_lie W)]
  module
end Formalism.FourierDecayAlt.P.LieDecompositionLocal
