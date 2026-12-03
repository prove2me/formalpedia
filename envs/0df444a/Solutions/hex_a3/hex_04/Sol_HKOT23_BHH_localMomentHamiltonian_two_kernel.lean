-- Prove2me | solution 1 for HKOT23.BHH.localMomentHamiltonian_two_kernel
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:38.869879+00:00
-- url     : https://prove2.me/submissions/d9ef1866-a59a-4313-add6-5bb8d6a3606e

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_7a.hex_c0.Thm_HKOT23_BHH_adjacentGeneratedGroup_two
import Theorems.hex_4e.hex_80.Thm_HKOT23_BHH_localMomentHamiltonian_kernel_eq_permutationSpan_of_generation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (k : ℕ) :
    LinearMap.ker (HKOT23.BHH.localMomentHamiltonian (b := 2) (by decide) k).mulVecLin=
      HKOT23.BHH.permutationMomentSpan 4 k := by
  exact HKOT23.BHH.localMomentHamiltonian_kernel_eq_permutationSpan_of_generation
    (by decide) HKOT23.BHH.adjacentGeneratedGroup_two k
