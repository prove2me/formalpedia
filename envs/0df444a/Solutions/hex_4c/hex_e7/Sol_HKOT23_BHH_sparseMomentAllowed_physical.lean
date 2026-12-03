-- Prove2me | solution 1 for HKOT23.BHH.sparseMomentAllowed_physical
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:01.525669+00:00
-- url     : https://prove2.me/submissions/fea30dcb-4dd0-49a8-bbd4-ac070f6e5d58

import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (x y : HKOT23.MomentIndex (2^b) k) :
    HKOT23.BHH.sparseMomentAllowed (HKOT23.BHH.localRestAgreement hb edge) x y ↔
      ∀ j : Fin b,j ∉ Set.range (HKOT23.BHH.adjacentWires hb edge) →
        HKOT23.BHH.physicalMomentChainEquiv k b x j=HKOT23.BHH.physicalMomentChainEquiv k b y j := by
  constructor
  · intro h j hj
    apply Prod.ext
    · funext a
      exact congrArg finTwoEquiv.symm ((h a).1 j hj)
    · funext a
      exact congrArg finTwoEquiv.symm ((h a).2 j hj)
  · intro h a
    constructor
    · intro j hj
      apply finTwoEquiv.symm.injective
      exact congrArg (fun z => z.1 a) (h j hj)
    · intro j hj
      apply finTwoEquiv.symm.injective
      exact congrArg (fun z => z.2 a) (h j hj)
