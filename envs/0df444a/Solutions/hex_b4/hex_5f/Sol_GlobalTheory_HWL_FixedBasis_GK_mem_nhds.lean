-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.GK_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:47:25.798556+00:00
-- url     : https://prove2.me/submissions/2f0b2105-bea3-4609-8ded-fa3ec2c3c950

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution (L : FinExt l) : (GK L : Set (GQ l)) ∈ nhds (1 : GQ l) :=
  haveI := L.2
  L.1.fixingSubgroup_isOpen.mem_nhds (GK L).one_mem
end GlobalTheory.HWL.FixedBasis
