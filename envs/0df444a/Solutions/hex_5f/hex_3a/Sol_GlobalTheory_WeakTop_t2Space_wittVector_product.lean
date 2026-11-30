-- Prove2me | solution 1 for GlobalTheory.WeakTop.t2Space_wittVector_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:18:57.242779+00:00
-- url     : https://prove2.me/submissions/ebe212a8-4278-4430-aaa0-43659eb31f55

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [TopologicalSpace R]
namespace GlobalTheory.WeakTop
theorem _root_.solution [T2Space R] :
    letI := wittTop p R
    T2Space (WittVector p R) := by
  letI := wittTop p R
  exact T2Space.of_injective_continuous (f := (WittVector.coeff : WittVector p R → ℕ → R))
    (fun x y h => WittVector.ext fun n => congrFun h n) continuous_induced_dom
end GlobalTheory.WeakTop
