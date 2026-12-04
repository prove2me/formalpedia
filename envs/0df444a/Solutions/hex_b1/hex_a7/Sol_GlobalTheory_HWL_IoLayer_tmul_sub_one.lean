-- Prove2me | solution 1 for GlobalTheory.HWL.IoLayer.tmul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:52:42.84767+00:00
-- url     : https://prove2.me/submissions/3927a539-a401-4130-9262-4116f775ed34

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.HWL.IoLayer
theorem _root_.solution (LL : FinExt l) (w : Ainf l) :
    (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (w - 1) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w - 1 := by
  rw [TensorProduct.tmul_sub, Algebra.TensorProduct.one_def]
end GlobalTheory.HWL.IoLayer
