-- Prove2me | solution 1 for GlobalTheory.IntHalfLat.cF_eToEAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:04:34.143817+00:00
-- url     : https://prove2.me/submissions/4eae1765-735f-4316-87cd-58b794db4ab9

import Mathlib
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionalIdealExistsIntNotMemOfCountEqZero
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_43.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeOfFrameMatrixIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open Classical
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.IntHalfLat
open GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.IntHalfLat
theorem _root_.solution (x : D.host.E) : cF D (eToEAf D x) = eToEAf D (star x) := rfl
end GlobalTheory.IntHalfLat
