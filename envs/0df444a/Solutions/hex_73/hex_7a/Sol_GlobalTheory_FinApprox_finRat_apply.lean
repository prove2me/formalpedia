-- Prove2me | solution 1 for GlobalTheory.FinApprox.finRat_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:55.708689+00:00
-- url     : https://prove2.me/submissions/3502fdaa-2a35-4c2f-8440-635ecff1f292

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Definitions.hex_91.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_AddDense
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalApproxFinitePointVacuumLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.NTheta (IsIdemAt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.FinApprox
variable {D : D7}
namespace GlobalTheory.FinApprox
theorem _root_.solution (a : D.host.E) : finRat D a = pairA D.host.F 0 1 ⊗ₜ[D.host.F] a := rfl
end GlobalTheory.FinApprox
