-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_cu_qmp__091addd8b3e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:08.102769+00:00
-- url     : https://prove2.me/submissions/71d54ff8-d349-4243-bd73-07da59e855ca

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_85.hex_d0.Thm_P2M_Formalism_MainNotions_LeviCoordinates_cu_gen_qmp__eaee62fe4fbc
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hmul : cu.MeasMul X) (hL : (cu_mu X).IsMulLeftInvariant) (ν : Measure X.I.GA) [SFinite ν] :
    Measure.QuasiMeasurePreserving (fun p : X.I.GA × X.I.GA => p.2 * p.1) ((cu_mu X).prod ν) (cu_mu X) :=
  cu_gen_qmp' (cu_mu X) hmul ν
end Formalism.MainNotions.LeviCoordinates
