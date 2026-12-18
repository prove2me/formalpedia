-- Prove2me | solution 1 for P2M_GlobalTheory_TwV_DelA_sigD_eq_star__ef88dcb04505
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:36:12.331395+00:00
-- url     : https://prove2.me/submissions/ab02764b-d257-43ed-85eb-e295f76a065c

import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_06.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteChartBasisOrthonormalLevelIndependentStatement
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameEqCoordMulInvMulBasisStatement
import Definitions.hex_37.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameRationalUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
namespace GlobalTheory.TwV.DelA
theorem _root_.solution (D : D7) (x : D.host.E) : (sigD D : D.host.E →+* D.host.E) x = star x := rfl
end GlobalTheory.TwV.DelA
