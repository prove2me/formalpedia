-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.realBracket_of_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:25:14.209751+00:00
-- url     : https://prove2.me/submissions/bcdae90c-5d0f-4e12-9563-5cc41f06e358

import Mathlib
import Definitions.hex_b3.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPlace
import Definitions.hex_87.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdExactHolds
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Theorems.hex_06.hex_e9.Thm_Formalism_L2_SG_Pf_NcReal_JX_placeSplit_of
import Theorems.hex_8b.hex_1e.Thm_Formalism_L2_SG_Pf_NcReal_realBracket_of
import Theorems.hex_a7.hex_ed.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_ProdExact_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (hJG : JacGauge) (hC : CovolRef) (hA : AprimeInf)
    (hG : ∀ (n : ℕ) (ε : Fin n → Bool), Formalism.MainNotions.S.Gauge.GaugeDens ε) : RealBracket :=
  realBracket_of Formalism.L2.SG.RealObj.InfCut.ProductExactness.ProdExact_holds hA (placeSplit_of hJG hC) hG
end Formalism.L2.SG.Pf.NcReal.JX
