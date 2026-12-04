-- Prove2me | solution 1 for Formalism.L2.Geo.prB_false_HT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:45:58.06765+00:00
-- url     : https://prove2.me/submissions/bfd1b1f5-346c-4032-a196-fbfa08bd3762

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
variable (Tau : Type) [Fintype Tau] (N : ℕ)
namespace Formalism.L2.Geo
theorem _root_.solution (P : MvPolynomial (DV.Rt Tau N) ℝ) :
    prB Tau N false (DV.tagHT Tau N P) = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  unfold prB DV.tagHT
  rw [MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_zero P
end Formalism.L2.Geo
