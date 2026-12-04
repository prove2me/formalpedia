-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.rat_fst_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:50.050266+00:00
-- url     : https://prove2.me/submissions/dca25d59-808f-4aaa-8358-7a3846dbc30c

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Definitions.hex_9e.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDensePf
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_79.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolIndexPf
import Theorems.hex_fa.hex_01.Thm_Formalism_L2_SG_Pf_SlabCoverPf_finite_infinite_injective
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution {q s : X.B.I.GA} (hq : q ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (hs : s ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I)
    (h : q.1 = s.1) : q = s := by
  have h1 : (q⁻¹ * s).1 = 1 := by rw [Prod.fst_mul, Prod.fst_inv, h, inv_mul_cancel]
  have := Formalism.L2.SG.Pf.SlabCoverPf.finite_infinite_injective D X (q⁻¹ * s) (mul_mem (inv_mem hq) hs) h1
  exact (inv_mul_eq_one.1 this)
end Formalism.L2.SG.Pf.IdMeet
