-- Prove2me | solution 1 for GlobalTheory.Amp.PinRoot.sinf_nh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:24.98784+00:00
-- url     : https://prove2.me/submissions/77c21cdc-f4aa-45e8-9a7e-fa3f0a0f0cdb

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_c5.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_HaarMeasureUniqueness
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedMeasureEqProdBesselRootMeasures
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_SG_Pf_Sinf_conj_ninf
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.Amp.PinRoot
theorem _root_.solution {a : X.B.I.Ginf} (ha : a ∈ X.SinfU u) (v : InfinitePlace X.B.I.F) :
    a v ∈ Formalism.L2.SG.Pf.WuDec.NHloc X u v := by
  obtain ⟨h, hh, m, hm, rfl⟩ := Formalism.L2.SG.Pf.Sinf.levi X u ha
  have hc := Formalism.L2.SG.Pf.Sinf.conj_ninf X u hh hm
  refine ⟨h v * m v * (h v)⁻¹, hc v, h v, fun y hy => hh v y hy, ?_⟩
  show h v * m v = h v * m v * (h v)⁻¹ * h v
  group
end GlobalTheory.Amp.PinRoot
