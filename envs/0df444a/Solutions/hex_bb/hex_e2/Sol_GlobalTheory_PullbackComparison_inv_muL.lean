-- Prove2me | solution 1 for GlobalTheory.PullbackComparison.inv_muL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:43.954657+00:00
-- url     : https://prove2.me/submissions/0bf8ef4f-8ab5-4a6d-86f2-6c6b449acf8e

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_SG_Pf_WFL_measurable_lmulM
import Theorems.hex_47.hex_82.Thm_GlobalTheory_PullbackComparison_eM_emb
import Theorems.hex_f6.hex_4b.Thm_GlobalTheory_PullbackComparison_eM_lmul
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_PullbackComparison_map_muL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (C : Choice X 1) {Y : Full X} {u : D.what₂.Word} (t : GlobalTheory.TypeAsm.GT Y u)
  (τ : D.what₂.Tau)
theorem solution {μτ : Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)}
    (hH : IsHaarOn (Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹) μτ) (a : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
    (ha : Matrix.of (eM C τ a) ∈ Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹) :
    (μτ.comap (eM C τ)).map (fun x => a * x) = μτ.comap (eM C τ) := by
  have he := eM_emb C τ
  rw [← he.comap_map ((μτ.comap (eM C τ)).map (fun x => a * x)),
    Measure.map_map he.measurable (measurable_const_mul a), eM_lmul,
    ← Measure.map_map (Formalism.L2.SG.Pf.WFL.measurable_lmulM _) he.measurable, map_muL C t τ hH, hH.2.2.2 (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) a) ha]
