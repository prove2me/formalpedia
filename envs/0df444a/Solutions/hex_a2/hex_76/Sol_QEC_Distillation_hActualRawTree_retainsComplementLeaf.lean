-- Prove2me | solution 1 for QEC.Distillation.hActualRawTree_retainsComplementLeaf
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:12:14.010191+00:00
-- url     : https://prove2.me/submissions/7c225b45-c057-4a44-9a1e-9cae744bbd19

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

theorem solution (h : DensityOperator QubitSpace) (target : ZMod 8) (blocks : Nat)
    (rho : DensityOperator QubitSpace)
    (htarget : (0 : ZMod 8) ≠ target) (hblocks : 0 < blocks) :
    hActualRawTree h target blocks rho =
      hRetry h target (8 * blocks - 1) 1 ({.h} : ResourceLedger BK05ResourceToken)
        [true] (hStepRaw h true rho.toOperator)
      ++
      hRetry h target (8 * blocks - 1) (-1) ({.h} : ResourceLedger BK05ResourceToken)
        [false] (hStepRaw h false rho.toOperator) := by
  have hremaining : 8 * blocks = (8 * blocks - 1) + 1 := by omega
  rw [hActualRawTree, hremaining, hRetry, if_neg htarget]
  simp
