-- Prove2me | solution 1 for Dense.holderOnWith_extend
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:37:39.711083+00:00
-- url     : https://prove2.me/submissions/99c8ce41-78db-4691-b656-22e1cd7a70fe

import Definitions.hex_d0.hex_4b.Def_SourceProof_3cb59e664eda6af2b0a5ab70

import Definitions.hex_ef.hex_6a.Def_BrownianMotion_Auxiliary_Topology_F000
import Definitions.hex_da.hex_ed.Def_BrownianMotion_Auxiliary_Topology_F001
import Definitions.hex_33.hex_62.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F002
import Definitions.hex_f3.hex_0c.Def_BrownianMotion_Continuity_LimitModification_F002
import Definitions.hex_d2.hex_65.Def_BrownianMotion_Continuity_LimitModification_F003
import Definitions.hex_f5.hex_47.Def_BrownianMotion_Gaussian_StochasticProcesses_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Asymptotics

section aux

theorem solution {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [CompleteSpace Y] {C r : ℝ≥0} {s : Set X} {f : s → Y} {U : Set X} (hU : IsOpen U) (hs : Dense s)
    (hf : HolderOnWith C r f {x | ↑x ∈ U}) (hr : 0 < r) :
    HolderOnWith C r (hs.extend f) U := by
  first
  | exact Prove2MeSourceProof.h_3cb59e664eda6af2b0a5ab70
  | apply Prove2MeSourceProof.h_3cb59e664eda6af2b0a5ab70 <;> assumption

