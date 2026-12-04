-- Prove2me | solution 1 for GlobalTheory.LvT.Built.IntPPass.ev_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:26:08.729804+00:00
-- url     : https://prove2.me/submissions/4f85ee06-1378-47c7-a530-4dc433c0e65a

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Definitions.hex_7a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntPOfKerP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IntPPass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
theorem solution {D : D7} {u : D.what₂.Word} (B : Built.Dat D u) (i : ℕ) (c : D.what₂.LL) (F : B.V i) :
    B.ev i (c • F) = D.what₂.embLL c • B.ev i F := by
  unfold Built.Dat.ev
  exact map_smulₛₗ _ _ _
