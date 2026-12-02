-- Prove2me | solution 1 for GlobalTheory.AtPBd.GB.of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:11:16.143531+00:00
-- url     : https://prove2.me/submissions/2af044b7-3387-4cd2-a696-5e776174640d

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LKRes_Model_mulMap_intKQ
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]
variable (G : HTGroup p) (r : ℕ)
namespace GlobalTheory.AtPBd
namespace GB
theorem _root_.solution {k : Gr G r} (hk : k ∈ KHT p G.m G.n r G.Fw) : GB G r k 1 := by
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨h, e⟩ := hk.1
    intro i j
    rw [Matrix.map_apply, ← e]
    exact (mem_Obar_iff (p := p)).1 ((h : Matrix (Fin 1) (Fin 1) (GlobalTheory.LKLoc.intR p (GlobalTheory.LKRes.Q0 p) r)) i j).2
  · obtain ⟨h, e⟩ := hk.2 w (Set.mem_univ _)
    intro i j
    rw [Matrix.map_apply, ← e]
    exact GlobalTheory.LKRes.Model.mulMap_intKQ p (G.Fw w) r _ ((h : Matrix (Fin G.n) (Fin G.n) (intKQ p (G.Fw w) r)) i j).2
end GB
end GlobalTheory.AtPBd
