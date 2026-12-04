-- Prove2me | solution 1 for Formalism.L2.Rows.kaTied_iff_kapDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:16.084159+00:00
-- url     : https://prove2.me/submissions/a83f2609-f78b-441d-a791-4434a6af1e9d

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Theorems.hex_ec.hex_8e.Thm_Formalism_L2_Rows_aPlus_eq
import Theorems.hex_e5.hex_bf.Thm_Formalism_L2_Rows_kaSmallOf_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
namespace Formalism.L2.Rows
theorem _root_.solution (D : D7) : KappaCompatible D ↔ DV.KapDef D := by
  constructor
  · intro h j hj hjm τ
    refine ⟨fun i => ?_, fun c => ?_⟩
    · rw [← aPlus_eq D j hj hjm τ i]
      exact_mod_cast h.big j hj hjm τ i
    · rw [← kaSmallOf_eq D j hj hjm τ c]
      exact_mod_cast h.small j hj hjm τ c
  · intro h
    refine ⟨fun j hj hjm τ i => ?_, fun j hj hjm τ c => ?_⟩
    · rw [aPlus_eq D j hj hjm τ i]
      exact_mod_cast (h j hj hjm τ).1 i
    · rw [kaSmallOf_eq D j hj hjm τ c]
      exact_mod_cast (h j hj hjm τ).2 c
end Formalism.L2.Rows
