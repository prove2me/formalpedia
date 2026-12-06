-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DgenNe.embT_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:58.9105+00:00
-- url     : https://prove2.me/submissions/e467160b-a7df-4694-90db-5baf2c22a616

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
import Theorems.hex_80.hex_46.Thm_GlobalTheory_Mem_Col2_DgenNe_emb_injective
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DgenNe
namespace GlobalTheory.Mem.Col2.DgenNe
theorem _root_.solution {R : Ranks} (H : Host R) : Function.Injective (embT H) := fun τ τ' h =>
  Subtype.ext (emb_injective H h)
end GlobalTheory.Mem.Col2.DgenNe
