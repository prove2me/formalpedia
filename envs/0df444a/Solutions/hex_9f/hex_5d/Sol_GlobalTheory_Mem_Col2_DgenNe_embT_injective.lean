-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DgenNe.embT_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:15:57.103329+00:00
-- url     : https://prove2.me/submissions/55a2a44b-7fca-40f6-b579-506576f1ddbc

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent
import Theorems.hex_80.hex_46.Thm_GlobalTheory_Mem_Col2_DgenNe_emb_injective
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
theorem solution {R : Ranks} (H : Host R) : Function.Injective (embT H) := by
  exact fun τ τ' h =>
  Subtype.ext (emb_injective H h)
