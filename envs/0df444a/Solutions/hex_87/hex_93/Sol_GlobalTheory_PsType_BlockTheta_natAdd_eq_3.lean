-- Prove2me | solution 3 for GlobalTheory.PsType.BlockTheta.natAdd_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:59.495486+00:00
-- url     : https://prove2.me/submissions/83a7af4d-db10-4982-958e-4a1a614d1ba5

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
theorem solution (j : Fin t) : Fin.natAdd r j = stdSum (rfl : r + t = r + t) (Sum.inr j) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sum.inr; first | rfl | omega | ring | norm_num | simp_all | grind)
