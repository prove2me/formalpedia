-- Prove2me | solution 3 for GlobalTheory.UPel.HT.Datum.coe_starC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:53.844421+00:00
-- url     : https://prove2.me/submissions/06611c3b-2f06-48b7-8b87-195add87219d

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
theorem solution (g : D.endO) : (((D.starC g).unop : D.endO) : Module.End ℚ D.VQ) = D.adjE g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Module.End; try unfold D.VQ; try unfold D.adjE; first | rfl | simp_all | ring | omega | grind | aesop)
