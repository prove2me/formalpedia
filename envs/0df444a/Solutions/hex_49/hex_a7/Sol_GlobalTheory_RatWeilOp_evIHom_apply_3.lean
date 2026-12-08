-- Prove2me | solution 3 for GlobalTheory.RatWeilOp.evIHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:19.442955+00:00
-- url     : https://prove2.me/submissions/018b873a-850e-4eb4-972a-5baf9d99238e

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F : Type} [Field F] [NumberField F]
theorem solution (a : AF F) : evIHom a = evI F a := by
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
  | (try unfold evIHom; try unfold evI; first | rfl | simp_all | ring | omega | grind | aesop)
