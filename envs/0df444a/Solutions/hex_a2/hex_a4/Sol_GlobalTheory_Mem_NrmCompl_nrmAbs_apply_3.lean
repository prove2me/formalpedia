-- Prove2me | solution 3 for GlobalTheory.Mem.NrmCompl.nrmAbs_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:10.118886+00:00
-- url     : https://prove2.me/submissions/64bc50f1-a554-4c2c-8ac9-df9c823c60b5

import Mathlib
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NrmAbsOfValuationEqExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NrmCompl
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
theorem solution (x : P.adicCompletion L) : nrmAbs P x = ‖x‖ := by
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
  | (try unfold nrmAbs; first | rfl | simp_all | ring | omega | grind | aesop)
