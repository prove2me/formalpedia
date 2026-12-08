-- Prove2me | solution 3 for GlobalTheory.DualFormExists.riemannClL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:35.697976+00:00
-- url     : https://prove2.me/submissions/7c089ac1-7340-4563-9487-970e499eaafb

import Mathlib
import Definitions.hex_02.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTermOrigin
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFormExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates GlobalTheory.DeformedSum
noncomputable section
open GlobalTheory GlobalTheory.DualFormExists
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (ξ x : E) : riemannClL ξ x = riemannCl ξ x := by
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
  | (try unfold riemannClL; try unfold riemannCl; first | rfl | simp_all | ring | omega | grind | aesop)
