-- Prove2me | solution 3 for DiscreteGroups.sglob.DzFp.colElt_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:30.610619+00:00
-- url     : https://prove2.me/submissions/58e21868-e955-452f-8de8-69b48fbe81e7

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]
theorem solution {n : ℕ} (a : Fin n → R) (c : Fin n) (ha : a c = 0) :
    (colElt a c ha : Matrix (Fin n) (Fin n) R) = 1 + Matrix.of (fun r k => if k = c then a r else 0) := by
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
  | (try unfold Matrix.of; first | rfl | simp_all | ring | omega | grind | aesop)
