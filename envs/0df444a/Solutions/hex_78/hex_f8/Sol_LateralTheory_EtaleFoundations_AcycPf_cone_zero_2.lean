-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.AcycPf.cone_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:20.974129+00:00
-- url     : https://prove2.me/submissions/9ce839e5-400c-46d1-8238-f263ca6e390b

import Mathlib
import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf
theorem solution {p N : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) :
    (cone a).toOrderHom 0 = 0 := by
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
  | (try unfold cone; try unfold toOrderHom; first | rfl | simp_all | ring | omega | grind | aesop)
