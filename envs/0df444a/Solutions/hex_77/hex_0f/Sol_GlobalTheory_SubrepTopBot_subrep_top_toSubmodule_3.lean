-- Prove2me | solution 3 for GlobalTheory.SubrepTopBot.subrep_top_toSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:45.696262+00:00
-- url     : https://prove2.me/submissions/1e7cd5aa-a5a4-45b2-9461-1710611f0a29

import Mathlib
import Definitions.hex_f5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubrepTopToSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubrepTopBot
open Representation
theorem solution {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Subrepresentation; try unfold toSubmodule; first | rfl | ring | abel | norm_num | simp_all | grind)
