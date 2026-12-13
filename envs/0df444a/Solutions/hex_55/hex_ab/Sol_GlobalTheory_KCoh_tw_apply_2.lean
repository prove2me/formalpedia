-- Prove2me | solution 2 for GlobalTheory.KCoh.tw_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:23.925709+00:00
-- url     : https://prove2.me/submissions/02b7ec22-a3a2-4537-ac74-37f5c2a01691

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KCoh
variable {R : Type*} [CommRing R] {G : Type*} [Group G]
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
theorem solution (χ : G →* Rˣ) (ρ : Representation R G M) (g : G) (m : M) :
    tw χ ρ g m = (χ g : R) • ρ g m := by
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
