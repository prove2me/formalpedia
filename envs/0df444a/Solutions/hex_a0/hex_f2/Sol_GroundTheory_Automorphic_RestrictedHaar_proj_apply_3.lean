-- Prove2me | solution 3 for GroundTheory.Automorphic.RestrictedHaar.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:53.957075+00:00
-- url     : https://prove2.me/submissions/157e5f1f-31a7-41dc-8658-2d6d329579fa

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
theorem solution (T : Finset ι) (x : Πʳ i, [G i, (C i : Set (G i))]) (i : T) : proj C T x i = x i := by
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
  | (try unfold proj; first | rfl | simp_all | ring | omega | grind | aesop)
