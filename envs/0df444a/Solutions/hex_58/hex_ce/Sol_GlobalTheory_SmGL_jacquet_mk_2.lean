-- Prove2me | solution 2 for GlobalTheory.SmGL.jacquet_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:52:12.25473+00:00
-- url     : https://prove2.me/submissions/16d604d5-d3ac-4076-b10a-8b219b9c88bd

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL
variable {F G H V W U : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
theorem solution (ρ : Representation F G V) (N : Subgroup G) (s : H →* G)
    (hs : ∀ m, s m ∈ Subgroup.normalizer (N : Set G)) (m : H) (v : V) :
    jacquet ρ N s hs m (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ (s m) v) := by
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
  | (try unfold jacquet; try unfold Submodule.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
