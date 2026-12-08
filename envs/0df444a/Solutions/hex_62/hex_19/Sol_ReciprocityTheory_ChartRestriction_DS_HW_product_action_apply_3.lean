-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.HW.product_action_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:59.157383+00:00
-- url     : https://prove2.me/submissions/1485ba51-2995-4a65-b3d2-86fb3542c416

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
theorem solution (E : Fin n → Fin n → Module.End ℂ P) (F : Fin n → Fin n → Module.End ℂ M) (a b : Fin n)
    (y : P × M) : prodEndomorphismFamily E F a b y = (E a b y.1, F a b y.2) := by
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
  | (try unfold prodEndomorphismFamily; first | rfl | simp_all | ring | omega | grind | aesop)
