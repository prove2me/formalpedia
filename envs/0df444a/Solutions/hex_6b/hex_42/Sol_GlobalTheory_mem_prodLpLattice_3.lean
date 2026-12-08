-- Prove2me | solution 3 for GlobalTheory.mem_prodLpLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:53.493643+00:00
-- url     : https://prove2.me/submissions/d19562fd-b2ea-4bd7-84f6-6e8306d338cf

import Mathlib
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module Submodule Set
open GlobalTheory
noncomputable section
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] (L : Submodule ℤ E) (L' : Submodule ℤ E')
theorem solution {x : WithLp 2 (E × E')} :
    x ∈ prodLpLattice L L' ↔ x.fst ∈ L ∧ x.snd ∈ L' := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold prodLpLattice; try unfold x.fst; try unfold x.snd; first | tauto | simp_all | grind | aesop)
