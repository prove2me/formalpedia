-- Prove2me | solution 3 for GlobalTheory.PDivGroup.omegaDualMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:37.198621+00:00
-- url     : https://prove2.me/submissions/a300c157-bf97-41ad-8d0c-32d1b8160210

import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
open GlobalTheory
open PDiv
open GlobalTheory.PDivGroup
attribute [instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
variable (G H K : PDivGroup p O)
variable [Fact p.Prime]
variable {G H K}
theorem solution (f : G ⟶ H) :
    omegaDualMap G H f = omegaMap H.dual G.dual (dualHom G H f) := by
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
  | (try unfold omegaDualMap; try unfold omegaMap; try unfold H.dual; first | rfl | simp_all | ring | omega | grind | aesop)
