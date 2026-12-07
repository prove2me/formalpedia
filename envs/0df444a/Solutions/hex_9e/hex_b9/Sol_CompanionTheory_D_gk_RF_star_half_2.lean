-- Prove2me | solution 2 for CompanionTheory.D.gk.RF.star_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:24.310296+00:00
-- url     : https://prove2.me/submissions/b5bab847-8923-478b-853f-e3658eec5528

import Definitions.hex_fe.hex_9c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpAlg
import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
variable {K : Type} [Field K] [StarRing K] {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {W : Submodule K (Fin n → K)}
variable [CharZero K]
omit [CharZero K]
theorem solution : star (2 : K)⁻¹ = (2 : K)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
