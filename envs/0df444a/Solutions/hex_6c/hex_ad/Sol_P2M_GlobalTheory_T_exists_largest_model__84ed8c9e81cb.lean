-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_largest_model__84ed8c9e81cb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:56:12.739526+00:00
-- url     : https://prove2.me/submissions/141a4ab8-d81f-4400-9a8f-4bcc0e80d1c5

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModel
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModelStatement
import Theorems.hex_c1.hex_0d.Thm_GlobalTheory_Models_exists_largest_model
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
theorem solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A : Ob k G) (N₀ : Lats k n A.m), M.Model A N₀ → ∃ N, M.Model A N ∧ ∀ N', M.Model A N' → ∀ i, N' i ≤ N i := by
  first | exact @GlobalTheory.Models.exists_largest_model | exact GlobalTheory.Models.exists_largest_model | (intros; apply GlobalTheory.Models.exists_largest_model <;> assumption)
