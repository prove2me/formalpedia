-- Prove2me | solution 1 for GlobalTheory.TateTop.Gen.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:18:11.655051+00:00
-- url     : https://prove2.me/submissions/6b32fae3-82d4-4479-ac8f-b8cc7abf54e1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
namespace GlobalTheory.TateTop
namespace Gen
theorem _root_.solution {c : G × G → ℤ_[l]} (h : Gen χ (r + 1) c) : Gen χ r c :=
  fun M _ _ _ hM => h M fun m => by rw [pow_succ, mul_smul, hM]
end Gen
end GlobalTheory.TateTop
