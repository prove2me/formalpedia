-- Prove2me | solution 1 for GlobalTheory.TateTop.dual_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:11:44.87654+00:00
-- url     : https://prove2.me/submissions/5b8e0fc4-6be8-42d2-b72d-9604821c82e9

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
variable {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M] [Module (ZMod n) M] [Finite M]
omit [Finite M]
namespace GlobalTheory.TateTop
theorem _root_.solution : ∃ F : Module.Dual (ZMod n) M → AddChar M ℂ, Function.Injective F :=
  ⟨fun φ => (ZMod.stdAddChar (N := n)).compAddMonoidHom φ.toAddMonoidHom, fun φ ψ h => by
    ext m
    exact ZMod.injective_stdAddChar (DFunLike.congr_fun h m)⟩
end GlobalTheory.TateTop
