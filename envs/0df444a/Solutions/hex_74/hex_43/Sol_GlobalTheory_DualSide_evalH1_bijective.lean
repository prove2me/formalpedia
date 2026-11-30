-- Prove2me | solution 1 for GlobalTheory.DualSide.evalH1_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:48:36.677446+00:00
-- url     : https://prove2.me/submissions/38f7e52a-9a4f-40b5-b963-f25db608948b

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Theorems.hex_7c.hex_1a.Thm_GlobalTheory_DualSide_mapH1_bijective
import Theorems.hex_28.hex_24.Thm_GlobalTheory_TateTop_eval_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.DualSide
namespace GlobalTheory.DualSide
theorem _root_.solution {n : ℕ} [NeZero n] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {M : Type}
    [AddCommGroup M] [Module (ZMod n) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    (χ : Γ →* (ZMod n)ˣ) (rho : Representation (ZMod n) Γ M) :
    Function.Bijective (evalH1 χ rho) :=
  mapH1_bijective rho _ (LinearEquiv.ofBijective (evalBidual (R := ZMod n) (M := M))
    (GlobalTheory.TateTop.eval_bijective (n := n) (M := M))) continuous_of_discreteTopology
    continuous_of_discreteTopology (evalBidual_equiv χ rho)
end GlobalTheory.DualSide
