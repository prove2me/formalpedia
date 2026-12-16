-- Prove2me | solution 1 for GlobalTheory.PolFan.starFun_evalR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:40:45.650553+00:00
-- url     : https://prove2.me/submissions/8020f27a-5ece-43c8-b630-78c2aed2d557

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Theorems.hex_be.hex_b4.Thm_GlobalTheory_PolFan_starFun_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] (bar : O → O) (ψ w : InvFun O)
variable {bar ψ w}
variable (bar ψ w)
variable {bar ψ w}
namespace GlobalTheory.PolFan
theorem _root_.solution {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] (K D : ℕ)
    (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) :
    evalR (starFun bar ψ w K D) B = D * (K * evalR ψ B + evalR (starDepth bar ψ w) B) :=
  starFun_eval K D _
end GlobalTheory.PolFan
