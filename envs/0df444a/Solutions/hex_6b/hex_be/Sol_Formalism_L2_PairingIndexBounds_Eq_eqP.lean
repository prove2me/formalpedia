-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.eqP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:59:42.318361+00:00
-- url     : https://prove2.me/submissions/b6b880fd-c114-4f25-ab14-b479f0978525

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_0e.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPOf
import Theorems.hex_64.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Eq_eqP_of
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (B : Ker.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ)
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) (hJ1 : J1 B) (hJ2 : J2 B) : B.EqP χ :=
  eqP_of B χ hχ (B.latAll hcc hδ hδ0) (fun N N' _ _ => B.thZeroMem hS N N') hSq hTL hTR hJ1 hJ2
end Formalism.L2.PairingIndexBounds.Eq
