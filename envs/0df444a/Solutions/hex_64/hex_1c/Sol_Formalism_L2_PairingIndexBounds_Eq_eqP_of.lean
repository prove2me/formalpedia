-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.eqP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:02.097722+00:00
-- url     : https://prove2.me/submissions/d0b9d833-3c3d-40af-bcd3-3b078bc6dd8a

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_0e.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPOf
import Theorems.hex_07.hex_af.Thm_Formalism_L2_PairingIndexBounds_Eq_detMul
import Theorems.hex_e3.hex_70.Thm_Formalism_L2_PairingIndexBounds_Eq_detSmul
import Theorems.hex_11.hex_9b.Thm_Formalism_L2_PairingIndexBounds_Eq_norm_one_unit_ideal
import Theorems.hex_33.hex_fb.Thm_Formalism_L2_PairingIndexBounds_Eq_pullIop_of
import Theorems.hex_f8.hex_1b.Thm_Formalism_L2_PairingIndexBounds_Eq_reduction_of
import Theorems.hex_f0.hex_36.Thm_Formalism_L2_PairingIndexBounds_Eq_smulSD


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
theorem _root_.solution (B : Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hL : B.LatAll)
    (h0 : ∀ N N', Even N → Even N' → B.ThZeroMem N N')
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) (hJ1 : J1 B) (hJ2 : J2 B) : B.EqP χ :=
  reduction_of (detMul D) (detSmul D) (norm_one_unit_ideal D) (smulSD D) χ hχ hL h0 hSq hTL hTR (pullIop_of hL) hJ1 hJ2
end Formalism.L2.PairingIndexBounds.Eq
