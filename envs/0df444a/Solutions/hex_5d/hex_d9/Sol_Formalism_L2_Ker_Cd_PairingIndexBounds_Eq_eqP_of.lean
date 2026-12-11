-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.eqP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:21:55.701265+00:00
-- url     : https://prove2.me/submissions/3ec22720-0335-400c-a453-282712e3314c

import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_b2.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_EqPOf
import Theorems.hex_2e.hex_69.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_detMul
import Theorems.hex_8d.hex_ae.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_detSmul
import Theorems.hex_90.hex_38.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_norm_one_unit_ideal
import Theorems.hex_03.hex_74.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_pullIop_of
import Theorems.hex_ae.hex_1d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_reduction_of
import Theorems.hex_fa.hex_12.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_smulSD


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution (B : Cd.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hL : B.LatAll)
    (h0 : ∀ N N', Even N → Even N' → B.ThZeroMem N N')
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) (hJ1 : J1 B) (hJ2 : J2 B) : B.EqP χ :=
  reduction_of (detMul D) (detSmul D) (norm_one_unit_ideal D) (smulSD D) χ hχ hL h0 hSq hTL hTR (pullIop_of hL) hJ1 hJ2
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
