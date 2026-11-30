-- Prove2me | solution 1 for Formalism.ELL.CubeTwoAlt.chord_subst_inverse_mem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:44:03.42886+00:00
-- url     : https://prove2.me/submissions/7985c92c-e727-47eb-aaf1-17ba5d7d2080

import Definitions.hex_c3.hex_cd.Def_Formalism_EllipticTorsion_CoeffRing
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_c6.hex_d5.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSeries
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_fb.hex_92.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsHomDef
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
import Definitions.hex_92.hex_86.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CubeTwo
import Theorems.hex_ad.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_vec_mem
import Theorems.hex_c2.hex_e3.Thm_Formalism_ELL_CubeTwoAlt_subst_mem_T_of_mem
import Theorems.hex_49.hex_44.Thm_Formalism_ELL_CubeTwoAlt_ib_cc
import Theorems.hex_05.hex_42.Thm_Formalism_ELL_CubeTwoAlt_inverseSeries_subst_X1_mem
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_30.hex_11.Thm_Formalism_ELL_WeierstrassChordSeries_X_mem_T
import Theorems.hex_72.hex_4b.Thm_Formalism_ELL_WeierstrassChordSeries_formalSum_mem_integralSeries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.CubeTwoAlt
open WeierstrassChordSeries
variable {K : Type u} [Field K] {W : WeierstrassCurve K} {w : PowerSeries K}
local notation "cc" => MvPowerSeries.constantCoeff
namespace Formalism.ELL.CubeTwoAlt
theorem _root_.solution (hw : WFixed W w) :
    (WeierstrassChordSeries.F2 W w).subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K),
      (invSer W w).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)] ∈ T W :=
  subst_mem_T_of_mem (formalSum_mem_integralSeries hw) (vec_mem (X_mem_T 0) (inverseSeries_subst_X1_mem hw))
    (FormalGroupQuadraticJets.hv (by simp) (ib_cc hw))
end Formalism.ELL.CubeTwoAlt
