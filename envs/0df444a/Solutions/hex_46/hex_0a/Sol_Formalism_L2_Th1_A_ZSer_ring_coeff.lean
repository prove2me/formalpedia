-- Prove2me | solution 1 for Formalism.L2.Th1.A.ZSer.ring_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:40:05.855309+00:00
-- url     : https://prove2.me/submissions/8f5dbecd-9cd6-4262-843a-21759bf8acc0

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_08.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CompInv
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_ec.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_EqWSerSubst
import Definitions.hex_6c.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_LogExp
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Definitions.hex_35.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_SubstPairSubst
import Theorems.hex_05.hex_d3.Thm_Formalism_L2_Th1_A_ZSer_zSer_map
import Theorems.hex_40.hex_3d.Thm_Formalism_L2_Th1_A_ZSer_field_coeff
import Theorems.hex_00.hex_a4.Thm_Formalism_L2_Th1_A_ZSer_zSer_univ
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_78.hex_b0.Thm_P2M_Formalism_L2_Th1_A_Univ___injective_04fee711be81


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.ZSer
local notation "FF[" W "](" a ", " b ")" =>
  MvPowerSeries.subst (![a, b] : Fin 2 → PowerSeries _) (fgl W)
open Univ
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace Formalism.L2.Th1.A.ZSer
theorem _root_.solution (hL : FglLog.{0}) (n : ℤ) : coeff 1 (zSer W n) = (n : R) := by
  have h1 : Univ.ι (coeff 1 (zSer W₀ n)) = Univ.ι (n : Univ.Z) := by
    rw [← PowerSeries.coeff_map, zSer_map, map_intCast]
    exact field_coeff Univ.WK hL n
  have h2 : coeff 1 (zSer W₀ n) = (n : Univ.Z) := Univ.ι_injective h1
  rw [← zSer_univ W n, PowerSeries.coeff_map, h2, map_intCast]
end Formalism.L2.Th1.A.ZSer
