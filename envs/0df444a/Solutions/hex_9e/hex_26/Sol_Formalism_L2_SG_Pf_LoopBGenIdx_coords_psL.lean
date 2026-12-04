-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBGenIdx.coords_psL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:37.162098+00:00
-- url     : https://prove2.me/submissions/5ea40bf3-4894-41c4-b392-8e916d96817d

import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Theorems.hex_6e.hex_1d.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_psL_eq_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_71.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical nonZeroDivisors Pointwise
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBGenIdx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.L2.SG.Pf.LoopBGenIdx
theorem _root_.solution {u : Fin e → S.V} (hu : LinearIndependent E u) (I : Fin e → FractionalIdeal (𝓞 E)⁰ E) :
    (psL u I).comap (j_iotaO u) = piF I := by
  rw [psL_eq_map]
  exact Submodule.comap_map_eq_of_injective (f := j_iotaO u) (j_iota_inj hu) _
end Formalism.L2.SG.Pf.LoopBGenIdx
