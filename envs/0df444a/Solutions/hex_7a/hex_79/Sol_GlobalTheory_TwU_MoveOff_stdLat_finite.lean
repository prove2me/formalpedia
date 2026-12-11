-- Prove2me | solution 1 for GlobalTheory.TwU.MoveOff.stdLat_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:29:41.934536+00:00
-- url     : https://prove2.me/submissions/5924ddb2-1418-487e-b277-338d6c763f95

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelTwistTrivialLocalMove
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_f9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsReadingStepMoveBasePointsOneOffLevelPrime
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
import Theorems.hex_44.hex_d7.Thm_GlobalTheory_ZCount_mem_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.MoveOff
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwU.MoveOff
theorem _root_.solution [StarRing E] (n : ℕ) : Module.Finite (𝓞 E) (Formalism.L2.Col.stdLat E n) := by
  have hs : Formalism.L2.Col.stdLat E n = LinearMap.range ((Algebra.linearMap (𝓞 E) E).compLeft (Fin n)) := by
    ext x
    rw [Formalism.L2.Col.mem_stdLat, LinearMap.mem_range]
    constructor
    · intro h
      choose r hr using h
      exact ⟨r, funext hr⟩
    · rintro ⟨r, rfl⟩ i
      exact ⟨r i, rfl⟩
  rw [hs]
  infer_instance
end GlobalTheory.TwU.MoveOff
