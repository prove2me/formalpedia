-- Prove2me | solution 2 for GlobalTheory.St.G.FirstFactorFrame.afsplitIE_mem_OAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:43:43.239764+00:00
-- url     : https://prove2.me/submissions/0c127869-04d4-4665-84a3-bd7d3c8a4e88

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_55.hex_b5.Thm_Formalism_UG_P_afsplit_prV_IE_ne
import Theorems.hex_67.hex_da.Thm_GlobalTheory_T_integralExtensionFiniteAdeles_basic_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstFactorFrame
namespace GlobalTheory.St.G.FirstFactorFrame
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (x : E ⊗[F] v.adicCompletion F) (hx : x ∈ intV E v) :
    Formalism.UG.P.afsplitIE v x ∈ OAd F E := by
  rw [(GlobalTheory.T.integralExtensionFiniteAdeles_basic_properties F E).1]
  intro w
  by_cases h : w = v
  · subst h; rw [Formalism.UG.P.afsplit_prV_IE]; exact hx
  · rw [Formalism.UG.P.afsplit_prV_IE_ne v w h]; exact zero_mem _
end GlobalTheory.St.G.FirstFactorFrame
