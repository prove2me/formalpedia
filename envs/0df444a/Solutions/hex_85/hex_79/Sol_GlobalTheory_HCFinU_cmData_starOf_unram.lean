-- Prove2me | solution 1 for GlobalTheory.HCFinU.cmData_starOf_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:57.885044+00:00
-- url     : https://prove2.me/submissions/a4215da3-f7cd-4ce3-9760-0e326ab77740

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDataFromUnramifiedInvolution
import Theorems.hex_1f.hex_1b.Thm_GlobalTheory_ThKUTr_cmConj_fixed
import Theorems.hex_4a.hex_a1.Thm_GlobalTheory_ThKUTr_cmConj_ne_id
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_ThKUTr_exists_sub_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.HCFinU
namespace GlobalTheory.HCFinU
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → @Formalism.BasicNotions.CMData F E _ _ _ _ (GlobalTheory.HCFinU.starOf σ hσ) _ := by
  intro F E _ _ _ _ _ σ hσ h hU
  letI := GlobalTheory.HCFinU.starOf σ hσ
  refine ⟨⟨h.2.1, fun φ a => h.2.2.2 φ a, fun P hP => ?_⟩, h.1, h.2.2.1,
    fun a => GlobalTheory.ThKUTr.cmConj_fixed h a⟩
  obtain ⟨θ, hθ⟩ := GlobalTheory.ThKUTr.exists_sub_notMem σ (GlobalTheory.ThKUTr.cmConj_ne_id h) hU P hP.ne_top
  exact ⟨θ, GlobalTheory.ThKUTr.intRestr σ θ, rfl, hθ⟩
end GlobalTheory.HCFinU
