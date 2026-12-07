-- Prove2me | solution 1 for GlobalTheory.HCFinU.Central.byWords_gelfG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:40.857798+00:00
-- url     : https://prove2.me/submissions/186cbb0b-53f1-4ce1-97ef-b13cf08d9cc4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActionIterateMatchesDifferential
import Theorems.hex_0e.hex_91.Thm_GlobalTheory_HCFinU_Central_byWords_foldr
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_HCFinU_Central_byWords_sum
import Theorems.hex_e7.hex_88.Thm_GlobalTheory_HCFinU_Central_byWords_two
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCFinU GlobalTheory.HCFinU.Central
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.SmoothForms GlobalTheory.Dec
open scoped ContDiff
open GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut NumberField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace GlobalTheory.HCFinU.Central
theorem _root_.solution {d : ℕ} {ε : Fin d → Bool} (ι : UJ ε →* GAd σ J)
    (h : ∀ X, inG ε X → IsRealLine σ J (line ι X)) (m : ℕ) : ByWords σ J (gelfG ι m) :=
  byWords_sum Finset.univ _ fun _ => byWords_foldr _ fun T hT => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hT
    exact byWords_two (h _ (complex_parts_mem_lie_algebra_holds d ε _).1) (h _ (complex_parts_mem_lie_algebra_holds d ε _).2.1) Complex.I
end GlobalTheory.HCFinU.Central
