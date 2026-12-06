-- Prove2me | solution 1 for GlobalTheory.MixedLagrOrth.psi_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:02.430036+00:00
-- url     : https://prove2.me/submissions/8101d1c7-d0a7-4a54-8107-4298c756e600

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedLagrangianOrthogonalDescent
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_89.hex_08.Thm_GlobalTheory_GaugeEx_CharLoc_char_local
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fc.hex_5c.Thm_GlobalTheory_SnMass_Inhab_single_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6f.hex_2a.Thm_GlobalTheory_StdCharFromIsStd_isCharAF
import Theorems.hex_b0.hex_41.Thm_GlobalTheory_StdCharWeilDatum_isCharAF
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrOrth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.MixedLagrOrth
theorem _root_.solution [IsTotallyReal F] {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (b : AF F) (h : ∀ a, ψ (a * b) = 1) :
    b = 0 := by
  obtain ⟨hv, -, hinf⟩ := GlobalTheory.GaugeEx.CharLoc.char_local F ψ (GlobalTheory.StdCharFromIsStd.isCharAF hψ)
  refine Prod.ext (hinf b.1 fun y => ?_) (RestrictedProduct.ext _ _ fun v => ?_)
  · have e := h (pairA F y 0)
    rw [show pairA F y 0 * b = pairA F (b.1 * y) 0 from Prod.ext (mul_comm _ _) (zero_mul _)] at e
    exact e
  · show b.2 v = 0
    by_contra hb
    obtain ⟨y, hy⟩ := hv v
    apply hy
    have e := h (pairA F 0 (singleV F v (y * (b.2 v)⁻¹)))
    rw [show pairA F 0 (singleV F v (y * (b.2 v)⁻¹)) * b = pairA F 0 (singleV F v y) from
      Prod.ext (zero_mul _) (by
        show singleV F v (y * (b.2 v)⁻¹) * b.2 = singleV F v y
        rw [GlobalTheory.SnMass.Inhab.single_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one])] at e
    exact e
end GlobalTheory.MixedLagrOrth
