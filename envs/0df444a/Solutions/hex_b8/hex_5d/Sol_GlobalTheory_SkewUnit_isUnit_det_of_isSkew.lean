-- Prove2me | solution 1 for GlobalTheory.SkewUnit.isUnit_det_of_isSkew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:25:51.413049+00:00
-- url     : https://prove2.me/submissions/0fdc6402-d142-472e-bd7e-eee5f74ee290

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramSkewHermitianSignature
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_SkewDet_det_ne_zero_of_isSkew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SkewUnit
namespace GlobalTheory.SkewUnit
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d : ℕ) (W : Spc F E d) (r s : ℕ), W.IsSkew σ B r s → IsUnit W.J.det := by
  intro F E _ _ _ _ _ σ B d W r s hW
  exact isUnit_iff_ne_zero.2 (GlobalTheory.SkewDet.det_ne_zero_of_isSkew F E σ B d r s W hW)
end GlobalTheory.SkewUnit
