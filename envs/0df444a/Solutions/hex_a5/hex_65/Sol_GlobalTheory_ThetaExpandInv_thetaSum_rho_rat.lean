-- Prove2me | solution 1 for GlobalTheory.ThetaExpandInv.thetaSum_rho_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:49:44.183639+00:00
-- url     : https://prove2.me/submissions/9c37be5c-5b0f-43ab-a94d-8238db908fdf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Theorems.hex_c1.hex_d2.Thm_GlobalTheory_ThetaQuasiRat_thetaSum_schr_rat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.ThetaExpandInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThetaExpandInv
theorem _root_.solution (M : Model σ X W) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (hM : M.IsGood ψ)
    (a : Matrix (Fin n) (Fin d) E) (Φ : Fn F n d) : thetaSum F (M.co.rho ψ (incM F a) Φ) = thetaSum F Φ := by
  obtain ⟨y, z, h⟩ := hM.rat a
  unfold Darboux.rho
  rw [h]
  exact GlobalTheory.ThetaQuasiRat.thetaSum_schr_rat F ψ hψ.2.1 y z Φ
end GlobalTheory.ThetaExpandInv
