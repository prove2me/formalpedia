-- Prove2me | solution 1 for GlobalTheory.MulVecTensorResolution.map_mem_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:51.953475+00:00
-- url     : https://prove2.me/submissions/7765a082-cd01-409a-9880-3bcc5fa3ffda

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_72.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanMajorantStabilisersConjugate
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorWeilOperatorCartan
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecMapResolution
import Theorems.hex_60.hex_68.Thm_GlobalTheory_MulVecTensorResolution_mulVec_map_tmul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.MulVecTensorResolution
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.MulVecTensorResolution
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {k l : ℕ} (M : Matrix (Fin k) (Fin l) E)
    {L₁ : Submodule (𝓞 E) (Fin l → E)} {L₂ : Submodule (𝓞 E) (Fin k → E)}
    (hM : ∀ x ∈ L₁, Matrix.mulVec M x ∈ L₂) {w : Fin l → TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) E}
    (hw : w ∈ GlobalTheory.AdelicU.latLoc F L₁ v) :
    Matrix.mulVec (Matrix.map M fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) w ∈ GlobalTheory.AdelicU.latLoc F L₂ v := by
  refine GlobalTheory.AdelicU.latLoc_induction
    (p := fun w => Matrix.mulVec (Matrix.map M fun x : E ↦ (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ⊗ₜ[F] x) w ∈
      GlobalTheory.AdelicU.latLoc F L₂ v) ?_ ?_ ?_ ?_ hw
  · intro a ha x hx
    rw [mulVec_map_tmul]
    exact GlobalTheory.AdelicU.tmul_mem_latLoc ha (hM x hx)
  · rw [Matrix.mulVec_zero]; exact zero_mem _
  · intro y z hy hz
    rw [Matrix.mulVec_add]; exact add_mem hy hz
  · intro y hy
    rw [Matrix.mulVec_neg]; exact neg_mem hy
end GlobalTheory.MulVecTensorResolution
