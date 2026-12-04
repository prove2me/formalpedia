-- Prove2me | solution 1 for GlobalTheory.RealWeilF.mMF_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:23.563069+00:00
-- url     : https://prove2.me/submissions/8dc6f7c4-a28e-429a-a098-6c88f6f52a62

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
open Classical
namespace GlobalTheory.RealWeilF
theorem _root_.solution (θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)) (g : GAF σ JS) (h : GAF σ JT) :
    mMF σ JS JT θ (g, h) =
      GlobalTheory.RealWeil.blk (fun w => compAtF θ w (mtF σ JT h)) fun w => compAtF θ w (mtF σ JS g⁻¹) := rfl
end GlobalTheory.RealWeilF
