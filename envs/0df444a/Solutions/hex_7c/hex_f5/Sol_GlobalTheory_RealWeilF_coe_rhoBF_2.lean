-- Prove2me | solution 2 for GlobalTheory.RealWeilF.coe_rhoBF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:06.870972+00:00
-- url     : https://prove2.me/submissions/3dde7923-a43f-4101-8a3e-102e535657e3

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
open GlobalTheory.RealWeil
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
variable {σ JS JT xi0 ψ}
theorem solution (hψ : IsCharAF F ψ) (w : WOF F E nS nT) (f : BBF σ JS JT xi0 ψ) :
    ((rhoBF σ JS JT xi0 ψ hψ w f).1 : WOF F E nS nT → ℂ) = heisOF σ JS JT xi0 ψ w f.1 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
