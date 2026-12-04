-- Prove2me | solution 1 for GlobalTheory.RealWeilF.BBF_norm_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:16:27.173717+00:00
-- url     : https://prove2.me/submissions/0ee2452a-1acb-4e9d-8f05-4dcbcedf757e

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm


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
namespace GlobalTheory.RealWeilF
theorem _root_.solution (hψ : IsCharAF F ψ) (f : BBF σ JS JT xi0 ψ) :
    ∀ γ ∈ ratLF F E nS nT, ∀ w, ‖f.1 (γ + w)‖ = ‖f.1 w‖ := by
  rintro _ ⟨γ, rfl⟩ w
  have := congrArg norm (f.2 γ w)
  rw [norm_mul, hψ.2.1, one_mul] at this
  exact this
end GlobalTheory.RealWeilF
