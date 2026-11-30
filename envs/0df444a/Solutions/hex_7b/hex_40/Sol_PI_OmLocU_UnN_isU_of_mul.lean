-- Prove2me | solution 1 for PI.OmLocU.UnN.isU_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:36.073513+00:00
-- url     : https://prove2.me/submissions/eb5a2838-c431-4768-97a2-adba1dd382e7

import Mathlib
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_5c.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
import Theorems.hex_06.hex_a6.Thm_PI_OmLocU_Orb_oSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.UnN
theorem _root_.solution {a z : Fv F v ⊗[F] E} (ha : a ∈ OEv (E := E) v) (h : IsU v (a * z)) : IsU v z := by
  obtain ⟨w, hw0, hw⟩ := h
  exact ⟨a * w, (oSub v).2 _ ha _ hw0, by rw [← hw]; ring⟩
end PI.OmLocU.UnN
