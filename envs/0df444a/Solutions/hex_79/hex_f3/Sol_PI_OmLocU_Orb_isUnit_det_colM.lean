-- Prove2me | solution 1 for PI.OmLocU.Orb.isUnit_det_colM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:24:09.934469+00:00
-- url     : https://prove2.me/submissions/bc24d31f-2fe6-4bd8-9587-728055de7de7

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
import Theorems.hex_e0.hex_8d.Thm_PI_OmLocU_Orb_gram_eq_colM
import Theorems.hex_b3.hex_a5.Thm_PI_OmLocU_Orb_det_gT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.Orb
theorem _root_.solution {a : ℕ} (h : a ≤ n) (T : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) (hT : IsUnit T.det)
    (Z : Fin n → Fin n → Fv F v ⊗[F] E) (hZ : gramR (Fv F v) σ J Z = gT v h T) : IsUnit (colM v Z).det := by
  have h1 := congrArg Matrix.det hZ
  rw [gram_eq_colM, det_gT, det_mul, det_mul] at h1
  rw [← h1] at hT
  exact isUnit_of_mul_isUnit_right hT
end PI.OmLocU.Orb
