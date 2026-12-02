-- Prove2me | solution 1 for PI.OmLocU.Red.countU_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:28:56.956666+00:00
-- url     : https://prove2.me/submissions/12d9be0b-57ef-4616-8739-a72934d24c9b

import Mathlib
import Definitions.hex_73.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OBas1OfUnitV
import Definitions.hex_e7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfRedU
import Definitions.hex_7c.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfRes
import Theorems.hex_99.hex_21.Thm_PI_OmLocU_Red_redU_of_norm
import Theorems.hex_c2.hex_0a.Thm_PI_OmLocU_countU_of_redU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.Red
theorem _root_.solution (hN : Orb.NormOne σ J ψ v) (hUN : Orb.UnitNorm σ J ψ v Λ) (hR : ResAlg σ J ψ v) (a : ℕ)
    (Y : TupV (E := E) v n a) : CountU σ J ψ v Λ a Y :=
  countU_of_redU σ J ψ v Λ a Y (redU_of_norm σ J ψ v Λ hN hUN hR a Y)
end PI.OmLocU.Red
