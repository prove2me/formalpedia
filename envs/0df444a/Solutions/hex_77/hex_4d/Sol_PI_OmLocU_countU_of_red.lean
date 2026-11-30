-- Prove2me | solution 1 for PI.OmLocU.countU_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:05.733807+00:00
-- url     : https://prove2.me/submissions/23e95d9d-8dee-4ea9-adfa-afe6ed53d408

import Mathlib
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRAddSmul
import Definitions.hex_a7.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_FFInert2Holds
import Definitions.hex_76.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfRed
import Theorems.hex_47.hex_b3.Thm_PI_OmLocU_clsU_of
import Theorems.hex_0c.hex_b4.Thm_PI_OmLocU_countU_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open PI.VolStabSW PI.OmLocU.CntFF
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (hM : MeasU σ J ψ v Λ a Y)
    (hI : IdxU σ J ψ v Λ a Y) (hR : RedU σ J ψ v Λ a Y) : CountU σ J ψ v Λ a Y :=
  countU_of σ J ψ v Λ a Y hM hI (clsU_of σ J ψ v Λ a Y hR)
end PI.OmLocU
