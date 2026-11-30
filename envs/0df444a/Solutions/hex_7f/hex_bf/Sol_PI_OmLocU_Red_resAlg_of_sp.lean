-- Prove2me | solution 1 for PI.OmLocU.Red.resAlg_of_sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:30.641258+00:00
-- url     : https://prove2.me/submissions/a902393d-a6f7-460f-b6cc-e6350f933817

import Mathlib
import Definitions.hex_6a.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfEtaSp
import Definitions.hex_a1.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfSp
import Theorems.hex_f3.hex_de.Thm_PI_OmLocU_Red_etaIn_holds
import Theorems.hex_c7.hex_e3.Thm_PI_OmLocU_Red_resAlg_of_etaSp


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.Red
theorem _root_.solution (hS : EtaSp σ J ψ v) : ResAlg σ J ψ v :=
  resAlg_of_etaSp σ J ψ v (etaIn_holds σ J ψ v) hS
end PI.OmLocU.Red
