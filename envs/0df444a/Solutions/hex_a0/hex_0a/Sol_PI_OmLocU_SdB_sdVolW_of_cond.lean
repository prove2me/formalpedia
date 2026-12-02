-- Prove2me | solution 1 for PI.OmLocU.SdB.sdVolW_of_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:25:38.646324+00:00
-- url     : https://prove2.me/submissions/c77cfae7-81af-469b-b595-cbeed4c66368

import Mathlib
import Definitions.hex_cb.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRSmulF
import Definitions.hex_41.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolWOfCond
import Theorems.hex_6b.hex_4a.Thm_PI_OmLocU_SdB_condV_of_all
import Theorems.hex_40.hex_2c.Thm_PI_OmLocU_SdB_dualW_of_perf
import Theorems.hex_64.hex_86.Thm_PI_OmLocU_SdB_idxPiW_std
import Theorems.hex_ad.hex_9c.Thm_PI_OmLocU_sdVolW_of_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.SdB
theorem _root_.solution (a : ℕ) (hC : CondAllF) (hP : TrPerf σ J ψ v) : SdVolW σ J ψ v Λ a := by
  intro hS
  exact sdVolW_of_pi σ J ψ v Λ a (condV_of_all σ J ψ v hC) (dualW_of_perf σ J ψ v Λ a hP)
    (idxPiW_std σ J ψ v Λ a hS) hS
end PI.OmLocU.SdB
