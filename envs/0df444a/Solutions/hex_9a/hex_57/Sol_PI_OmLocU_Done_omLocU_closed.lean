-- Prove2me | solution 1 for PI.OmLocU.Done.omLocU_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:03.638729+00:00
-- url     : https://prove2.me/submissions/035ec1da-87ea-4405-aa57-2617cfb4d76c

import Mathlib
import Definitions.hex_42.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolHOfPerf
import Definitions.hex_11.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TrPerfOfRes
import Definitions.hex_30.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmLocUOfOnto
import Definitions.hex_75.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitaryOrbitCounting
import Definitions.hex_e8.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitNormOfRes
import Definitions.hex_b6.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TrOntoHolds
import Definitions.hex_e7.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_GramInvOHolds
import Definitions.hex_f0.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_EtaSpHolds
import Definitions.hex_1a.hex_3e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OmFibreUniq
import Definitions.hex_08.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualContinuity_SdExistsHolds
import Definitions.hex_4c.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LocalOmegaVolumeUnique
import Theorems.hex_ee.hex_6f.Thm_PI_OmLocU_Done_local_omega_volume_unique
import Theorems.hex_a1.hex_22.Thm_PI_SelfDualBridge_W_sdExists_holds
import Theorems.hex_95.hex_6b.Thm_omUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Done
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU
namespace PI.OmLocU.Done
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E)) (a : ℕ) (Y : TupV (E := E) v n a) :
    Formalism.L2.SG.Pf.NcLoc.OmLocU σ J ψ v Λ a Y :=
  local_omega_volume_unique σ J ψ v Λ a Y
    (fun hS => ⟨(PI.SelfDualBridge.W.sdExists_holds σ J ψ v a (Fin 1) hS).1,
      (PI.SelfDualBridge.W.sdExists_holds σ J ψ v a (Fin 1) hS).2.1⟩)
    (omUnique σ J ψ v a)
end PI.OmLocU.Done
