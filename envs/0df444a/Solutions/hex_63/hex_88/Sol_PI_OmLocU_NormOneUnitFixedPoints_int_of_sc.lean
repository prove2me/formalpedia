-- Prove2me | solution 1 for PI.OmLocU.NormOneUnitFixedPoints.int_of_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:16:06.182618+00:00
-- url     : https://prove2.me/submissions/8aa95f29-f3a1-4dba-bb1a-cbedcc080303

import Mathlib
import Definitions.hex_e7.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_GramInvOHolds
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_2e.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormLeOfNear
import Definitions.hex_73.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OBas1OfUnitV
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Theorems.hex_b7.hex_e2.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_mul_ne_one
import Theorems.hex_d8.hex_e5.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_mul_sc
import Theorems.hex_8f.hex_37.Thm_PI_OmLocU_NormOneUnitFixedPoints_sc_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_36.hex_29.Thm_PI_OmLocU_sc_one
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.NormOneUnitFixedPoints
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.NormOneUnitFixedPoints
theorem _root_.solution {r : Fv F v} (h : sc (E := E) v r ∈ OEv (E := E) v) : r ∈ v.adicCompletionIntegers F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  by_contra hr
  push Not at hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hr
    exact absurd hr (not_lt.2 zero_le')
  have hv : Valued.v r⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hr
  apply sc_mul_ne_one v (hv.le : r⁻¹ ∈ v.adicCompletionIntegers F) hv h
  rw [sc_mul_sc, inv_mul_cancel₀ hr0, sc_one]
end PI.OmLocU.NormOneUnitFixedPoints
