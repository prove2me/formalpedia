-- Prove2me | solution 1 for PI.OmLocU.NormOneUnitFixedPoints.sc_mul_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:17.465815+00:00
-- url     : https://prove2.me/submissions/52beb7b1-bdca-44ea-811b-eb84520e42f2

import Mathlib
import Definitions.hex_e7.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_GramInvOHolds
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_2e.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormLeOfNear
import Definitions.hex_73.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OBas1OfUnitV
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Theorems.hex_a7.hex_9d.Thm_PI_OmLocU_NormOneUnitFixedPoints_span_le_jac
import Theorems.hex_9b.hex_6e.Thm_PI_OmLocU_oEvS_fg
import Theorems.hex_14.hex_19.Thm_PI_OmLocU_oEv_mul
import Theorems.hex_3c.hex_1b.Thm_PI_OmLocU_smul_eq_sc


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
theorem _root_.solution {q : Fv F v} (hq : q ∈ v.adicCompletionIntegers F) (h1 : Valued.v q < 1)
    {c : Fv F v ⊗[F] E} (hc : c ∈ OEv (E := E) v) : sc (E := E) v q * c ≠ 1 := by
  intro hqc
  have hle : oEvS (E := E) v ≤
      Ideal.span {(⟨q, hq⟩ : v.adicCompletionIntegers F)} • oEvS (E := E) v := by
    intro z hz
    have e : z = (⟨q, hq⟩ : v.adicCompletionIntegers F) • (c * z) := by
      have e1 : (⟨q, hq⟩ : v.adicCompletionIntegers F) • (c * z) = sc (E := E) v q * (c * z) := by
        rw [← smul_eq_sc]
        rfl
      rw [e1, ← mul_assoc, hqc, one_mul]
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (oEv_mul v hc hz)
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (oEvS_fg (E := E) v) hle (span_le_jac v hq h1)
  have h1m : (1 : Fv F v ⊗[F] E) ∈ oEvS (E := E) v := oEv_one (E := E) v
  rw [hbot, Submodule.mem_bot] at h1m
  exact one_ne_zero h1m
end PI.OmLocU.NormOneUnitFixedPoints
