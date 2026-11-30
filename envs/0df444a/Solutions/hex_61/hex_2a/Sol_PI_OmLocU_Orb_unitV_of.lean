-- Prove2me | solution 1 for PI.OmLocU.Orb.unitV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:39:04.729035+00:00
-- url     : https://prove2.me/submissions/5d8b76b8-d496-45a4-bff5-e06dce79e601

import Mathlib
import Definitions.hex_46.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfUnitV
import Definitions.hex_2b.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfNorm
import Theorems.hex_c0.hex_1e.Thm_PI_OmLocU_Orb_hR_conj
import Theorems.hex_28.hex_6a.Thm_PI_OmLocU_Orb_hR_smul_right
import Theorems.hex_b5.hex_d0.Thm_PI_OmLocU_Orb_oSmul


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
theorem _root_.solution (hN : NormOne σ J ψ v) (hUN : UnitNorm σ J ψ v Λ) : UnitV σ J ψ v Λ := by
  intro hstd hL hsd hun ι _ _ X hX hUX hc
  obtain ⟨p, hp, u', hu'0, hu'⟩ := hUN hstd hL hsd hun ι X hX hUX hc
  have hcm := hstd.1
  have hJ := hstd.2.1.1
  have hu0 : hR (Fv F v) σ J p p ∈ OEv (E := E) v := (hsd p).1 hp.1 p hp.1
  obtain ⟨l, hl0, hl⟩ := hN hstd hun _ hu0 (hR_conj σ J v hcm hJ p p) ⟨u', hu'0, hu'⟩
  have hXl : ∀ i, hR (Fv F v) σ J (X i) (l • p) = 0 := by
    intro i
    rw [hR_smul_right, hp.2 i, mul_zero]
  refine ⟨l • p, ⟨oSmul v Λ hL l hl0 p hp.1, hXl⟩, ?_, ?_⟩
  · rw [hR_smul_left, hR_smul_right, ← mul_assoc]
    exact hl
  · intro i
    rw [← hR_conj σ J v hcm hJ, hXl i, map_zero]
end PI.OmLocU.Orb
