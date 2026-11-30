-- Prove2me | solution 1 for PI.OmLocU.relIndex_dV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:33:42.784413+00:00
-- url     : https://prove2.me/submissions/03c79742-73aa-4976-9f59-453677dee3cc

import Mathlib
import Definitions.hex_0d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ExistsIntSmulMemAll
import Definitions.hex_22.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnifVSpec
import Definitions.hex_65.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_RelIndexSmulSub
import Theorems.hex_ee.hex_3f.Thm_PI_OmLocU_sdc_unifEx_holds
import Theorems.hex_1d.hex_e2.Thm_PI_OmLocU_smulSub_smulSub
import Theorems.hex_ee.hex_d9.Thm_PI_OmLocU_smulSub_one
import Theorems.hex_ec.hex_1e.Thm_PI_OmLocU_relIndex_smulSub
import Theorems.hex_de.hex_60.Thm_PI_OmLocU_smulSub_unit
import Theorems.hex_f3.hex_73.Thm_PI_OmLocU_relIndex_pow
import Theorems.hex_1b.hex_60.Thm_PI_OmLocU_exists_unit_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_40.hex_0d.Thm_PI_OmLocU_dV_int
import Theorems.hex_17.hex_c6.Thm_PI_OmLocU_dV_ne_zero
import Theorems.hex_1c.hex_f5.Thm_PI_OmLocU_qv_pos
import Theorems.hex_79.hex_be.Thm_P2M_RH_PI_OmLocU_unif_int_d5189064bcea3ec8
import Theorems.hex_06.hex_34.Thm_P2M_RH_PI_OmLocU_unif_ne_zero_b2d2226db4b46d94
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
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.VolStabSW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (Fv F v) W] (P : AddSubgroup W)
    (hP : ∀ s ∈ v.adicCompletionIntegers F, ∀ x ∈ P, s • x ∈ P) (N : ℕ) (e : ℝ)
    (hN : ∀ ϖ : Fv F v, IsUnif v ϖ → ((smulSub ϖ P).relIndex P : ℝ) = qv v ^ N)
    (he : e = -(N : ℝ)) :
    (P.relIndex (smulSub (dV v)⁻¹ P) : ℝ) = absV v (dV v) ^ e := by
  obtain ⟨ϖ, hϖ⟩ := sdc_unifEx_holds v
  have hd0 := dV_ne_zero v
  obtain ⟨k, u, hu, hu', hu0, hd, habs⟩ := exists_unit_pow v hϖ hd0 (dV_int v)
  have e1 : P.relIndex (smulSub (dV v)⁻¹ P) = (smulSub ϖ P).relIndex P ^ k := by
    rw [← relIndex_smulSub v hd0, smulSub_smulSub, mul_inv_cancel₀ hd0, smulSub_one, hd,
      ← smulSub_smulSub, smulSub_unit v hu hu' hu0 P hP,
      relIndex_pow v (unif_ne_zero v hϖ) (unif_int v hϖ) P hP]
  rw [e1, Nat.cast_pow, hN ϖ hϖ, habs, he]
  have hq := qv_pos v
  rw [← Real.rpow_intCast, ← Real.rpow_mul hq.le, ← pow_mul, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring
end PI.OmLocU
