-- Prove2me | solution 1 for PI.OmLocU.Red.sigQ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:42:21.57191+00:00
-- url     : https://prove2.me/submissions/2edccb7d-53d4-41fd-a99e-ee0f171858e9

import Mathlib
import Definitions.hex_a1.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfSp
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
import Definitions.hex_b6.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TrOntoHolds
import Theorems.hex_a4.hex_cc.Thm_PI_OmLocU_Red_qInert_holds
import Theorems.hex_35.hex_7c.Thm_PI_OmLocU_Red_qSplit_holds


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
theorem _root_.solution (hstd : StdHyp σ J ψ) (hun : UnramAt (E := E) v) : sigQ σ v ≠ RingHom.id _ := by
  by_cases hp : (IE (E := E) v).IsPrime
  · exact qInert_holds σ J ψ v hstd hun hp
  · haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    obtain ⟨e, he⟩ := qSplit_holds σ J ψ v hstd hun hp
    intro hid
    have h := he (e.symm (1, 0))
    rw [hid, RingHom.id_apply, RingEquiv.apply_symm_apply] at h
    exact one_ne_zero (congrArg Prod.fst h)
end PI.OmLocU.Red
