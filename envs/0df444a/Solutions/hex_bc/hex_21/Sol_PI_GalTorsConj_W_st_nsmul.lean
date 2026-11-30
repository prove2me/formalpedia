-- Prove2me | solution 1 for PI.GalTorsConj.W.st_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:02:42.420083+00:00
-- url     : https://prove2.me/submissions/3516629e-fb67-4ea4-92d2-9088fb7cdfe9

import Mathlib
import Definitions.hex_be.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_WpBridge
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_d1.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_StAddRight
import Theorems.hex_3b.hex_a3.Thm_PI_GalTorsConj_W_st_zero
import Theorems.hex_0e.hex_29.Thm_PI_GalTorsConj_W_st_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Formalism.L2.Th1.F
variable {L L' : PeriodPair} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
namespace PI.GalTorsConj.W
theorem _root_.solution (hA : AddLaw) (hD : DblLaw) (hg2 : L.g₂ ∈ M) (hg2' : L'.g₂ = ρ ⟨_, hg2⟩)
    {t t' : ℂ} (h : St L L' M ρ t t') (n : ℕ) :
    St L L' M ρ ((n : ℂ) * t) ((n : ℂ) * t') := by
  induction n with
  | zero => simpa using (st_zero : St L L' M ρ 0 0)
  | succ n ih =>
    have h2 := st_add hA hD hg2 hg2' ih h
    have e1 : ((n + 1 : ℕ) : ℂ) * t = (n : ℂ) * t + t := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℂ) * t' = (n : ℂ) * t' + t' := by push_cast; ring
    rw [e1, e2]
    exact h2
end PI.GalTorsConj.W
