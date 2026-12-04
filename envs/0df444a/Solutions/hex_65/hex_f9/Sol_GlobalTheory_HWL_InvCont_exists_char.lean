-- Prove2me | solution 1 for GlobalTheory.HWL.InvCont.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:27.750354+00:00
-- url     : https://prove2.me/submissions/e43090aa-288f-4aa9-8b6f-c3e159eea85c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar
import Theorems.hex_72.hex_0b.Thm_GlobalTheory_HWL_GroupLayer_norm_sub_one
import Theorems.hex_19.hex_a2.Thm_GlobalTheory_HWL_NormVal_locPrime_v_normalised


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution (Γ : GamS P K s LL) : ∃ c : Γ.Gam → ℤ_[l]ˣ, ‖(c Γ.gam : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) ∧
    ∀ g, (Γ.χΓ g : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) (c g) := by
  obtain ⟨χ, hχ, -⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
  have hex : ∀ g : Γ.Gam, ∃ c : ℤ_[l]ˣ, (Γ.χΓ g : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) c := fun g => by
    obtain ⟨x, rfl⟩ := Γ.resΓ_onto g
    refine ⟨χ x, Subtype.ext ?_⟩
    have h := Γ.χΓ_res x
    rw [P.PD_χ, ← hχ] at h
    exact h
  choose c hc using hex
  refine ⟨c, ?_, hc⟩
  have h := Γ.gam_gen
  have hs : ((s : ℚ) : WithTop ℚ) = (s : WithTop ℚ) := by norm_cast
  rw [← hs, (GlobalTheory.HWL.NormVal.locPrime_v_normalised l P LL).1, hc, GroupLayer.norm_sub_one] at h
  rw [h, ← Real.rpow_intCast]; push_cast; rfl
end GlobalTheory.HWL.InvCont
