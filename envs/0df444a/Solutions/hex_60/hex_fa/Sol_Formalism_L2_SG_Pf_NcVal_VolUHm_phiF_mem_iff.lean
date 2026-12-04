-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolUHm.phiF_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:44:00.680717+00:00
-- url     : https://prove2.me/submissions/277e200e-10df-499a-a33f-6f59b3eed03c

import Mathlib
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
import Definitions.hex_05.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHerm
import Theorems.hex_66.hex_4c.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_sigR_mem
import Theorems.hex_cf.hex_08.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_phiF_low
import Theorems.hex_c3.hex_56.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_phiF_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUHm
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
variable (r : ℕ)
namespace Formalism.L2.SG.Pf.NcVal.VolUHm
theorem _root_.solution (Y : Fin (r + 1) × Fin (r + 1) → Fv F v ⊗[F] E) :
    (∀ i j, phiF σ v r Y (i, j) ∈ OEv (E := E) v) ↔ ∀ i j, Y (i, j) ∈ OEv (E := E) v := by
  constructor
  · intro h i j
    by_cases hij : i < j
    · have h1 := h i j
      have h2 := h j i
      rw [phiF_up σ v r Y hij] at h1
      rw [phiF_low σ v r Y (fun h3 => lt_asymm hij h3)] at h2
      have e : Y (i, j) = (Y (i, j) + sigR (Fv F v) σ (Y (j, i))) - sigR (Fv F v) σ (Y (j, i)) := by ring
      rw [e]
      exact Submodule.sub_mem _ h1 (sigR_mem σ v h2)
    · have h1 := h i j
      rwa [phiF_low σ v r Y hij] at h1
  · intro h i j
    by_cases hij : i < j
    · rw [phiF_up σ v r Y hij]
      exact Submodule.add_mem _ (h i j) (sigR_mem σ v (h j i))
    · rw [phiF_low σ v r Y hij]
      exact h i j
end Formalism.L2.SG.Pf.NcVal.VolUHm
