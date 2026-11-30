-- Prove2me | solution 1 for PI.LocHerm.Glue.scale_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:52.697324+00:00
-- url     : https://prove2.me/submissions/d46026d4-4270-4f77-8d17-cd8c5949ba16

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
import Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a4.hex_95.Thm_PI_LocHerm_SlopeTestRemainingChoices_exists_scale
import Theorems.hex_27.hex_34.Thm_PI_LocHerm_SlopeTestRemainingChoices_mem_O_of_quad
import Theorems.hex_68.hex_1b.Thm_PI_LocHerm_SlopeTestRemainingChoices_nm_ex
import Theorems.hex_a1.hex_f4.Thm_PI_LocHerm_SlopeTestRemainingChoices_tr_ex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.LocHerm.Glue
theorem _root_.solution (L : LocE F E) (y : E) :
    ∃ r : 𝒪[F], (r : F) ≠ 0 ∧ algebraMap F E r * y ∈ L.O := by
  obtain ⟨T, hT⟩ := SlopeTestRemainingChoices.tr_ex L y
  obtain ⟨N, hN⟩ := SlopeTestRemainingChoices.nm_ex L y
  obtain ⟨r₁, h10, h1⟩ := SlopeTestRemainingChoices.exists_scale T
  obtain ⟨r₂, h20, h2⟩ := SlopeTestRemainingChoices.exists_scale N
  obtain ⟨r, hr⟩ : ∃ r : 𝒪[F], (r : F) = (r₁ : F) * (r₂ : F) := ⟨r₁ * r₂, rfl⟩
  refine ⟨r, by rw [hr]; exact mul_ne_zero h10 h20, ?_⟩
  refine SlopeTestRemainingChoices.mem_O_of_quad L _ ⟨(r : F) * T, ?_⟩ ⟨(r : F) * (r : F) * N, ?_⟩ ?_
  · have : (r : F) * T = (r₂ : F) * ((r₁ : F) * T) := by rw [hr]; ring
    rw [this]; exact (𝒪[F]).mul_mem r₂.2 h1
  · have : (r : F) * (r : F) * N = ((r₁ : F) * (r₁ : F) * (r₂ : F)) * ((r₂ : F) * N) := by
      rw [hr]; ring
    rw [this]; exact (𝒪[F]).mul_mem ((𝒪[F]).mul_mem ((𝒪[F]).mul_mem r₁.2 r₁.2) r₂.2) h2
  · simp only [map_mul, hT, hN]
    ring
end PI.LocHerm.Glue
