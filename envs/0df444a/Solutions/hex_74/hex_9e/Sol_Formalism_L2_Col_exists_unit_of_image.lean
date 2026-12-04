-- Prove2me | solution 1 for Formalism.L2.Col.exists_unit_of_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:14.830161+00:00
-- url     : https://prove2.me/submissions/9d672f41-fa0f-4378-a1df-b7a2e7a90098

import Mathlib
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution {σ₀ : X.K →+* ℂ} {z : ℂ} (hz : z ≠ 0) (h : ∃ y : X.K, σ₀ y = z) : ∃ y : X.Kˣ, σ₀ (y : X.K) = z := by
  obtain ⟨y, hy⟩ := h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact hz hy.symm
  exact ⟨Units.mk0 y hy0, hy⟩
end Formalism.L2.Col
