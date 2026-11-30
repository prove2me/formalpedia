-- Prove2me | solution 1 for PI.ScalarPairDr.W.X_le_spanE_XS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:47.760045+00:00
-- url     : https://prove2.me/submissions/5f03a618-1417-4504-bbd4-785ea73d7f89

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Theorems.hex_5a.hex_b6.Thm_PI_ScalarPairDr_W_exists_ne_zero_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.ScalarPairDr.W
theorem _root_.solution (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) :
    F0.X ≤ spanE (VS D) (XS D F0) := by
  unfold FlagG.X spanE
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem D (-((D.R.rS : ℤ) - (a : ℕ)))
  have hmem : x • F0.e a ∈ (XS D F0 : Set (VS D).V) := by
    unfold XS
    exact Submodule.subset_span ⟨a, x, hx, rfl⟩
  have h2 : x • F0.e a ∈ Submodule.span D.host.E (XS D F0 : Set (VS D).V) := Submodule.subset_span hmem
  have h3 := Submodule.smul_mem _ x⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ hx0, one_smul] at h3
end PI.ScalarPairDr.W
