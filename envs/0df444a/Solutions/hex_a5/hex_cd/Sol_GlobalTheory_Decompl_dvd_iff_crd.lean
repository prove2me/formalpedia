-- Prove2me | solution 1 for GlobalTheory.Decompl.dvd_iff_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:38:22.504344+00:00
-- url     : https://prove2.me/submissions/85e67c47-4d14-49f0-93d8-e2ed52b93f37

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Theorems.hex_83.hex_30.Thm_GlobalTheory_Decompl_crd_sum
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_Decompl_ext_crd
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_Decompl_crd_natCast_mul
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_Decompl_coeff_zero_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Decompl
theorem _root_.solution (LL : FinExt l) (x : RW LL) :
    (∃ r, x = (l : RW LL) * r) ↔ ∀ i, (crd (basisO LL) i x).coeff 0 = 0 := by
  constructor
  · rintro ⟨r, rfl⟩ i
    rw [crd_natCast_mul, coeff_zero_eq_zero_iff]
    exact ⟨_, rfl⟩
  · intro h
    choose r hr using fun i => (coeff_zero_eq_zero_iff _).1 (h i)
    refine ⟨∑ j, basisO LL j ⊗ₜ[ℤ_[l]] r j, ext_crd (basisO LL) fun i => ?_⟩
    rw [crd_natCast_mul, crd_sum, hr]
end GlobalTheory.Decompl
