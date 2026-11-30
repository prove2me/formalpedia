-- Prove2me | solution 1 for GlobalTheory.HerrClass.exists_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:17:21.337464+00:00
-- url     : https://prove2.me/submissions/3eacb158-b779-48ee-a5b7-e3136880ab3d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HerrClass
theorem _root_.solution {x : ℚ_[l]} (hx : x ≠ 0) {j₀ : ℕ} (h : ‖x‖ ≤ (l : ℝ) ^ (-(j₀ : ℤ))) :
    ∃ j : ℕ, j₀ ≤ j ∧ ‖x‖ = (l : ℝ) ^ (-(j : ℤ)) := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h1 := Padic.norm_eq_zpow_neg_valuation hx
  rw [h1, zpow_le_zpow_iff_right₀ hl1] at h
  refine ⟨x.valuation.toNat, by omega, ?_⟩
  rw [h1, Int.toNat_of_nonneg (by omega)]
end GlobalTheory.HerrClass
