-- Prove2me | solution 1 for GlobalTheory.ExtDict.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:13:55.950029+00:00
-- url     : https://prove2.me/submissions/cba7aced-a3dc-462d-8cb5-1d9cd7721ecd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.ExtDict
theorem _root_.solution (x : ℚ_[l]) (hx : x ≠ 0) (j : ℕ) (h : ‖x‖ ≤ (l : ℝ) ^ (-(j : ℤ))) :
    ∃ j' : ℕ, j ≤ j' ∧ ‖x‖ = (l : ℝ) ^ (-(j' : ℤ)) := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have e := Padic.norm_eq_zpow_neg_valuation hx
  rw [e, zpow_le_zpow_iff_right₀ hl] at h
  refine ⟨x.valuation.toNat, by omega, ?_⟩
  rw [e, Int.toNat_of_nonneg (by omega)]
end GlobalTheory.ExtDict
