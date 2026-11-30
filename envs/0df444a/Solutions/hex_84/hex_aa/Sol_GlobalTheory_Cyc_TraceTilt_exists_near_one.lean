-- Prove2me | solution 1 for GlobalTheory.Cyc.TraceTilt.exists_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:25:45.032+00:00
-- url     : https://prove2.me/submissions/2b86ea26-3c5a-4d64-b5ff-dea3bd9aaa17

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Theorems.hex_3c.hex_c2.Thm_GlobalTheory_Cyc_TraceTilt_norm_root_sub_one
import Theorems.hex_27.hex_92.Thm_GlobalTheory_Cyc_TraceTilt_norm_root_sub_one_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TraceTilt
theorem _root_.solution (K : FinExt l) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ a ∈ Kinf K, r < ‖a‖ ∧ ‖a‖ < 1 := by
  have hp : l.Prime := Fact.out
  have hl : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := (l : ℝ)⁻¹) (by positivity) hr
  haveI : NeZero (l ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) (l ^ (k + 1))
  refine ⟨ζ - 1, (Kinf K).sub_mem ?_ (Kinf K).one_mem, ?_, norm_root_sub_one_lt k ζ hζ⟩
  · exact (le_sup_right : _ ≤ Kinf K)
      (IntermediateField.subset_adjoin _ _ ⟨k + 1, hζ.pow_eq_one⟩)
  · refine lt_of_pow_lt_pow_left₀ (l ^ k * (l - 1)) (norm_nonneg _) ?_
    rw [norm_root_sub_one k ζ hζ]
    refine lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hr.le ?_) hk
    have h1 : k < l ^ k := Nat.lt_pow_self hp.one_lt
    have h2 : 1 ≤ l - 1 := by have := hp.two_le; omega
    nlinarith
end GlobalTheory.Cyc.TraceTilt
