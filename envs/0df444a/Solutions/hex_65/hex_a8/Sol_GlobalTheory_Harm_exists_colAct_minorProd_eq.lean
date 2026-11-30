-- Prove2me | solution 1 for GlobalTheory.Harm.exists_colAct_minorProd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:19:23.538119+00:00
-- url     : https://prove2.me/submissions/d989fe82-f9bc-49cf-a137-da0ba4859ec8

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_18.hex_68.Thm_GlobalTheory_Harm_exists_act_eq_of_isPerp
import Theorems.hex_01.hex_16.Thm_GlobalTheory_Harm_colAct_minorProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype κ] [DecidableEq κ] (c : T → Fin p → ℕ)
    (c' : T → Fin q → ℕ) {ε ε' : T → Fin p → κ → K} {φ φ' : T → Fin q → κ → K}
    (hε : ∀ t, LinearIndependent K (ε t)) (hε' : ∀ t, LinearIndependent K (ε' t))
    (hφ : ∀ t, LinearIndependent K (φ t)) (hφ' : ∀ t, LinearIndependent K (φ' t))
    (h : IsPerp ε φ) (h' : IsPerp ε' φ') :
    ∃ g : T → GL κ K, colAct K T p q κ g (minorProd c c' ε φ) = minorProd c c' ε' φ' := by
  obtain ⟨g, hg, hg'⟩ := exists_act_eq_of_isPerp hε hε' hφ hφ' h h'
  exact ⟨g, by simp only [colAct_minorProd, hg, hg']⟩
end GlobalTheory.Harm
