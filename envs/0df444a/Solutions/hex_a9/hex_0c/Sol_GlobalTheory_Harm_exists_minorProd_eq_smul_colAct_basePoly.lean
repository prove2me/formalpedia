-- Prove2me | solution 1 for GlobalTheory.Harm.exists_minorProd_eq_smul_colAct_basePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:32.230683+00:00
-- url     : https://prove2.me/submissions/9cba6d17-66cd-4b6f-b7ff-b364864b4a40

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_76.hex_95.Thm_GlobalTheory_Harm_exists_minorProd_eq_smul
import Theorems.hex_d1.hex_6a.Thm_GlobalTheory_Harm_IsPerp_exists_minorProd_eq_smul
import Theorems.hex_11.hex_8e.Thm_GlobalTheory_Harm_exists_colAct_basePoly_eq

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
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution {ε : T → Fin p → Fin n → K}
    {φ : T → Fin q → Fin n → K} (hp : IsPerp ε φ) :
    ∃ (r : K) (g : T → GL (Fin n) K),
      minorProd c c' ε φ = r • colAct K T p q (Fin n) g (basePoly K h c c') := by
  obtain ⟨r, ε', φ', h1, h2, h3, h4⟩ := hp.exists_minorProd_eq_smul (by simpa using h) c c'
  obtain ⟨g, hg⟩ := exists_colAct_basePoly_eq h c c' h1 h2 h3
  exact ⟨r, g, by rw [h4, hg]⟩
end GlobalTheory.Harm
