-- Prove2me | solution 1 for GlobalTheory.Harm.exists_minorProd_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:39:42.925453+00:00
-- url     : https://prove2.me/submissions/3faaff17-959e-40b7-b86b-fbf693a80835

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_a1.hex_b2.Thm_GlobalTheory_Harm_exists_xMinor_eq_smul
import Theorems.hex_29.hex_59.Thm_GlobalTheory_Harm_exists_yMinor_eq_smul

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
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    {ε ε' : T → Fin p → κ → R} {φ φ' : T → Fin q → κ → R}
    (hε : ∀ t a, ε t a ∈ Submodule.span R (ε' t '' Set.Iic a))
    (hφ : ∀ t b, φ t b ∈ Submodule.span R (φ' t '' Set.Iic b)) :
    ∃ r : R, minorProd c c' ε φ = r • minorProd c c' ε' φ' := by
  choose r hr using fun t i => exists_xMinor_eq_smul (q := q) t i (hε t)
  choose s hs using fun t i => exists_yMinor_eq_smul (p := p) t i (hφ t)
  refine ⟨∏ t, ((∏ i, r t i ^ c t i) * ∏ i, s t i ^ c' t i), ?_⟩
  simp only [minorProd, hr, hs, smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib, map_prod, map_mul,
    map_pow]
  ring
end GlobalTheory.Harm
