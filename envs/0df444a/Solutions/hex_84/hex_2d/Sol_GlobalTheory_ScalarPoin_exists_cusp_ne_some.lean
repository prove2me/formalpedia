-- Prove2me | solution 1 for GlobalTheory.ScalarPoin.exists_cusp_ne_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:16.211032+00:00
-- url     : https://prove2.me/submissions/a65125c1-b71c-4cd3-b7df-6757a31c0e34

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_WeightEqZeroOfOneIsSec
import Definitions.hex_00.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspNe
import Definitions.hex_c1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroCuspSectionLargeEvenScalarWeight
import Theorems.hex_28.hex_3e.Thm_GlobalTheory_FlagSecProbe_dom_nonempty
import Theorems.hex_3a.hex_9d.Thm_GlobalTheory_ScalarPoin_exists_cusp_ne
import Theorems.hex_fb.hex_c9.Thm_GlobalTheory_UnifFamily_dom_nonempty
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.ScalarPoin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), 0 < X.p0 → X.p0 < r → (∀ n : ℕ, Even n → ∀ γ ∈ X.Γ, X.χ (fun (τ : X.Ψ) (j : Fin r) => if X.p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)) γ = 1) → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Even n ∧ ∃ P ∈ X.SS (fun (τ : X.Ψ) (j : Fin r) => if X.p0 ≤ (j : ℕ) then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)), ∃ y ∈ X.dom, P y ≠ 0 := by
  intro E _ _ _ r X hp0 hpr hχ N
  obtain ⟨y, hy⟩ := GlobalTheory.FlagSecProbe.dom_nonempty X
  obtain ⟨n, hN, -, hev, P, hP, hPy⟩ := GlobalTheory.ScalarPoin.exists_cusp_ne E r X hp0 hpr hχ y hy N
  exact ⟨n, hN, hev, P, hP, y, hy, hPy⟩
end GlobalTheory.ScalarPoin
