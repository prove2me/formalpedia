-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Polarisation.coef_of_degree_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:05:52.96235+00:00
-- url     : https://prove2.me/submissions/1bda8468-e7f1-4622-bd98-9d5bfc233a5b

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
import Theorems.hex_93.hex_00.Thm_GlobalTheory_CompanionTheory_Polarisation_degree_cnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation
theorem solution {ι : Type} {m : ℕ} (F : (Fin m → ι) → ℝ) {k : ι →₀ ℕ}
    (hk : k.degree ≠ m) : coef F k = 0 := by
  refine dif_neg ?_
  rintro ⟨f, rfl⟩
  exact hk (degree_cnt f)
