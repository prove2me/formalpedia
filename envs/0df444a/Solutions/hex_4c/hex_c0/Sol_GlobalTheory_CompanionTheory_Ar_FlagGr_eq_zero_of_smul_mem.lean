-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagGr.eq_zero_of_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:35:06.862699+00:00
-- url     : https://prove2.me/submissions/c3215ec4-a186-41aa-b8bb-e0436e72c881

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Theorems.hex_92.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_FlagGr_coeff_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagGr
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.FlagGr
theorem _root_.solution {b : Fin r → E} (hb : LinearIndependent Ω b) (i : Fin r) {t : Ω}
    (h : t • b i ∈ flagStep Ω b i) : t = 0 := by
  have := coeff_eq_zero hb (s := i) (Pi.single i t) (by simpa [Pi.single_apply] using h) i (lt_irrefl _)
  simpa using this
end GlobalTheory.CompanionTheory.Ar.FlagGr
