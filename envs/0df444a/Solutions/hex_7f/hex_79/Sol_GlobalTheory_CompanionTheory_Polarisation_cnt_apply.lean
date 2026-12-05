-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Polarisation.cnt_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:26:05.513587+00:00
-- url     : https://prove2.me/submissions/d26b2b43-f82e-4dbf-afef-3e3b7433d647

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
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
open Classical
theorem solution {ι : Type} {m : ℕ} (f : Fin m → ι) (i : ι) :
    cnt f i = Fintype.card {j // f j = i} := by
  simp [cnt, Finsupp.finset_sum_apply, Finsupp.single_apply, Fintype.card_subtype]
