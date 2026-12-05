-- Prove2me | solution 1 for GlobalTheory.T.centralizer_compact_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:12:18.534962+00:00
-- url     : https://prove2.me/submissions/2ad8b1ac-1939-4ab4-8e43-112c066f1622

import Mathlib
import Definitions.hex_ad.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReduction
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_b2.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReductionStatement
import Theorems.hex_e4.hex_89.Thm_GlobalTheory_CompanionTheory_TorusCh_exists_isCompact_ratCent_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : GL (Fin n) E) (C : Set (GA E n)), IsCompact C → ∃ C' : Set (GA E n), IsCompact C' ∧ ∀ t ∈ adCent d, t ∈ ((ratGL E n).range : Set (GA E n)) * C → t ∈ (ratCent d : Set (GA E n)) * C' := by
  first | exact @GlobalTheory.CompanionTheory.TorusCh.exists_isCompact_ratCent_mul | exact GlobalTheory.CompanionTheory.TorusCh.exists_isCompact_ratCent_mul | (intros; apply GlobalTheory.CompanionTheory.TorusCh.exists_isCompact_ratCent_mul <;> assumption)
