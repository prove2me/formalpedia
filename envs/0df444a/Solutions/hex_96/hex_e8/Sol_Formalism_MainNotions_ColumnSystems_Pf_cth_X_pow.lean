-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cth_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:58.765299+00:00
-- url     : https://prove2.me/submissions/728ab6c6-0d51-4d1d-bf25-98a39bbef539

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Theorems.hex_b7.hex_8e.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {K σ : Type} [Field K]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (v : σ) (b z : ℕ) : cth v b ((X v : MvPolynomial σ K) ^ z) = (z.choose b) • (X v : MvPolynomial σ K) ^ z := by
  rw [X_pow_eq_monomial, cth_monomial, Finsupp.single_eq_same, one_mul, ← Nat.cast_smul_eq_nsmul K,
    smul_monomial, smul_eq_mul, mul_one]
end Formalism.MainNotions.ColumnSystems.Pf
