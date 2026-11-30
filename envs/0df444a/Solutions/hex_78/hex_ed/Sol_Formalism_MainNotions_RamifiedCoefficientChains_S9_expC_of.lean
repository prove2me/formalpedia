-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.expC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:43:25.954144+00:00
-- url     : https://prove2.me/submissions/1c17572e-1e32-4897-bd39-7bf8c00aa17f

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_5f.hex_f8.Thm_Formalism_KernelCokernelLengths_RowDegreeJointLemmas_aR_nonneg
import Theorems.hex_db.hex_a5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_aR_nonneg
import Theorems.hex_dd.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_one_le_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η S s e : ℕ) (hs : (s : ℝ) ≤ cocyclesToWachVectorsExponent l h η S)
    (he : (e : ℝ) ≤ wachVectorSubmoduleChainExponent l h η S) : ExpC l h η S (e + s) := by
  have hlam := one_le_lam l (h + η) (by omega)
  have haR := aR_nonneg l (h + η) (by omega)
  refine ⟨aN l (h + η), h, (s : ℝ) - 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η - 2 + lam l (h + η), EB l h η S,
    (e : ℝ) - S - EB l h η S - Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) + 2 - lam l (h + η), le_rfl, ?_, ?_,
    le_rfl, ?_, ?_⟩
  · exact (Nat.ceil_lt_add_one haR).le
  · unfold cocyclesToWachVectorsExponent at hs; linarith
  · unfold wachVectorSubmoduleChainExponent at he; linarith
  · push_cast; linarith
end Formalism.MainNotions.RamifiedCoefficientChains.S9
