-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensStep.tensDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:05.617764+00:00
-- url     : https://prove2.me/submissions/b423aaf8-f496-4ed8-bf97-607126df3f41

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
import Theorems.hex_27.hex_18.Thm_GlobalTheory_CompanionTheory_TensStep_iSup_maxGen_eq_top
import Theorems.hex_1b.hex_50.Thm_GlobalTheory_CompanionTheory_TensStep_isNilpotent_om
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_08.hex_4d.Thm_Formalism_L2_NCov_iSup_maxGen_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.TensStep
theorem _root_.solution : CompanionTheory.RgExh.Dec.J.TensDecomp := by
  intro n M χ h
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    obtain ⟨K, hK⟩ := isNilpotent_om m M χ h
    exact iSup_maxGen_eq_top (om M) (fun r => χ r - (((m + 1 : ℕ) : ℂ) - 1) / 2) K hK
end GlobalTheory.CompanionTheory.TensStep
