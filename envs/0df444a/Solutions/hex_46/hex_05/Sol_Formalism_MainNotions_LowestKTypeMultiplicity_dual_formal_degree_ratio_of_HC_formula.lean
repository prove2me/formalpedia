-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.dual_formal_degree_ratio_of_HC_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:36:22.963262+00:00
-- url     : https://prove2.me/submissions/d4843dab-8e74-4f86-9407-86df8294c268

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_b7.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_fdegOf_of_isFdeg
import Theorems.hex_55.hex_38.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_hc_int_diff
import Theorems.hex_83.hex_88.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_degRatioMinus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.BasicNotions
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) (hHC : HCFdeg) : Formalism.MainNotions.OnePlaceEstimates.FormalDegreeRatioDual D := by
  intro n ε μ H _ _ _ σ X hμ hDS _ s hs v vs hv hvs
  obtain ⟨c, hc, hF⟩ := hHC n ε
  obtain ⟨hμs, hDSs⟩ := X.ds s hs
  rw [fdegOf_of_isFdeg (hF _ _ _ hμs hDSs) hvs, fdegOf_of_isFdeg (hF _ _ _ hμ hDS) hv]
  rw [mul_div_mul_left _ _ hc.ne']
  exact Formalism.HermitianLatticeCounting.Final.ExpansionTerms.degRatioMinus n μ s hμ.1.injective (hc_int_diff hμ) hμs.1.injective
end Formalism.MainNotions.LowestKTypeMultiplicity
