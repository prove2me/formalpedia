-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:29:04.626315+00:00
-- url     : https://prove2.me/submissions/33c5d303-a220-4b57-a1f7-e31fc6e6fd9a

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_8a.hex_e0.Thm_Formalism_MainNotions_PrimeDegreeVariant_idempotentCentral_holds
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of
import Theorems.hex_0a.hex_8d.Thm_Formalism_MainNotions_PrimeDegreeVariant_idempotent_acts_trivially_of
import Theorems.hex_de.hex_e9.Thm_Formalism_MainNotions_PrimeDegreeVariant_adm1_alt_level0
import Theorems.hex_d2.hex_b2.Thm_Formalism_MainNotions_PrimeDegreeVariant_adm1_alt_levelS
import Theorems.hex_2d.hex_4f.Thm_Formalism_MainNotions_PrimeDegreeVariant_thetaUpInV0_of
import Theorems.hex_5e.hex_fa.Thm_Formalism_MainNotions_PrimeDegreeVariant_thetaUpInV0_iff_sharp
import Theorems.hex_f1.hex_4c.Thm_Formalism_MainNotions_PrimeDegreeVariant_exactMultiplicityOne_of
import Theorems.hex_fd.hex_3d.Thm_Formalism_MainNotions_PrimeDegreeVariant_latticeChain_succ_of_partial
import Theorems.hex_88.hex_63.Thm_Formalism_MainNotions_PrimeDegreeVariant_exactRowOccurrence_of
import Theorems.hex_82.hex_52.Thm_Formalism_MainNotions_PrimeDegreeVariant_rowMultiplicity_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (C : ℝ) : IntegralityGoodReduction Y C := by
  intro h
  obtain ⟨hA, hB, hth, hE, hT, hTt, hR, hL, hg, hC⟩ := h
  have h1 : Conclusion1 Y := baseChange_preserves_unitary_of Y hA hB hth
  have he : ExponentBlockSplitting Y := idempotent_acts_trivially_of Y hE
  have hc : IdempotentCentral D := idempotentCentral_holds D
  have h3 : PointsLemma Y C := latticeChain_succ_of_partial Y C hC hL hg
  refine ⟨h1, he, h3, ?_, ?_, exactRowOccurrence_of Y hTt hR (exactMultiplicityOne_of Y hL), rowMultiplicity_of Y C hTt hR h3⟩
  · exact (thetaUpInV0_iff_sharp D).2 (thetaUpInV0_of Y _ _ _ hc h1 he hT.levelS)
  · exact thetaUpInV0_of Y _ _ _ hc h1 he hT.level0
end Formalism.MainNotions.PrimeDegreeVariant
