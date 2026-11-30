-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_first_bound_of_mass_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:16.990182+00:00
-- url     : https://prove2.me/submissions/8d6c47e1-cbdc-4c21-ae72-940e04166060

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Theorems.hex_f1.hex_16.Thm_Formalism_MainNotions_BridgeLemma_first_bound_of_mass_ratio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cg cb Cu cT CT C0 A : ℝ) (h1 : VanishingOnXAndXPlusMass.familyUnitInput Fm)
    (hM : AuxiliaryNormPrimes.FamilyRankTwoMassBound Fm Cg cb Cu cT CT C0 A) (hCl : 1 ≤ sCl Fm) : VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 A := by
  obtain ⟨C₂, x0, hx0⟩ := hM
  refine ⟨max 408 (|C₂| + 1), Real.exp 1 * Real.pi, x0, fun x hx i u u' => ?_⟩
  refine first_bound_of_mass_ratio _ _ u u' _ _ _ _ _ _ _ _ _ C₂ _ (h1 x i) (hx0 x hx i u u') ?_ (le_max_left _ _) hCl
  have h2 : |C₂| + 1 ≤ max 408 (|C₂| + 1) := le_max_right _ _
  have h3 : 0 ≤ |C₂| := abs_nonneg _
  have h4 : C₂ ^ 2 = |C₂| ^ 2 := (sq_abs C₂).symm
  rw [h4]
  nlinarith
end Formalism.MainNotions.BridgeLemma
