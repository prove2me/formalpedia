-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.exists_char_ne_one_of_secondCountable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:33:40.166875+00:00
-- url     : https://prove2.me/submissions/ec3fc806-b6e7-4353-9728-7a762675705b

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_5f.hex_75.Thm_GroundTheory_Automorphic_CompactAbelianFourier_exists_char_ne_one_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution [SecondCountableTopology C] {g : C} (hg : g ≠ 1) :
    ∃ χ : C →ₜ* Circle, χ g ≠ 1 := by
  borelize C
  exact exists_char_ne_one_alt (μ := Measure.haar) hg
end GroundTheory.Automorphic.CompactAbelianFourier
