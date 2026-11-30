-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypic_lattice_corollary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:58.818632+00:00
-- url     : https://prove2.me/submissions/c48c8663-b09c-4dfc-b7e2-666e12a7f977

import Definitions.hex_e7.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesStable
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
import Definitions.hex_d1.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsNonzeroMultipleMemLattice
import Definitions.hex_b8.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesLattice
import Definitions.hex_28.hex_7f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicLatticeCorollary
import Theorems.hex_be.hex_d8.Thm_Formalism_MainNotions_G_GLWeightTheory_dual_lattice_values_mem_scaled
import Theorems.hex_3f.hex_81.Thm_Formalism_MainNotions_G_GLWeightTheory_generated_lattice_corollary_of_thm
import Theorems.hex_3f.hex_ad.Thm_Formalism_MainNotions_G_GLWeightTheory_hwv_generated_multiple_of_hwv
import Theorems.hex_b7.hex_e6.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_lattice_of_five_parts
import Theorems.hex_75.hex_c8.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_fixed_mem
import Theorems.hex_e8.hex_0f.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_inter_subspace_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h12 : NablaDeltaComparisonField D) : TranslateCorollaryField D :=
  isotypic_lattice_of_five_parts D (isotypic_projector_fixed_mem D h2) hwv_generated_multiple_of_hwv dual_lattice_values_mem_scaled lattice_inter_subspace_basis (generated_lattice_corollary_of_thm D h12 hwv_generated_multiple_of_hwv)
end Formalism.MainNotions.G.GLWeightTheory
