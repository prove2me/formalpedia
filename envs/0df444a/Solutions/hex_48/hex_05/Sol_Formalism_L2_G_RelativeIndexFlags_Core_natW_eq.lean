-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.natW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:05:17.805004+00:00
-- url     : https://prove2.me/submissions/067f3ef4-3bb5-4c0e-9267-4fc33f3f4b83

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Theorems.hex_ea.hex_62.Thm_Formalism_L2_G_RelativeIndexFlags_Core_detShift_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {m : ℕ} (lam : DomWeight (m + 1)) : lam.natW = nuOf lam.w := by
  funext i
  unfold DomWeight.natW nuOf
  rw [detShift_eq]
end Formalism.L2.G.RelativeIndexFlags.Core
