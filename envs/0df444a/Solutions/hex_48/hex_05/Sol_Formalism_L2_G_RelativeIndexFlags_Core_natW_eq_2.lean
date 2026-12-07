-- Prove2me | solution 2 for Formalism.L2.G.RelativeIndexFlags.Core.natW_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:39.836546+00:00
-- url     : https://prove2.me/submissions/65ee60d4-545f-49a0-b8d3-2cd1dc42468c

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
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
theorem solution {m : ℕ} (lam : DomWeight (m + 1)) : lam.natW = nuOf lam.w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
