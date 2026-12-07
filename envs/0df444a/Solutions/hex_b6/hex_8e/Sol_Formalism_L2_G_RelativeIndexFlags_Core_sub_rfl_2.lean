-- Prove2me | solution 2 for Formalism.L2.G.RelativeIndexFlags.Core.sub_rfl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:33:31.497756+00:00
-- url     : https://prove2.me/submissions/4bc0c231-b40f-4b72-bf7b-1e85dfc07acf

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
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
theorem solution {k : ℕ} {R : Type} (h : k = k) (A : Matrix (Fin k) (Fin k) R) :
    A.submatrix (finCongr h) (finCongr h) = A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
