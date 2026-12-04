-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.niAt_map_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:09.708491+00:00
-- url     : https://prove2.me/submissions/1f35f8e4-272c-4375-a5fa-9ca0e58e885c

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_73.hex_1f.Thm_Formalism_L2_G_RelativeIndexFlags_Core_niAt_mul_nAt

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
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL]
  (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (N : Tau → GL (Fin n) LL)
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {R : Type} [Field R] (φ : LL →+* R) (v : Fin P.nV) (s : Fin (P.n' v)) :
    (niAt P h pos N v s).map φ * (nAt P h pos N v s).map φ = 1 := by
  rw [← Matrix.map_mul, niAt_mul_nAt, Matrix.map_one φ φ.map_zero φ.map_one]
end Formalism.L2.G.RelativeIndexFlags.Core
