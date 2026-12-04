-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.blk_lhs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:06:45.015478+00:00
-- url     : https://prove2.me/submissions/ddecdcf3-e519-4dc3-91cf-dc5b1b489c82

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Theorems.hex_51.hex_fb.Thm_Formalism_L2_G_Cmp_even_block_row_action_eval
import Theorems.hex_99.hex_d8.Thm_Formalism_L2_G_RelativeIndexFlags_Core_map_bl
import Theorems.hex_9a.hex_e1.Thm_Formalism_L2_G_RelativeIndexFlags_Core_nAt_map_inv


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
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {LL : Type} [Field LL]
  (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (lam : Tau → DomWeight (P.m + 1))
  (M N : Tau → GL (Fin (P.m + 1)) LL) (embLL : LL →+* ℂ)
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution (v : Fin P.nV) (s : Fin (P.n' v)) (f : MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) ℤ)
    (zz : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) :
    zz.det ^ (eAt P v s) * eval (fun a => zz a.1 a.2) (map embLL (bl P rfl pos N v s f)) =
      ((niAt P rfl pos N v s).map embLL * zz).det ^ (eAt P v s) *
        eval (fun a => ((niAt P rfl pos N v s).map embLL * zz) a.1 a.2) (map (Int.castRingHom ℂ) f) := by
  rw [map_bl, even_block_row_action_eval, nAt_map_inv]
end Formalism.L2.G.RelativeIndexFlags.Core
