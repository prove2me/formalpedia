-- Prove2me | solution 1 for Formalism.L2.DIV.diag_block_det_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:30:04.769698+00:00
-- url     : https://prove2.me/submissions/13021606-2c5b-408a-872f-902c9dcc0c24

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {κ : Type} [CommRing κ] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution {b : Fin n → ℕ} (c : ℕ) {g : GL (Fin n) κ} (h : g ∈ blockTri b) :
    ((dBlk b c g : κˣ) : κ) =
      ((g : Matrix (Fin n) (Fin n) κ).submatrix (Subtype.val : {a : Fin n // b a = c} → Fin n) Subtype.val).det := by
  unfold dBlk; rw [extendOne_of_mem _ h]; rfl
end Formalism.L2.DIV
