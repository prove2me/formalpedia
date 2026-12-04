-- Prove2me | solution 1 for Formalism.L2.Col.ob2rMat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:42:43.581872+00:00
-- url     : https://prove2.me/submissions/f24d2be7-3a4d-4e4d-8d36-ac81a3c82ec6

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} : ob2rMat (1 : (Fin N → k) ≃ₗ[k] (Fin N → k)) = 1 := by
  ext l s
  unfold ob2rMat
  rw [show (1 : (Fin N → k) ≃ₗ[k] (Fin N → k)) (Pi.single s 1) = Pi.single s 1 from rfl, Matrix.one_apply, Pi.single_apply]
end Formalism.L2.Col
