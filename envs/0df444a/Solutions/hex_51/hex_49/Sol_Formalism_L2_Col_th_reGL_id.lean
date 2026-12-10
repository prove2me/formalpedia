-- Prove2me | solution 1 for Formalism.L2.Col.th_reGL_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:13.595128+00:00
-- url     : https://prove2.me/submissions/6a4265ff-6135-4828-96a6-21f572ef51aa

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Forms_reGL_rfl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (R : Type) [CommRing R] :
    (Formalism.L2.Forms.reGL (rfl : n = n) R).toMonoidHom = MonoidHom.id (GL (Fin n) R) :=
  MonoidHom.ext fun x => Formalism.L2.Forms.reGL_rfl R x
end Formalism.L2.Col
