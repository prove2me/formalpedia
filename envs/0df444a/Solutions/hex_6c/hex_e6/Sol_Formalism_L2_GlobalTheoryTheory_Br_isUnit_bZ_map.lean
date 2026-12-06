-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.isUnit_bZ_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:25:32.29867+00:00
-- url     : https://prove2.me/submissions/f6e339b7-4efc-4b86-aa67-bfad3beec052

import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitALMap
import Definitions.hex_bd.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitBZMap
import Theorems.hex_8d.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_Br_bZ_isUnitS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (τ : D.what₂.Tau) :
    IsUnit ((bZ u Tf.til.z0).map (Formalism.L2.Forms.embT D τ)).det := by
  have := (bZ_isUnitS Tf).map (Formalism.L2.Forms.embT D τ)
  rw [RingHom.map_det] at this
  exact this
end Formalism.L2.GlobalTheoryTheory.Br
