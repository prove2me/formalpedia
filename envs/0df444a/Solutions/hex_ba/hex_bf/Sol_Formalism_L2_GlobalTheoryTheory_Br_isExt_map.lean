-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.isExt_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:29:43.4457+00:00
-- url     : https://prove2.me/submissions/03162902-307a-4a97-828a-f76c8fb783f1

import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7}
variable {z0 : Fin (D.R.N D.R.m) → D.host.E} {R : Type} [CommRing R] {φ : D.host.E →+* R}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {a : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E} {A : Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) D.host.E}
    (ha : IsExt D z0 (RingHom.id D.host.E) a A) : IsExt D z0 φ (a.map φ) (A.map φ) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hm : (iXm D).map (RingHom.id D.host.E) = iXm D := by ext i j; rfl
  rw [hm] at ha1
  refine ⟨?_, ?_⟩
  · rw [← Matrix.map_mul, ha1, Matrix.map_mul]
  · have hz : (fun i => (RingHom.id D.host.E) (z0 i)) = z0 := rfl
    rw [hz] at ha2
    funext i
    have := congrArg (fun w => φ (w i)) ha2
    rw [← this, RingHom.map_mulVec]; rfl
end Formalism.L2.GlobalTheoryTheory.Br
