-- Prove2me | solution 1 for Formalism.L2.Col.Deco.SameOff.dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:07:48.373325+00:00
-- url     : https://prove2.me/submissions/f7e0b007-3598-4716-8a3b-935e9713b1d9

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable [StarRing E]
variable [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
namespace Deco.SameOff
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {d d' : Deco E n ST SG} (h : Deco.SameOff ST SG v d d')
    (c : DiaG E ST) : Deco.SameOff ST SG v (d.dia c) (d'.dia c) where
  N := h.N
  f Q hQ := by
    funext z
    show (c Q).1 * d.f Q z = (c Q).1 * d'.f Q z
    rw [h.f Q hQ]
  be := h.be
end Deco.SameOff
end Formalism.L2.Col
