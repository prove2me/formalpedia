-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.Term.toSig_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:55:24.158297+00:00
-- url     : https://prove2.me/submissions/405e1a74-7600-4346-b7be-d1fc2527ac43

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.L2.SG.TermDef
namespace Term
theorem _root_.solution {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} :
    Function.Injective (Term.toSig (u' := u') (F0 := F0) (what₂ := what₂)) := by
  intro t1 t2 h
  cases t1
  cases t2
  cases h
  rfl
end Term
end Formalism.L2.SG.TermDef
