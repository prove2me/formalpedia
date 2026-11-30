-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.saturated_g_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:56.101543+00:00
-- url     : https://prove2.me/submissions/7a00d2fa-3ab4-42d2-8023-b3699e189251

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_ed.hex_19.Thm_Formalism_L2_SG_Saturated_gval_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
variable {P : LFlag S r T' → Prop}
private theorem gt_mk_lemma_3 (hG : GFun Λ F P) (x : Carrier P) : Gt Λ F P (mk Λ F P x) = Gval F x.1 :=
  congrArg (Quot.lift (fun y : Carrier P => Gval F y.1) hG) (Quot.out_eq (mk Λ F P x))
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end D7
end Formalism.L2.SG.Saturated
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
variable {P : LFlag S r T' → Prop}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution (hG : GFun Λ F P) : IsSat Λ F P {t | Gt Λ F P t = 0} := by
  intro β x hp hx
  have hx' : Gval F x.1 = 0 := by
    rw [← gt_mk_lemma_3 hG]
    exact hx
  show Gt Λ F P (mk Λ F P ⟨act β x.1, hp⟩) = 0
  rw [gt_mk_lemma_3 hG]
  show Gval F (act β x.1) = 0
  rw [gval_act]
  exact hx'
end Formalism.L2.SG.Saturated
