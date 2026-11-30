-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.not_bbne_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:58:47.944411+00:00
-- url     : https://prove2.me/submissions/acd564ad-046a-4ee4-b6ed-9a366ce681f5

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_10.hex_f6.Thm_Formalism_L2_SG_Saturated_not_BBneP_of_generic
import Theorems.hex_02.hex_c7.Thm_Formalism_L2_SG_Saturated_mem_famOf_mk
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
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
private theorem rep_iff_lemma_4 {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
    {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {P : LFlag S r T' → Prop}
    {Q : LFlag S r T' → Prop} (hF : QFun Λ F P Q) {t : TermQ Λ F P} {F₁ F₂ : LFlag S r T'}
    (h₁ : Rep Λ F P t F₁) (h₂ : Rep Λ F P t F₂) : Q F₁ ↔ Q F₂ := by
  obtain ⟨p₁, e₁⟩ := h₁
  obtain ⟨p₂, e₂⟩ := h₂
  have k₁ := mem_famOf_mk hF ⟨F₁, p₁⟩
  have k₂ := mem_famOf_mk hF ⟨F₂, p₂⟩
  rw [e₁] at k₁
  rw [e₂] at k₂
  exact k₁.symm.trans k₂
end D7
end Formalism.L2.SG.Saturated
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution (hrows : IsRowReps D F0 what₂) (hBF : BBFun D u u')
    {t : Term D u u' F0 what₂} (hg : t.generic) (p : HeightOneSpectrum (𝓞 D.host.F)) : ¬ termBBne t p := by
  rintro ⟨F₂, hrep₂, P, hcomap, hbb⟩
  obtain ⟨F₁, hrep₁, hgen⟩ := hg
  have hQF := hBF F0 t.lam (hrows.1 t.lam t.mem) P
  exact not_BBneP_of_generic hgen P ((rep_iff_lemma_4 hQF hrep₁ hrep₂).mpr hbb)
end Formalism.L2.SG.Saturated
