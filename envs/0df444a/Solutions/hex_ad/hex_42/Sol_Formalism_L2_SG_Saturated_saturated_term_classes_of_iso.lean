-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.saturated_term_classes_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:35.540478+00:00
-- url     : https://prove2.me/submissions/bdaa58eb-4eb5-4f1d-a631-42ad12b94308

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_b2.hex_54.Thm_Formalism_L2_SG_Saturated_saturated_g_zero
import Theorems.hex_55.hex_a0.Thm_Formalism_L2_SG_Saturated_sat_Gne
import Theorems.hex_67.hex_27.Thm_Formalism_L2_SG_Saturated_sat_gen
import Theorems.hex_00.hex_71.Thm_Formalism_L2_SG_Saturated_sat_rel
import Theorems.hex_60.hex_87.Thm_Formalism_L2_SG_Saturated_sat_feqF
import Theorems.hex_df.hex_3b.Thm_Formalism_L2_SG_Saturated_tsat_of
import Theorems.hex_11.hex_cd.Thm_Formalism_L2_SG_Saturated_sat_BBF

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution (hrows : IsRowReps D F0 what₂) (hTF : TermFun D u u') (hBF : BBFun D u u')
    (hGen : GenIso (VS D) D.R.rS (gS D)) (hRel : RelIso (VS D) D.R.rS D.host.F) (hFeq : FeqFIso (VS D) D.R.rS)
    (hBB : BBIso (VS D) D.R.rS (gS D)) (p : HeightOneSpectrum (𝓞 D.host.F)) :
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.G = 0} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.G ≠ 0} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.generic} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.generic} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.relevant} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.relevant} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.FeqF} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.FeqF} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | termBBne t p} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ termBBne t p} := by
  have hrow : ∀ Λ ∈ what₂, IsRowLat D F0 Λ := hrows.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tsat_of (fun Λ => {c | Gt _ _ _ c = 0}) (fun Λ hΛ => saturated_g_zero (hTF F0 Λ (hrow Λ hΛ)).1)
  · exact tsat_of (fun Λ => {c | Gt _ _ _ c ≠ 0}) (fun Λ hΛ => sat_Gne (hTF F0 Λ (hrow Λ hΛ)).1)
  · exact tsat_of (fun Λ => {c | IsGen _ _ _ (gS D) c}) (fun Λ hΛ => (sat_gen hGen (hTF F0 Λ (hrow Λ hΛ)).2.2.2.1).1)
  · exact tsat_of (fun Λ => {c | ¬ IsGen _ _ _ (gS D) c}) (fun Λ hΛ => (sat_gen hGen (hTF F0 Λ (hrow Λ hΛ)).2.2.2.1).2)
  · exact tsat_of (fun Λ => {c | IsRel _ _ _ D.host.F c}) (fun Λ hΛ => (sat_rel hRel (hTF F0 Λ (hrow Λ hΛ)).2.2.1).1)
  · exact tsat_of (fun Λ => {c | ¬ IsRel _ _ _ D.host.F c}) (fun Λ hΛ => (sat_rel hRel (hTF F0 Λ (hrow Λ hΛ)).2.2.1).2)
  · exact tsat_of (fun Λ => {c | IsFeqF _ _ _ c}) (fun Λ hΛ => (sat_feqF hFeq (hTF F0 Λ (hrow Λ hΛ)).2.2.2.2).1)
  · exact tsat_of (fun Λ => {c | ¬ IsFeqF _ _ _ c}) (fun Λ hΛ => (sat_feqF hFeq (hTF F0 Λ (hrow Λ hΛ)).2.2.2.2).2)
  · exact tsat_of (fun Λ => famOf _ _ _ (fun F' => BBneF D Λ (lf D F0) F' p))
      (fun Λ hΛ => (sat_BBF p hBB (fun P => hBF F0 Λ (hrow Λ hΛ) P)).1)
  · exact tsat_of (fun Λ => (famOf _ _ _ (fun F' => BBneF D Λ (lf D F0) F' p))ᶜ)
      (fun Λ hΛ => (sat_BBF p hBB (fun P => hBF F0 Λ (hrow Λ hΛ) P)).2)
end Formalism.L2.SG.Saturated
