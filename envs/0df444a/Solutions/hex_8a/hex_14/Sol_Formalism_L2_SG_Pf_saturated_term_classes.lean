-- Prove2me | solution 1 for Formalism.L2.SG.Pf.saturated_term_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:34.97953+00:00
-- url     : https://prove2.me/submissions/d72ae2a2-9f9f-46b8-921c-fdc2089df3c9

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_02.hex_33.Thm_Formalism_L2_SG_Pf_generic_isomorphism_holds
import Theorems.hex_74.hex_da.Thm_Formalism_L2_SG_Pf_big_block_isomorphism_holds
import Theorems.hex_98.hex_74.Thm_Formalism_L2_SG_Pf_flag_equivalence_isomorphism
import Theorems.hex_58.hex_c4.Thm_Formalism_L2_SG_Pf_relative_isomorphism_holds
import Theorems.hex_bc.hex_eb.Thm_Formalism_L2_SG_Pf_big_block_function_holds
import Theorems.hex_ad.hex_42.Thm_Formalism_L2_SG_Saturated_saturated_term_classes_of_iso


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (hrows : IsRowReps D F0 what₂) (hTF : TermFun D u u')
    (p : HeightOneSpectrum (𝓞 D.host.F)) :
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.G = 0} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.G ≠ 0} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.generic} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.generic} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.relevant} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.relevant} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.FeqF} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.FeqF} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | termBBne t p} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ termBBne t p} :=
  saturated_term_classes_of_iso hrows hTF (big_block_function_holds D u u') (generic_isomorphism_holds _) (relative_isomorphism_holds _) flag_equivalence_isomorphism (big_block_isomorphism_holds _) p
end Formalism.L2.SG.Pf
