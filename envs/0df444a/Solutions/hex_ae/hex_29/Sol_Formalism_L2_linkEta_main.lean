-- Prove2me | solution 1 for Formalism.L2.linkEta_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:51.690889+00:00
-- url     : https://prove2.me/submissions/440370c6-b75f-4b90-9c0b-b0def4cc58af

import Definitions.hex_7a.hex_98.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdL
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Theorems.hex_29.hex_fa.Thm_Formalism_L2_linkEtaTw_main
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement)
    (hfam : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ (M : MtFam (Fm.D x i)) (_ : NormalizedLocalCompatibility (Fm.D x i) M),
      HeckeTied (Fm.D x i) M ∧ ∀ z : (Fm.D x i).host.E, (Fm.D x i).host.conj z = IsCMField.complexConj _ z) :
    Formalism.MainNotions.LinkEta Fm :=
  linkEtaTw_main Fm h hfam
end Formalism.L2
