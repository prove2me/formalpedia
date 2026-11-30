-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.radial_part_exists_iff_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:50.430336+00:00
-- url     : https://prove2.me/submissions/b502a31a-d142-41fa-9179-f3e96148b804

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_79.hex_29.Thm_Formalism_MainNotions_S_Inh_bounded_domain_isOpen
import Theorems.hex_71.hex_74.Thm_Formalism_MainNotions_S_Inh_germ_radial_part_eq_of_local_picture
import Theorems.hex_f5.hex_ab.Thm_Formalism_MainNotions_S_Inh_germ_radial_part_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (L : Lev) : (∃ R, L.IsRadQQ R) ↔ RadialOperatorsWellDefinedOnGerms L := by
  constructor
  · rintro ⟨R, hR⟩ Y a b J₁ h₁ J₂ h₂ U hU hUB hJ x hx
    obtain ⟨hrad, -, hloc⟩ := hR Y a b
    have e₁ := hrad J₁ ⟨h₁.1, h₁⟩ x (hUB hx)
    have e₂ := hrad J₂ ⟨h₂.1, h₂⟩ x (hUB hx)
    exact e₁.trans ((hloc U hU hUB _ _ hJ x hx).trans e₂.symm)
  · intro hw
    refine ⟨fun Y => Matrix.of fun a b => germRadialPart L Y a b, fun Y a b => ⟨?_, ?_, ?_⟩⟩
    · intro J hJ x hx
      exact (germ_radial_part_eq_of_local_picture L hw Y a b _ x J hJ.2 L.BD (bounded_domain_isOpen L) hx subset_rfl (fun _ _ => rfl)).symm
    · exact germ_radial_part_local L hw Y a b _ (bounded_domain_isOpen L)
    · intro U hU _
      exact germ_radial_part_local L hw Y a b U hU
end Formalism.MainNotions.S.Inh
