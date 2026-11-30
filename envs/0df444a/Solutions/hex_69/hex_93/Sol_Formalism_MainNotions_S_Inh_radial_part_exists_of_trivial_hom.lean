-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.radial_part_exists_of_trivial_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:19.135132+00:00
-- url     : https://prove2.me/submissions/9d686ef8-9076-4a83-bcf2-0368857f8e23

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_89.hex_aa.Thm_Formalism_MainNotions_S_Inh_radial_part_exists_iff_well_defined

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
theorem _root_.solution (L : Lev) [Subsingleton L.Hom] : ∃ R, L.IsRadQQ R :=
  (radial_part_exists_iff_well_defined L).2 fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
end Formalism.MainNotions.S.Inh
