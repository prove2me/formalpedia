-- Prove2me | solution 1 for Formalism.MainNotions.J.family_mass_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:42.322036+00:00
-- url     : https://prove2.me/submissions/755cf908-92cc-4e8f-96a2-9f57c5c3badc

import Mathlib
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Theorems.hex_bc.hex_1b.Thm_Formalism_MainNotions_J_mass_ratio_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : ∀ x (i : Fm.Ix x), StandardLattice.MassRatio₂ (Fm.D x i)) :
    LocalBesselAndTopKernel.SecondSizeStatement Fm :=
  fun x i => mass_ratio_alt (Fm.D x i) (h x i)
end Formalism.MainNotions.J
