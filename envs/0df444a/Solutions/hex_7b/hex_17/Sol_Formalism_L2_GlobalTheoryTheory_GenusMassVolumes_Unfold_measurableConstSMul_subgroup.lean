-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableConstSMul_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:00:36.06714+00:00
-- url     : https://prove2.me/submissions/8b5897a7-ec54-4f44-805a-d1423d3ccfdf

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
theorem _root_.solution (Γ : Subgroup G) : MeasurableConstSMul Γ G := ⟨fun γ => measurable_const_mul (γ : G)⟩
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
