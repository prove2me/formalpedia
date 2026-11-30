-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.ConjInvariant.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:48:22.335649+00:00
-- url     : https://prove2.me/submissions/1409eff0-0704-4614-87a4-ae5ffa984558

import Mathlib
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_37.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_ConjugationInvariantDistributions_TheoremA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace PositivityTheory.PfBern.ThmA
namespace ConjInvariant
theorem _root_.solution {H K : Subgroup G} (hHK : H ≤ K)
    {D : Module.Dual ℂ (locallyConstantCompactSupport G ℂ ℂ)} (hD : ConjInvariant K D) :
    ConjInvariant H D :=
  fun h hh f => hD h (hHK hh) f
end ConjInvariant
end PositivityTheory.PfBern.ThmA
