-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.familyFormalDegree_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:30.038903+00:00
-- url     : https://prove2.me/submissions/665cb076-adc9-4779-adb8-e97b8a2ccfdb

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_1d.hex_7d.Thm_Formalism_MainNotions_StandardLattice_formalDegreeBound_all_unitaryGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C3 c0 : ℝ) (hc0 : 0 < c0) (hC : 2 / c0 ≤ C3)
    (hL : FamilyTheoremThreeAdmitted Fm → ∀ x (i : Fm.Ix x), FormalDegreeLowerBound (Fm.D x i) C3)
    (hU : FamilyTheoremThreeAdmitted Fm → ∀ x (i : Fm.Ix x), FormalDegreeUpperBound (Fm.D x i) C3 c0) : FamilyTheoremThreeAll Fm C3 :=
  fun hA x i => formalDegreeBound_all_unitaryGroups (Fm.D x i) C3 c0 hc0 hC (hA x i).2.1 (hA x i).2.2 (hL hA x i) (hU hA x i)
end Formalism.MainNotions.StandardLattice
