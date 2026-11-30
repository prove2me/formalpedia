-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLaw_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:49:14.201585+00:00
-- url     : https://prove2.me/submissions/cf9f6be8-8b3f-4d99-bda6-eec4628cdd98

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
import Theorems.hex_0a.hex_59.Thm_Formalism_MainNotions_StandardLattice_one_le_scale_length
import Theorems.hex_d7.hex_b2.Thm_Formalism_MainNotions_StandardLattice_lower_bound_antitone_const
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_StandardLattice_weylLaw_lower_eventually
import Theorems.hex_91.hex_ab.Thm_Formalism_MainNotions_StandardLattice_weylLaw_upper_eventually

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
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (eps C0 C3 : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) (hC3 : 0 ≤ C3) :
    ∃ C : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → MassRatio₂ D → VolumeEqMass₂ D → PointsLemma D C3 → Conclusion4a D →
      PartFourSectionBData D sc C3 C0 → Conclusion5 D sc C0 C := by
  obtain ⟨Ca, ha⟩ := weylLaw_lower_eventually eps C0 h1 h2
  obtain ⟨Cb, hb⟩ := weylLaw_upper_eventually eps C0 C3 h1 h2 hC3
  refine ⟨max Ca Cb, fun D sc he h2b h2v h3 h4a h4B Δ w hB u => ⟨?_, ?_⟩⟩
  · exact le_trans (lower_bound_antitone_const D sc Ca _ w (le_max_left _ _)) (ha D sc C3 he h2b h4a h4B Δ w hB u)
  · refine le_trans (hb D sc he h2b h2v h3 h4a h4B Δ w hB u) ?_
    have hL0 : 0 ≤ sc.L := le_trans zero_le_one (one_le_scale_length sc)
    have : (0 : ℝ) ≤ (D.R.m : ℝ) := by positivity
    have h := le_max_right Ca Cb
    gcongr
end Formalism.MainNotions.StandardLattice
