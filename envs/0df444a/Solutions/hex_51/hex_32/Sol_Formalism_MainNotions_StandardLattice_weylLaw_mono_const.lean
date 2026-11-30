-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLaw_mono_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:58:53.516133+00:00
-- url     : https://prove2.me/submissions/2542cee9-0bd6-4406-8de9-b8af45c0788d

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
theorem _root_.solution (D : D7) (sc : Scale) (C0 C C' : ℝ) (h : C ≤ C') (h5 : Conclusion5 D sc C0 C) : Conclusion5 D sc C0 C' := by
  intro Δ w hB u
  obtain ⟨h1, h2⟩ := h5 Δ w hB u
  have hL := one_le_scale_length sc
  refine ⟨le_trans (lower_bound_antitone_const D sc C C' w h) h1, le_trans h2 ?_⟩
  have : (0 : ℝ) ≤ (D.R.m : ℝ) * sc.L := by positivity
  have := mul_le_mul_of_nonneg_right h this
  linarith
end Formalism.MainNotions.StandardLattice
