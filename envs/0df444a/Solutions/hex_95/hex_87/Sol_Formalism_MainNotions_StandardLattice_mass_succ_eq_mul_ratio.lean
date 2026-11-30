-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.mass_succ_eq_mul_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:13.313215+00:00
-- url     : https://prove2.me/submissions/d25d3a52-276b-41be-8f74-d12125257bf9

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
import Theorems.hex_2d.hex_d7.Thm_Formalism_MainNotions_StandardLattice_mass_ratio_eq
import Theorems.hex_f0.hex_5e.Thm_Formalism_MainNotions_StandardLattice_mass_ratio_pos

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
theorem _root_.solution (D : D7) (h2b : MassRatio₂ D) (hv : 0 < D.host.v) (M : ℕ) (hM : 3 ≤ M) :
    massI D (M - 1) ≠ 0 ∧ massI D M = massI D (M - 1) * ratioH D M := by
  have h := h2b M hM
  rw [mass_ratio_eq] at h
  have hp := mass_ratio_pos D hv M (by omega)
  have hb : massI D (M - 1) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    exact hp.ne h
  exact ⟨hb, by rw [div_eq_iff hb] at h; rw [h]; ring⟩
end Formalism.MainNotions.StandardLattice
