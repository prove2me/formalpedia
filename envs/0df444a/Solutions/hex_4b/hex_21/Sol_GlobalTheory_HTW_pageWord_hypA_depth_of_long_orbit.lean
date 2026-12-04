-- Prove2me | solution 1 for GlobalTheory.HTW.pageWord_hypA_depth_of_long_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:47:25.799648+00:00
-- url     : https://prove2.me/submissions/69ce483f-3660-4648-b6fb-d6126af75d98

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersLeastPowerDepthSpecStatement
import Definitions.hex_78.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LongOrbitThickLettersClustersAndLengthStatement
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickIffThickEmbeddingStatement
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeParametersRoundedSizeBoundStatement
import Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordClusterDepthLongOrbit
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_T_leastPowerDepth_spec
import Theorems.hex_19.hex_ed.Thm_GlobalTheory_T_longOrbit_thickLetters_clusters_and_length
import Theorems.hex_4f.hex_cb.Thm_GlobalTheory_T_mul_smallBounds_le_roundedSizeBound
import Theorems.hex_3f.hex_ce.Thm_GlobalTheory_T_twistedDualOrbitPageWord_box
import Theorems.hex_69.hex_fc.Thm_GlobalTheory_T_twistedDualOrbitPageWord_thick_iff_thickEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW
namespace GlobalTheory.HTW
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hP : ParameterChoice' D L) (C : ℝ)
    (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG) (l : ℕ) (hR : Roomy L C) (hl : 11 ≤ l)
    (hlA : (l : ℝ) < LevelStarExponents.lA L) (ho : 4 * D.host.Lw < orderOf φ.2) :
    (pageWord L j ε τ φ).HypA (depth L l) := by
  obtain ⟨-, hLw, h2⟩ := GlobalTheory.T.leastPowerDepth_spec L hP l hl
  have h1 : 1 ≤ depth L l := le_trans (by norm_num) (h2 hlA)
  obtain ⟨hcl, hn⟩ := GlobalTheory.T.longOrbit_thickLetters_clusters_and_length D.host τ φ (depth L l) ho h1 hLw
  have hbox := GlobalTheory.T.twistedDualOrbitPageWord_box L C j ε τ φ hR
  have hth : (pageWord L j ε τ φ).thick = fun i : ZMod (orderOf φ) => Thick D.host (letter τ φ i) :=
    funext fun i => propext (GlobalTheory.T.twistedDualOrbitPageWord_thick_iff_thickEmbedding L C j ε τ φ hR i)
  have hpar := GlobalTheory.T.mul_smallBounds_le_roundedSizeBound L 40 C (depth L l) hR (by norm_num) (by linarith [hR.1]) hLw
  refine ⟨fun i => ?_, h1, hn, fun _ => ?_, ?_⟩
  · have := hbox.2.2.2.2.2 i
    have h0 : (0 : ℤ) ≤ ((pageWord L j ε τ φ).η : ℤ) := Int.natCast_nonneg _
    linarith
  · show 40 * (depth L l + 1) * (wHat D + sHat L + etaHat L + 1) ≤ bHat L
    exact_mod_cast hpar
  · rw [hth]; exact hcl
end GlobalTheory.HTW
