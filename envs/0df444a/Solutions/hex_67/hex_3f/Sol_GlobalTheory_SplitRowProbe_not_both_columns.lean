-- Prove2me | solution 1 for GlobalTheory.SplitRowProbe.not_both_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:07:36.842212+00:00
-- url     : https://prove2.me/submissions/770f3e79-ebf0-4b41-a11a-c3a99cda6941

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Theorems.hex_5c.hex_8d.Thm_GlobalTheory_SplitRowProbe_embIn_xor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitRowProbe
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.SplitRowProbe
theorem _root_.solution : ¬ (PlIn (N := D.nd) D.nbr i true w hw ∧ PlIn (N := D.nd) D.nbr i false w hw) := by
  rintro ⟨⟨⟨τ⟩, h1⟩, -, h2⟩
  rcases embIn_xor D i w hw τ with h | h
  · exact h.2 (h2 τ)
  · exact h.2 (h1 τ)
end GlobalTheory.SplitRowProbe
