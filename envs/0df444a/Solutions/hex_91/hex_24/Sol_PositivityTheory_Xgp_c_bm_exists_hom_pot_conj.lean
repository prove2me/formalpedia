-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.pot_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:35:55.868033+00:00
-- url     : https://prove2.me/submissions/4f87e8cb-e451-4f93-a579-dbca1118b261

import Mathlib
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Theorems.hex_62.hex_97.Thm_PositivityTheory_Xgp_c_bm_exists_hom_detFac_map
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {N j : ℕ}
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution (i : Fin N) (G h : Matrix (Fin N) (Fin N) ℂ) :
    blockPot j i (G.map (starRingEnd ℂ)) (h.map (starRingEnd ℂ)) = blockPot j i G h := by
  have e : (h.map (starRingEnd ℂ))ᴴ * G.map (starRingEnd ℂ) * h.map (starRingEnd ℂ) =
      (hᴴ * G * h).map (starRingEnd ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  unfold blockPot
  rw [e, detFac_map, minorIJ_map, Complex.conj_re, Complex.conj_re]
end PositivityTheory.Xgp.c_bm_exists_hom
