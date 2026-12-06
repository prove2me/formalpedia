-- Prove2me | solution 2 for P2M_ChowFormHeightComparison__CF_stPts_eeb1a7f45e6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:09.783737+00:00
-- url     : https://prove2.me/submissions/2569ccd0-d432-4556-84b3-4c8157b0bd26

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_57.hex_80.Thm_P2M_ChowFormHeightComparison__CF_P_isProjPrime_e59e8bbdc149
import Theorems.hex_c1.hex_f6.Thm_P2M_ChowFormHeightComparison__CF_P_mem_iff_5ed921903b85
import Theorems.hex_2c.hex_1e.Thm_P2M_ChowFormHeightComparison__CF_P_specializes_iff_ab303775f4b6
import Theorems.hex_09.hex_49.Thm_P2M_ChowFormHeightComparison__CF_P_exists_pt_576123106d7e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
namespace ChowFormHeightComparison₂.CF
theorem _root_.solution : StPts := fun _ _ _ _ _ _ _ _ hE =>
  ⟨P.isProjPrime hE, P.specializes_iff hE, P.exists_pt hE, fun _ _ hu => P.mem_iff hE hu⟩
end ChowFormHeightComparison₂.CF
