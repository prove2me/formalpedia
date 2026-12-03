-- Prove2me | solution 1 for GlobalTheory.Adelic.LinSys.exists_coords_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:13.638564+00:00
-- url     : https://prove2.me/submissions/277cc2ac-797c-4b6e-9921-abc10016ab37

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_Adelic_LinSys_mem_chartAt
import Theorems.hex_b0.hex_b6.Thm_GlobalTheory_Adelic_LinSys_le_chartAt
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Adelic_LinSys_exists_frame_change
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal)
open GlobalTheory.Adelic.LinSys
variable {k : Type} [Field k] (S : LinSys k)
variable (E : Type) [Field E] [Algebra k E]
namespace GlobalTheory.Adelic.LinSys
theorem _root_.solution {K : Type} [Field K] (x : Sp K ⟶ (S.baseChange E).Y) :
    ∃ c : K, c ≠ 0 ∧ (S.baseChange E).coords x = c • S.coords (x ≫ S.bcFst E) := by
  have hm := (S.baseChange E).mem_chartAt (ptOf x)
  obtain ⟨c, hc, h, -⟩ := S.exists_frame_change (x ≫ S.bcFst E) ((S.baseChange E).chartAt (ptOf x) PUnit.unit)
    (LB.pull_U_le _ _ hm)
  exact ⟨c, hc, funext fun j => (valR_appLE x _ _ ((S.baseChange E).le_chartAt x) _).trans (h _)⟩
end GlobalTheory.Adelic.LinSys
