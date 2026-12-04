-- Prove2me | solution 1 for GlobalTheory.Adelic.LinSys.mem_subPts_cut_baseChange_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:03:56.156239+00:00
-- url     : https://prove2.me/submissions/5fd80202-5003-4d6f-a411-65527479a8d8

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_Adelic_LinSys_exists_coords_baseChange
import Theorems.hex_96.hex_28.Thm_GlobalTheory_Adelic_LinSys_mem_subPts_cut_iff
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
namespace GlobalTheory.Adelic.LinSys
theorem _root_.solution (E : Type) [Field E] [Algebra k E] {ι : Type} (s : ι → Fin S.N → E)
    {Ω : Type} [Field Ω] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω] (x : (S.baseChange E).Pt Ω) :
    x ∈ (S.baseChange E).subPts ((S.baseChange E).cut s) Ω ↔
      ∀ i, ∑ j, algebraMap E Ω (s i j) * S.coords (toBase x).1 j = 0 := by
  obtain ⟨c, hc, h⟩ := S.exists_coords_baseChange E x.1
  refine ((S.baseChange E).mem_subPts_cut_iff s x).trans (forall_congr' fun i => ?_)
  rw [h, ← mul_eq_zero_iff_left hc (b := ∑ j, algebraMap E Ω (s i j) * S.coords (toBase x).1 j), Finset.mul_sum]
  exact Eq.congr_left (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
end GlobalTheory.Adelic.LinSys
