-- Prove2me | solution 1 for GlobalTheory.Adelic.LinSys.exists_frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:21:35.942647+00:00
-- url     : https://prove2.me/submissions/b5a6d9fb-758f-4c76-a52b-010b86c6d518

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_Adelic_LinSys_mem_chartAt
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable {K K' : Type} [Field K] [Field K'] (x : Sp K ⟶ S.Y)
namespace GlobalTheory.Adelic.LinSys
theorem _root_.solution (i : S.L.ι) (hi : ptOf x ∈ S.L.U i) :
    ∃ c : K, c ≠ 0 ∧ (∀ s : S.L.Sec, valR x (S.L.U i) (s.f i) = c * S.val x s) ∧
      ∀ (m : ℤ) (s : (lbZPow S.L m).Sec), valR x (S.L.U i) (zfun s i) = c ^ m * S.powVal x s := by
  set j := S.chartAt (ptOf x)
  have h : ⊤ ≤ x ⁻¹ᵁ (S.L.U i ⊓ S.L.U j) := (le_iff_ptOf_mem x _).2 ⟨hi, S.mem_chartAt _⟩
  refine ⟨(Units.map (valMap x _ h).hom.toMonoidHom (S.L.g i j)).val, Units.ne_zero _, fun s => ?_, fun m s => ?_⟩
  · rw [← valR_res x inf_le_left h, s.compat i j, valR_mul x _ h, valR_res x inf_le_right h, valR_eq x _ h]
    rfl
  · have e := congrArg (valR x _) (zfun_rel s i j inf_le_left inf_le_right le_rfl)
    rw [valR_mul x _ h, show res le_rfl (S.L.g i j) = S.L.g i j from Units.ext (LB.resG_self _ _)] at e
    refine ((valR_res x inf_le_left h _).symm.trans e).trans (congrArg₂ (· * ·) ?_ (valR_res x inf_le_right h _))
    rw [valR_eq x _ h, ← Units.val_zpow_eq_zpow_val, ← map_zpow]
    rfl
end GlobalTheory.Adelic.LinSys
