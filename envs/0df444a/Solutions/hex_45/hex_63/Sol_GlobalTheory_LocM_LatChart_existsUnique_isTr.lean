-- Prove2me | solution 1 for GlobalTheory.LocM.LatChart.existsUnique_isTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:07:27.178486+00:00
-- url     : https://prove2.me/submissions/348a591e-9f05-4042-a09c-1effe94b7d5e

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPoints
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulEqOneOfSubst
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagAtOfFlagAt
import Theorems.hex_01.hex_28.Thm_GlobalTheory_LocM_LatChart_valR_diagFn
import Theorems.hex_ec.hex_fb.Thm_GlobalTheory_LocM_LatChart_exists_diagAt_of_flagAt
import Theorems.hex_9a.hex_b7.Thm_GlobalTheory_LocM_LatChart_isUnit_diagFn
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_44.hex_10.Thm_GlobalTheory_GradedPieces_fn_ext
import Theorems.hex_4b.hex_b6.Thm_GlobalTheory_GradedPieces_valR_prod_zpow
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_84.hex_6d.Thm_GlobalTheory_LocM_IsNatMap_isMap
import Theorems.hex_5b.hex_b1.Thm_GlobalTheory_LocM_LatChart_exists_frameAt
import Theorems.hex_7c.hex_7b.Thm_GlobalTheory_LocM_MapUniq_isMap_unique
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatChart
namespace GlobalTheory.LocM.LatChart
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits →
    ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ (Z B : Mdl Y i₀) (L : Lat B), (∀ σ, Z.ty σ = Finset.range (Dw.mult σ + 1)) →
    ∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ), ∃! a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val := by
  intro E _ _ _ H Dw Xo p W hp hW Y i₀ Z B L hty q q' e
  have hg : q.g = q'.g := MapUniq.isMap_unique E H Dw Xo p W Y i₀ hp hW Z B q.g q'.g q.isMap q'.isMap
  refine ⟨∏ σ, ∏ i, (isUnit_diagFn hty q q' hg σ i).unit ^ e σ i, fun k _ x u u' d hu hu' hd => ?_, fun b hb => ?_⟩
  · have hx : ⊤ ≤ x ⁻¹ᵁ (q.U ⊓ q'.U) := le_preimage_inf hu.1 hu'.1
    rw [valR_prod_zpow x hx]
    refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
    rw [IsUnit.unit_spec, valR_diagFn q q' hg hu hu' σ (hd σ) i]
  · refine Units.ext (fn_ext Z fun k _ x h ho => ?_)
    obtain ⟨u, hu⟩ := q.exists_frameAt (le_preimage_mono x inf_le_left h) ho
    obtain ⟨u', hu'⟩ := q'.exists_frameAt (le_preimage_mono x inf_le_right h) ho
    choose d hd using fun σ => exists_diagAt_of_flagAt hty hu.2.1 hu'.2.1 σ
    rw [hb k x u u' d hu hu' hd, valR_prod_zpow x h]
    refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
    rw [IsUnit.unit_spec, valR_diagFn q q' hg hu hu' σ (hd σ) i]
end GlobalTheory.LocM.LatChart
