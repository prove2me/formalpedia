-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.xi_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:55:10.141725+00:00
-- url     : https://prove2.me/submissions/c17d3666-9f52-4ae2-9a2b-2a8218d9eb9e

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Theorems.hex_d9.hex_7a.Thm_PositivityTheory_ThKG_Loc_Bump_dom_int
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution {lift} (hL : IsLift σ B lift) (x : @Measure (idAt E (evI F)) (borel _))
    (hx : @Measure.IsHaarMeasure _ _ _ (borel _) x) (z : ℕ) (hz : 1 ≤ z) : ∃ N : ℕ, @Integrable _ _ _ _ (borel _)
      (fun t : idAt E (evI F) => (∏ w, ‖piInf (B.emb w) (t.1 : AE F E)‖ ^ 2) ^ z / (1 + ‖fun w => piInf (B.emb w) (t.1 : AE F E)‖) ^ N) x := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hz
  obtain ⟨N, hi, hp⟩ := dom_int (ι := InfinitePlace F) z
  obtain ⟨κ, hκ, h⟩ := hL.haar x hx
  letI : MeasurableSpace (idAt E (evI F)) := borel _
  refine ⟨N, ?_⟩
  have h1 := h fun c => (((∏ w, ‖c w‖ ^ 2) ^ (z + 1) / (1 + ‖c‖) ^ N : ℝ) : ℂ)
  have h2 : ∫ c : InfinitePlace F → ℂ, (((∏ w, ‖c w‖ ^ 2) ^ (z + 1) / (1 + ‖c‖) ^ N : ℝ) : ℂ) * ((∏ w, ‖c w‖ ^ 2 : ℝ) : ℂ)⁻¹ =
      ((∫ c : InfinitePlace F → ℂ, (∏ w, ‖c w‖ ^ 2) ^ z / (1 + ‖c‖) ^ N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun w => Measure.ae_eval_ne (fun _ : InfinitePlace F => (volume : Measure ℂ)) w 0] with c hc
    have : (∏ w, ‖c w‖ ^ 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hc w))
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [pow_succ]
    field_simp
  rw [h2, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  exact Integrable.of_integral_ne_zero (by rw [h1]; positivity)
end PositivityTheory.ThKG.Loc.Bump
