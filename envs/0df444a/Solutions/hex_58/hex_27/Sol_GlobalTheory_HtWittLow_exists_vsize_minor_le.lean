-- Prove2me | solution 1 for GlobalTheory.HtWittLow.exists_vsize_minor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:40:38.641438+00:00
-- url     : https://prove2.me/submissions/4e34a17a-81f3-401a-b209-ff49a4f2abac

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_51.hex_a5.Thm_GlobalTheory_HtWittLow_prod_bound
import Theorems.hex_94.hex_da.Thm_GlobalTheory_HtWittLow_vInf_le_iff
import Theorems.hex_6b.hex_7d.Thm_GlobalTheory_HtWittLow_vFin_le_iff
import Theorems.hex_a2.hex_13.Thm_GlobalTheory_HtWittLow_eventually_nFin_le_one
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_HtWittLow_nInf_minor_le
import Theorems.hex_c3.hex_96.Thm_GlobalTheory_HtWittLow_nFin_minor_le
import Theorems.hex_10.hex_9f.Thm_GlobalTheory_HtWittLow_eventually_nFin_eq_one
import Theorems.hex_1b.hex_f8.Thm_GlobalTheory_HtWittLow_vFin_const
import Theorems.hex_4b.hex_61.Thm_GlobalTheory_HtWittLow_exists_local_bounds
import Theorems.hex_47.hex_ad.Thm_CompanionTheory_D_gk_RF_Covers_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_b4.hex_44.Thm_PIW_AdelClassFin_FinCl_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.UG IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.AdelicU GlobalTheory.HtOrth Filter
open scoped TensorProduct NNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m k ρ : ℕ} (g : GL (Fin m) (AE D)) (e : Mx D m ρ) (i₀ : Mx D m k) (x : Fin k → AE D) (r : Fin ρ ⊕ Unit → Fin m)
namespace GlobalTheory.HtWittLow
theorem _root_.solution : ∃ C : ℝ, ∀ (g : GL (Fin m) (AE D)) (x : Fin k → AE D) (r : Fin ρ ⊕ Unit → Fin m) (z : AE D),
    IsUnit z → z = ((g.1 ⬝ fromCols e (replicateCol Unit (i₀ *ᵥ x))).submatrix r id).det → ∀ l : ℕ, 0 < l →
      vsize (fun _ : Fin l => z) ≤ C * (heightGL D.host.F g : ℝ) ^ (ρ + 1) * vsize x := by
  obtain ⟨KI, KF, hI, hF, hK⟩ := exists_local_bounds fun p : Fin m × (Fin ρ ⊕ Fin k) => fromCols e i₀ p.1 p.2
  refine ⟨((∏ w, cst Nat.cast m k ρ (KI w)) * ∏ᶠ v, KF v ^ (ρ + 1) : ℝ≥0), fun g x r z hz e1 l hl => ?_⟩
  unfold vsize heightGL
  rw [← NNReal.coe_pow, ← NNReal.coe_mul, ← NNReal.coe_mul, NNReal.coe_le_coe]
  refine prod_bound (ρ + 1) (fun w => vInf_le_iff.2 fun _ => ?_) (fun v => ?_) hK (finite_mulSupport_htFin D.host.F g)
    ((eventually_nFin_eq_one hz).mono fun v hv => (vFin_const v hl z).trans hv)
    ((eventually_all.2 fun i => eventually_nFin_le_one (x i)).mono fun v hv => vFin_le_iff.2 hv)
  · exact (congrArg (nInf w) e1).trans_le
      (nInf_minor_le g e i₀ x r w (fun i j => hI w (i, .inl j)) fun i j => hI w (i, .inr j))
  · exact ((vFin_const v hl z).trans (congrArg (nFin v) e1)).trans_le
      (nFin_minor_le g e i₀ x r v (fun i j => hF v (i, .inl j)) fun i j => hF v (i, .inr j))
end GlobalTheory.HtWittLow
