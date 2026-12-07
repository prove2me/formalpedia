-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.First.exp_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:56:43.193379+00:00
-- url     : https://prove2.me/submissions/d64507dd-74ef-4c3a-975f-3be2489e96f1

import Mathlib
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_74.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropicStatement
import Definitions.hex_6e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundCompactStatement
import Definitions.hex_ba.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryPointsHeightBoundFiniteStatement
import Definitions.hex_73.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusSiegelHeightLowerBoundStatement
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryHeightBound
import Theorems.hex_2d.hex_d8.Thm_GlobalTheory_CompanionTheory_RedCov_First_first_witt_vector_ne_zero
import Theorems.hex_32.hex_9c.Thm_GlobalTheory_CompanionTheory_RedCov_First_first_witt_vector_isotropic
import Theorems.hex_80.hex_e1.Thm_GlobalTheory_CompanionTheory_RedCov_First_exists_isotropic_le
import Theorems.hex_c4.hex_dd.Thm_GlobalTheory_CompanionTheory_RedCov_First_exp_neg_le_rpow
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_82.hex_68.Thm_GlobalTheory_CompanionTheory_RedCov_Bridge_exists_hgt_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_3e.hex_cc.Thm_GlobalTheory_T_small_height_vector_isotropic
import Theorems.hex_4c.hex_22.Thm_GlobalTheory_T_torus_siegel_height_lower_bound
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_T_unitary_points_height_bound_compact
import Theorems.hex_6c.hex_6a.Thm_GlobalTheory_T_unitary_points_height_bound_finite
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
open GlobalTheory.CompanionTheory.RedCov.First
namespace GlobalTheory.CompanionTheory.RedCov.First
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (hJ : IsHermND σ J) (r : ℕ)
    (X Y : Matrix (Fin n) (Fin (r + 1)) E) (hW : IsWittFrame σ J X Y) (a) (ha : IsTorus σ J X Y a)
    (Ω C : Set (GAd σ J)) (hΩ : IsCompact Ω) (hΩP : Ω ⊆ minParOne σ J X) (hC : IsCompact C) :
    ∃ M : ℝ, 0 < M ∧ ∀ ω ∈ Ω, ∀ s : Fin (r + 1) → ℝ, ∀ κ ∈ C, ∀ e : E, e ≠ 0 →
      NearMin σ J (ω * a s * κ) (e • Xᵀ 0) → Real.exp (- s 0) ≤ M := by
  haveI : Algebra.IsQuadraticExtension F E := ⟨h.2.2.1⟩
  obtain ⟨C₁, hC₁, hu⟩ := exists_isotropic_le (GlobalTheory.T.small_height_vector_isotropic F E σ h n J hJ) ((GlobalTheory.T.unitary_points_height_bound_finite GlobalTheory.T.unitary_points_height_bound_compact) F E σ h n J hJ)
    (fun hC _ hv => GlobalTheory.CompanionTheory.RedCov.Bridge.exists_hgt_le σ J hC hv) (first_witt_vector_ne_zero hW) (first_witt_vector_isotropic hW)
  obtain ⟨P, hP, hlow⟩ := GlobalTheory.T.torus_siegel_height_lower_bound F E σ h n J hJ r X Y hW a ha Ω C hΩ
    (hΩP.trans minParOne_subset) hC
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  refine ⟨(2 * P * C₁) ^ (1 / (Module.finrank ℚ F : ℝ)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro ω hω s κ hκ e he hN
  obtain ⟨u, hu0, hui, hule⟩ := hu (ω * a s * κ)
  refine exp_neg_le_rpow hd ((hlow ω hω s κ hκ e he).trans ?_)
  calc P * hgt σ J (ω * a s * κ) (e • Xᵀ 0) ≤ P * (2 * hgt σ J (ω * a s * κ) u) :=
        mul_le_mul_of_nonneg_left (hN.2.2 u hu0 hui) hP.le
    _ ≤ P * (2 * C₁) := by gcongr
    _ = 2 * P * C₁ := by ring
end GlobalTheory.CompanionTheory.RedCov.First
