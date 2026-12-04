-- Prove2me | solution 1 for PositivityTheory.Sph.M2.Chart.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:58.960862+00:00
-- url     : https://prove2.me/submissions/e26db67b-e8ec-4108-9513-893286e8a8d8

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff
import Theorems.hex_ea.hex_af.Thm_PositivityTheory_Sph_M2_Chart_exists_compl
import Theorems.hex_1d.hex_37.Thm_PositivityTheory_Sph_M2_Chart_exists_leftInv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e9.hex_0d.Thm_GlobalTheory_CompanionTheory_VacLoc_BigCellLocal_Iso_isUnit_det
import Theorems.hex_5d.hex_4b.Thm_GlobalTheory_CompanionTheory_VacLoc_BigCellLocal_Iso_mul
import Theorems.hex_f8.hex_9b.Thm_GlobalTheory_CompanionTheory_VacLoc_BigCellLocal_Wm_det
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_af.hex_bc.Thm_PositivityTheory_ThKH_Iwas_InD_mul
import Theorems.hex_0c.hex_a5.Thm_PositivityTheory_ThKH_Iwas_exists_reduce
import Theorems.hex_55.hex_9c.Thm_PositivityTheory_ThKH_Iwas_inv_apply_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.Chart
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal PositivityTheory.ThKH.Iwas
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}
namespace PositivityTheory.Sph.M2.Chart
theorem _root_.solution {ϖ : L} {q : ℕ} (hU : IsUnramInv ϖ c q) {Y : Matrix (Fin m ⊕ Fin m) (Fin m) L}
    (hf : ∀ z, Y *ᵥ z = 0 → z = 0) (hY : Yᵀ * Wm L (Fin m) * Y.map c = 0) :
    ∃ k k' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) L, k * k' = 1 ∧ Iso c (Wm L (Fin m)) (Wm L (Fin m)) k ∧
      (∀ i j, Valued.v (k i j) ≤ 1) ∧ (∀ i j, Valued.v (k' i j) ≤ 1) ∧
      ∃ T : Matrix (Fin m) (Fin m) L, IsUnit T.det ∧ k * Y = fromRows T (0 : Matrix (Fin m) (Fin m) L) := by
  obtain ⟨hc, hv, -, -, ⟨x, hx, hx1⟩, -, -⟩ := hU
  have hx0 : c x - x ≠ 0 := by
    intro h; rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hw : c x * (c x - x)⁻¹ + c (c x * (c x - x)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_sub, hc, ← neg_sub (c x) x, inv_neg]
    field_simp
    ring
  obtain ⟨R, hR⟩ := exists_leftInv hf
  obtain ⟨X, hX⟩ := exists_compl hc hw hR hY
  obtain ⟨k, hk, hki, h0⟩ := exists_reduce hc hv _ hX
  have hku := Matrix.mul_nonsing_inv _ (hk.isUnit_det Wm_det)
  have h21 : (k * fromCols Y X).toBlocks₂₁ = 0 := Matrix.ext h0
  refine ⟨k, k⁻¹, hku, hk, hki, fun i j => ?_, (k * fromCols Y X).toBlocks₁₁, ?_, ?_⟩
  · rw [inv_apply_of_iso hc hk hku, hv]; exact hki _ _
  · have := (hk.mul hX).isUnit_det Wm_det
    rw [← fromBlocks_toBlocks (k * fromCols Y X), h21, det_fromBlocks_zero₂₁] at this
    exact isUnit_of_mul_isUnit_left this
  · ext (i | i) j
    · rfl
    · exact h0 i j
end PositivityTheory.Sph.M2.Chart
