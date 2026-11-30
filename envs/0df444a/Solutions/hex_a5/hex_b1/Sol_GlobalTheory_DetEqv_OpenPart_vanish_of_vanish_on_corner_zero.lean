-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.vanish_of_vanish_on_corner_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:23:08.545348+00:00
-- url     : https://prove2.me/submissions/455c137e-a5bf-430b-bed4-68b8e237e799

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Theorems.hex_05.hex_14.Thm_GlobalTheory_DetEqv_OpenPart_extZero_apply
import Theorems.hex_5b.hex_74.Thm_GlobalTheory_DetEqv_OpenPart_extZero_apply_off
import Theorems.hex_55.hex_8d.Thm_GlobalTheory_DetEqv_OpenPart_exists_extZero
import Theorems.hex_97.hex_10.Thm_GlobalTheory_DetEqv_OpenPart_nonarchimedean_local_field_t2Space
import Theorems.hex_31.hex_26.Thm_GlobalTheory_DetEqv_OpenPart_descent
import Theorems.hex_52.hex_3e.Thm_GlobalTheory_DetEqv_OpenPart_det_blockMat
import Theorems.hex_fb.hex_ab.Thm_GlobalTheory_DetEqv_OpenPart_mul_blockMat_zero
import Theorems.hex_60.hex_60.Thm_GlobalTheory_DetEqv_OpenPart_chartMat_mul_blockMat
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
namespace GlobalTheory.DetEqv.OpenPart
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), GlobalTheory.DetEqv.VanishAt k n → ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ), n < m →
    ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) → ∀ L : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin (m + 1)) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k)),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k),
          (Φ' : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X) =
            (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X * (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      ∀ Φ : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k), X 0 0 = 0 → (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X) = 0) →
        L Φ = 0 := by
  intro k _ _ _ _ n hV Y _ m hnm μ hμ L hL Φ hΦ
  haveI := nonarchimedean_local_field_t2Space k
  have hπ : Continuous fun x : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k => x.2 0 0 := by fun_prop
  have hU : IsOpen {x : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k | x.2 0 0 ≠ 0} :=
    isOpen_ne_fun hπ continuous_const
  have hι : IsOpenEmbedding (Subtype.val ∘ chart k n m Y) :=
    hU.isOpenEmbedding_subtypeVal.comp (chart k n m Y).isOpenEmbedding
  have hr : ∀ x, x ∈ range (Subtype.val ∘ chart k n m Y) ↔ x.2 0 0 ≠ 0 := by
    intro x
    rw [(chart k n m Y).surjective.range_comp, Subtype.range_coe]
    rfl
  have h0 : L ∘ₗ extZero hι hπ 0 hr = 0 := by
    refine descent hV hnm μ hμ _ fun c g F F' hF => ?_
    have hd : (blockMat c (g : Matrix (Fin m) (Fin m) k)).det ≠ 0 := by
      rw [det_blockMat]
      exact (GeneralLinearGroup.det g).ne_zero
    have e : GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero _ hd) = GeneralLinearGroup.det g := by
      ext
      exact det_blockMat _ _
    rw [← e]
    refine hL _ _ _ fun y X => ?_
    show _ = (extZero hι hπ 0 hr F : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) (y, X * blockMat c g)
    by_cases hX : X 0 0 = 0
    · rw [extZero_apply_off _ _ _ _ _ (y, X) hX,
        extZero_apply_off _ _ _ _ _ (y, X * blockMat c g) ((mul_blockMat_zero X _ _).trans hX)]
    · obtain ⟨⟨u, ⟨y', s, a⟩, R⟩, hw⟩ := (hr (y, X)).2 hX
      have h1 : y' = y := congrArg Prod.fst hw
      have h2 : chartMat u s.1 a R = X := congrArg Prod.snd hw
      have h3 : (y, X * blockMat c (g : Matrix (Fin m) (Fin m) k)) = (Subtype.val ∘ chart k n m Y)
          (c + u ᵥ* (g : Matrix (Fin m) (Fin m) k), (y', s, a), R * (g : Matrix (Fin m) (Fin m) k)) := by
        rw [← h1, ← h2, chartMat_mul_blockMat]
        rfl
      rw [h3, ← hw, extZero_apply, extZero_apply, hF]
  obtain ⟨F, rfl⟩ := exists_extZero hι hπ 0 hr Φ fun x hx => hΦ x.1 x.2 hx
  exact LinearMap.congr_fun h0 F
end GlobalTheory.DetEqv.OpenPart
