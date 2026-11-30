-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Slice.slice_measure_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:25.116475+00:00
-- url     : https://prove2.me/submissions/d0396d31-1192-4ed6-b5ea-3d7c842eb66a

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradical
import Theorems.hex_21.hex_cc.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_continuous_dg
import Theorems.hex_ab.hex_f7.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_dg_one_add_mul
import Theorems.hex_4a.hex_cc.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_dg_mul_one_add
import Theorems.hex_c0.hex_d5.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_isCompact_units
import Theorems.hex_a0.hex_14.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_conj_uOf_val
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_92.hex_d6.Thm_GlobalTheory_CompanionTheory_LocVan_isClosed_twCent
import Theorems.hex_c7.hex_90.Thm_GlobalTheory_CompanionTheory_LocVan_uOf_ninv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Slice
namespace GlobalTheory.CompanionTheory.LocVan.Slice
theorem _root_.solution : ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)] (d : GL (Fin n) ℂ)
  (μd : Measure (twCent (thC n) d)) [μd.IsHaarMeasure] (W₁ W₂ : Submodule ℂ (Fin n → ℂ))
  (P : GL (Fin n) ℂ), W₁ ≤ W₂ →
  (∀ t ∈ twCent (thC n) d, ∃ a : Fin n → ℂ, (P⁻¹ * t * P).val = Matrix.diagonal a) →
  (∀ X ∈ nilrad W₁ W₂, ∀ i, ((P⁻¹ : GL (Fin n) ℂ).val * X * P.val) i i = 0) →
  ∀ C : Set (GL (Fin n) ℂ), IsCompact C → ∀ g : GL (Fin n) ℂ,
    μd {t : twCent (thC n) d | (t : GL (Fin n) ℂ) * g ∈ nSet W₁ W₂ C} ≠ ⊤ := by
  intro n _ _ d μd _ W₁ W₂ P hW hdiag hzero C hC g
  let D₁ : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun c => dg (P⁻¹ * (c * g⁻¹) * P).val
  let D₂ : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun c => dg (P⁻¹ * (g * c⁻¹) * P).val
  have hD₁ : Continuous D₁ := continuous_dg.comp
    (Units.continuous_val.comp ((continuous_const.mul (continuous_id.mul continuous_const)).mul
      continuous_const))
  have hD₂ : Continuous D₂ := continuous_dg.comp
    (Units.continuous_val.comp ((continuous_const.mul (continuous_const.mul continuous_inv)).mul
      continuous_const))
  have hK := isCompact_units (hC.image hD₁) (hC.image hD₂)
  have hK' := hK.image (f := fun u : GL (Fin n) ℂ => P * u * P⁻¹)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hKT := (isClosed_twCent d).isClosedEmbedding_subtypeVal.isCompact_preimage hK'
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) hKT.measure_lt_top)
  rintro ⟨t, ht⟩ ⟨X, c, hc, hX⟩
  change uOf X * c = t * g at hX
  obtain ⟨a, ha⟩ := hdiag t ht
  obtain ⟨b, hb⟩ := hdiag t⁻¹ ((twCent (thC n) d).inv_mem ht)
  have hcX : c = (uOf X)⁻¹ * (t * g) := eq_inv_mul_of_mul_eq hX
  have e₁ : P⁻¹ * (c * g⁻¹) * P = (P⁻¹ * uOf (ninv hW X) * P) * (P⁻¹ * t * P) := by
    rw [uOf_ninv, hcX]; group
  have e₂ : P⁻¹ * (g * c⁻¹) * P = (P⁻¹ * t⁻¹ * P) * (P⁻¹ * uOf X * P) := by
    rw [hcX]; group
  have e₃ : (P⁻¹ * t * P)⁻¹ = P⁻¹ * t⁻¹ * P := by group
  refine ⟨P⁻¹ * t * P, ⟨⟨c, hc, ?_⟩, ⟨c, hc, ?_⟩⟩, by group⟩
  · change dg (P⁻¹ * (c * g⁻¹) * P).val = _
    rw [e₁, Units.val_mul, conj_uOf_val, ha]
    exact dg_one_add_mul _ _ (hzero _ (ninv hW X).2)
  · change dg (P⁻¹ * (g * c⁻¹) * P).val = _
    rw [e₂, e₃, Units.val_mul, conj_uOf_val, hb]
    exact dg_mul_one_add _ _ (hzero _ X.2)
end GlobalTheory.CompanionTheory.LocVan.Slice
