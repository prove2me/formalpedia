-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FormIntSlice_proof_a23cedcd45b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:43.697481+00:00
-- url     : https://prove2.me/submissions/0e5d9ba3-f17f-4a98-9a05-129c6288b706

import Mathlib
import Definitions.hex_8d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFormIntSlice
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_4f.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarIntChartChange
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_b4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPointLine
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_b5.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSlice
import Theorems.hex_88.hex_61.Thm_P2M_GroundTheory_Heights__Heights_differentiable_linEval_1dcd8c996699
import Theorems.hex_a5.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_slice_132f34f577c8
import Theorems.hex_ba.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_slice_rescale_e79a02df1e0e
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9e.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_dualNorm_pos_3da77c812dcb
import Theorems.hex_a6.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_dualNorm_smul_947f2ff938a9
import Theorems.hex_51.hex_23.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_slice_70443648dabb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights
namespace FormIntSlice
theorem _root_.solution (hI : SliceIdeal.Statement) (hM : SliceFormMass.Statement)
    (hCC : VarIntChartChange.Statement) : FormIntSlice.Statement := by
  intro n e h W F ℓ a b hW hF hℓ ha hac hb hbs
  have hex : ∃ ℓ : Fin n → ℂ, linForm ℓ ∉ W := ⟨ℓ, hℓ⟩
  rw [formInt, dif_pos hex]
  set ℓ₁ := hex.choose
  have hℓ₁ : linForm ℓ₁ ∉ W := hex.choose_spec
  obtain ⟨hP₁, hD₁, hN₁⟩ := hI n (e + 1) W F ℓ₁ hW hF hℓ₁
  obtain ⟨hP, hD, hN⟩ := hI n (e + 1) W F ℓ hW hF hℓ
  set φ : Fin (e + 1) → (Fin n → ℂ) → ℝ := vecCons b fun _ x => Real.log (h.dualNorm x)
  have hsm : ∀ m : Fin n → ℂ, ∀ k, SmoothNear (zeroSet (W ⊔ Ideal.span {linForm m - 1})) (φ k) := by
    intro m k
    refine Fin.cases ?_ (fun _ => smoothNear_log_dualNorm_slice h W m) k
    exact ⟨{x | x ≠ 0}, isOpen_ne, fun x hx => ne_zero_of_mem_slice hx, hbs⟩
  have hopen : ∀ m : Fin n → ℂ, IsOpen {x : Fin n → ℂ | linEval m x ≠ 0} :=
    fun m => isOpen_ne_fun (differentiable_linEval m).continuous continuous_const
  have hmeas : Measurable a := by
    have hs : ({0}ᶜ : Set (Fin n → ℂ)) = {x | x ≠ 0} := by ext; simp
    exact measurable_of_continuousOn_compl_singleton 0 (hs ▸ hac)
  refine hCC n (e + 1) _ _ ℓ ℓ₁ {x | linEval ℓ x ≠ 0} {x | linEval ℓ₁ x ≠ 0}
    (fun x => (linEval ℓ₁ x)⁻¹ • x) (fun x => (linEval ℓ x)⁻¹ • x) a a φ φ
    (vecCons 0 fun _ => 1) (fun _ => linEval ℓ₁) hP₁ hD₁ hP hD (hN₁ ℓ hℓ) (hN ℓ₁ hℓ₁) (hopen ℓ) (hopen ℓ₁)
    (fun x hx => hx.2) (fun x hx => hx.2)
    (((differentiable_linEval ℓ₁).differentiableOn.inv fun x hx => hx).smul differentiableOn_id)
    (((differentiable_linEval ℓ).differentiableOn.inv fun x hx => hx).smul differentiableOn_id)
    (fun x hx => (slice_rescale hW.isHomog ℓ₁ ℓ x hx).1) (fun x hx => (slice_rescale hW.isHomog ℓ ℓ₁ x hx).1)
    (fun x hx => (slice_rescale hW.isHomog ℓ₁ ℓ x hx).2) (fun x hx => (slice_rescale hW.isHomog ℓ ℓ₁ x hx).2)
    hmeas hmeas (fun x hx => (ha _ x (inv_ne_zero hx.2)).symm) (hsm ℓ₁) (hsm ℓ)
    (fun _ => (differentiable_linEval ℓ₁).differentiableOn) (fun _ x hx => hx) ?_ ?_
  · intro k x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (by simp [linEval])
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [φ, hb _ x (inv_ne_zero hx)]
    · simp only [φ, Matrix.cons_val_succ, one_mul]
      rw [HermNorm.dualNorm_smul, Real.log_mul (by simpa using hx) (HermNorm.dualNorm_pos h hx0).ne',
        norm_inv, Real.log_inv]
      ring
  · intro A hA
    have hφ : φ = fun k x => (vecCons 0 fun _ => 1 : Fin (e + 1) → ℝ) k * Real.log (h.dualNorm x) +
        (vecCons b fun _ _ => 0 : Fin (e + 1) → (Fin n → ℂ) → ℝ) k x := by
      funext k x
      refine Fin.cases ?_ (fun i => ?_) k <;> simp [φ]
    rw [hφ]
    refine hM n e h W F ℓ₁ A a _ _ hW hF hℓ₁ hA ha hac (fun k => ?_) (fun k => ?_)
    · exact Fin.cases (fun t x ht => hb t x ht) (fun _ _ _ _ => rfl) k
    · exact Fin.cases hbs (fun _ => contDiffOn_const) k
end FormIntSlice
end GroundTheory.Heights₂.Heights
