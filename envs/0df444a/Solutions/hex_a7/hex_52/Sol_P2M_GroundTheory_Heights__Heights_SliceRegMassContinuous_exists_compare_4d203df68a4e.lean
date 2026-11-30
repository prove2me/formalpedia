-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_exists_compare_4d203df68a4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:28.741986+00:00
-- url     : https://prove2.me/submissions/290ee625-4763-4184-b6cf-244d4518d456

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
import Theorems.hex_51.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_smul_22dc80d5bac7
import Theorems.hex_b8.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_contDiffOn_fsSq_756c6d21a5cc
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.SliceRegMassContinuous
theorem _root_.solution (hC : SheetFormCompare.Statement) (h : HermNorm n) (u : Fin n → ℂ) (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : (Fin (D + 1) → ℂ) → Fin n → ℂ) (U : Set (Fin (D + 1) → ℂ)) (y : Fin (D + 1) → ℂ),
      IsOpen U → y ∈ U → DifferentiableOn ℂ s U → s y ≠ 0 →
        |ReciprocityTheory.AnForm.maDens (Fin.cons (fsSq h u ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
            K * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ∧
          |ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => fsSq h u (s z) ^ 2 / 2)
              fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
            K * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| := by
  have key : ∀ q : (Fin n → ℂ) → ℝ, (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → q (t • x) = q x) →
      ContDiffOn ℝ ∞ q {x | x ≠ 0} → ∃ K : ℝ, ∀ (s : (Fin (D + 1) → ℂ) → Fin n → ℂ) (U : Set (Fin (D + 1) → ℂ))
        (y : Fin (D + 1) → ℂ), IsOpen U → y ∈ U → DifferentiableOn ℂ s U → s y ≠ 0 →
        |ReciprocityTheory.AnForm.maDens (Fin.cons (q ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| ≤
          |K| * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| := by
    intro q hq0 hqc
    obtain ⟨K, hK⟩ := hC n (D + 1) h (Fin.cons 0 fun _ => 1) (Fin.cons q fun _ _ => 0)
      (fun k t x ht => by refine Fin.cases ?_ (fun i => ?_) k; exacts [hq0 t x ht, rfl])
      (fun k => by refine Fin.cases ?_ (fun i => ?_) k; exacts [hqc, contDiffOn_const])
    refine ⟨K, fun s U y hU hyU hs hs0 => ?_⟩
    have hfam : (fun k => (fun x => (Fin.cons 0 fun _ => 1 : Fin (D + 1) → ℝ) k * Real.log (h.dualNorm x) +
        (Fin.cons q fun _ _ => 0 : Fin (D + 1) → (Fin n → ℂ) → ℝ) k x) ∘ s) =
        Fin.cons (q ∘ s) fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s := by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k <;> funext z <;> simp
    have := hK s U y hU hyU hs hs0
    rw [hfam] at this
    exact this.trans ((le_abs_self _).trans (abs_mul _ _).le)
  obtain ⟨K₁, hK₁⟩ := key (fsSq h u) (fsSq_smul h u) (contDiffOn_fsSq h u)
  obtain ⟨K₂, hK₂⟩ := key (fun x => fsSq h u x ^ 2 / 2) (fun t x ht => by simp only [fsSq_smul h u t x ht])
    (((contDiffOn_fsSq h u).pow 2).div_const 2)
  refine ⟨max |K₁| |K₂|, (abs_nonneg _).trans (le_max_left _ _), fun s U y hU hyU hs hs0 => ⟨?_, ?_⟩⟩
  · exact (hK₁ s U y hU hyU hs hs0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact (hK₂ s U y hU hyU hs hs0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
end GroundTheory.Heights₂.Heights.SliceRegMassContinuous
