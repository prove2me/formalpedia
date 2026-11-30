-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceFormMass_proof_ca028ebcf59b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:59.508335+00:00
-- url     : https://prove2.me/submissions/15c93005-d6d8-441a-8754-57da82e07d3e

import Mathlib
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_2c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormMass
import Theorems.hex_fa.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SliceFormMass_exists_bound_284c38288ac9
import Theorems.hex_86.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_SliceFormMass_measurable_of_continuousOn_ne_zero_e08ad5a598d0
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_92.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_le_mul_0df1d0f6a4b5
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
namespace GroundTheory.Heights₂.Heights
namespace SliceFormMass
theorem _root_.solution (hI : SliceIdeal.Statement) (hM : SliceMassFinite.Statement)
    (hC : SheetFormCompare.Statement) : SliceFormMass.Statement := by
  intro n e h W F ℓ A f c ψ hW hF hℓ hA hf0 hfc hψ0 hψc
  obtain ⟨hprime, hdim, -⟩ := hI n (e + 1) W F ℓ hW hF hℓ
  have hmem : linForm ℓ - 1 ∈ W ⊔ Ideal.span {linForm ℓ - 1} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hint := hM n (e + 1) h _ ℓ A hprime hmem hdim hA
  obtain ⟨M, hMf⟩ := SliceFormMass.exists_bound f hf0 hfc
  obtain ⟨C, hCs⟩ := hC n (e + 1) h c ψ hψ0 hψc
  have hmeas : Measurable (chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A f
      (fun k x => c k * Real.log (h.dualNorm x) + ψ k x)) :=
    SheetSumMeasurable.measurable_sheetSum hA (fun a b => |a * b|)
      (continuous_abs.comp (continuous_fst.mul continuous_snd)).measurable
      (SliceFormMass.measurable_of_continuousOn_ne_zero hfc) _
  refine (hint.const_mul (M * |C|)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hnn : 0 ≤ chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A f
      (fun k x => c k * Real.log (h.dualNorm x) + ψ k x) y :=
    finsum_nonneg fun x => finsum_nonneg fun _ => by split_ifs <;> positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine sheetSum_le_mul (IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA y) (M * |C|) _ _ fun x hx s hs => ?_
  obtain ⟨hxZ, hxy⟩ := hx
  obtain ⟨U, hU, hyU, hsd, hsx, -, -⟩ := hs
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hxZ _ hmem
    simp [linForm] at this
  have hbd := hCs s U (A *ᵥ x) hU hyU hsd (by rw [hsx]; exact hx0)
  rw [show A *ᵥ x = y from hxy] at hbd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMf x hx0)
  rw [one_mul, abs_mul]
  calc |f x| * |ReciprocityTheory.AnForm.maDens
        (fun k => (fun x => c k * Real.log (h.dualNorm x) + ψ k x) ∘ s) y|
      ≤ M * (|C| * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y|) :=
        mul_le_mul (hMf x hx0) (hbd.trans ((le_abs_self _).trans (abs_mul _ _).le))
          (abs_nonneg _) hM0
    _ = M * |C| * |ReciprocityTheory.AnForm.maDens (fun _ => (fun x => Real.log (h.dualNorm x)) ∘ s) y| := by
        ring
end SliceFormMass
end GroundTheory.Heights₂.Heights
