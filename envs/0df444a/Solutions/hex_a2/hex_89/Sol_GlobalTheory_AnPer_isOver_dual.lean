-- Prove2me | solution 1 for GlobalTheory.AnPer.isOver_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:07.223604+00:00
-- url     : https://prove2.me/submissions/d9b70bbd-5913-4476-bbba-25a6f5b8fb14

import Mathlib
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace CategoryTheory AlgebraicGeometry GlobalTheory.CatCoh GlobalTheory.Cris TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.AnPer
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
namespace GlobalTheory.AnPer
theorem _root_.solution (v z : I → ℂ) (hz : z ∈ F.V) {X : Scheme.{0}} (s : X ⟶ Sp ℂ) :
    IsOver (F := F) (jetAt v z hz) (Ideal.span {DualNumber.eps}) s (algebraMap ℂ (Hol F.V))
      (Ideal.span {DualNumber.eps}) (s ≫ spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
      (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (RingHom.id (DualNumber ℂ)) where
  w := rfl
  mem _ h := h
  red d := by
    refine Ideal.mem_span_singleton'.2 ⟨TrivSqZeroExt.inl d.snd, ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [jetAt]
end GlobalTheory.AnPer
