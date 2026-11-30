-- Prove2me | solution 1 for GlobalTheory.IntegralJets.pow_le_of_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:45.077711+00:00
-- url     : https://prove2.me/submissions/33d56a75-86ea-4d7f-aad4-7102687bcbf9

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Definitions.hex_80.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LocalResidues
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Theorems.hex_1b.hex_6a.Thm_GlobalTheory_IntegralJets_pow_mono
import Theorems.hex_bd.hex_5a.Thm_GlobalTheory_IntegralJets_pow_le_ideal_pow
import Theorems.hex_e3.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_pow_le_ideal_pow
import Theorems.hex_b3.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_pow_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralJets
variable {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
namespace GlobalTheory.IntegralJets
theorem _root_.solution {V : Submodule F R} (h1 : 1 ≤ V) (aug : R →ₐ[F] F) (D : ℕ)
    (hD : RingHom.ker aug ^ (D + 1) = ⊥) (n : ℕ) : V ^ n ≤ V ^ D := by
  set m := RingHom.ker aug
  set W : Submodule F R := V ⊓ m.restrictScalars F
  have hVW : V ≤ 1 ⊔ W := by
    intro v hv
    have hc : v - algebraMap F R (aug v) ∈ m := by
      show aug _ = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine Submodule.mem_sup.2 ⟨algebraMap F R (aug v), Submodule.algebraMap_mem _, v - algebraMap F R (aug v),
      ⟨V.sub_mem hv (h1 (Submodule.algebraMap_mem _)), hc⟩, add_sub_cancel _ _⟩
  have hWm : W ≤ m.restrictScalars F := inf_le_right
  have key : ∀ n k : ℕ, W ^ k * V ^ n ≤ V ^ D := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [pow_zero, _root_.mul_one]
      rcases le_or_gt k D with hk | hk
      · exact (pow_le_pow_left' (inf_le_left : W ≤ V) k).trans (pow_mono h1 hk)
      · refine (pow_le_ideal_pow hWm k).trans ?_
        intro x hx
        have : x ∈ m ^ (D + 1) := Ideal.pow_le_pow_right hk hx
        rw [hD, Ideal.mem_bot] at this
        rw [this]; exact zero_mem _
    | succ n ih =>
      intro k
      calc W ^ k * V ^ (n + 1) = W ^ k * (V ^ n * V) := by rw [pow_succ]
        _ ≤ W ^ k * (V ^ n * (1 ⊔ W)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hVW)
        _ = W ^ k * V ^ n ⊔ W ^ (k + 1) * V ^ n := by
          rw [Submodule.mul_sup, _root_.mul_one, Submodule.mul_sup, ← _root_.mul_assoc, pow_succ, mul_right_comm (W ^ k) W]
        _ ≤ _ := sup_le (ih k) (ih (k + 1))
  simpa using key n 0
end GlobalTheory.IntegralJets
