-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.lineDeg_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:22.338343+00:00
-- url     : https://prove2.me/submissions/e674d07d-e4b5-481f-a212-211501a62697

import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Theorems.hex_6e.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_card
import Theorems.hex_69.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_pointValue
import Theorems.hex_19.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_single_unit
import Theorems.hex_59.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_lineIsVar_thm
import Theorems.hex_33.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_projVar
import Theorems.hex_cb.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_relevant
import Theorems.hex_44.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_singleton
import Theorems.hex_70.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_cycEval_single
import Theorems.hex_80.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_one
import Theorems.hex_02.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_pow
import Theorems.hex_d2.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_homog_X_pow
import Theorems.hex_89.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_homog_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (F : Type*) [Field F] : LineDegStatement F := by
  intro I hI d
  set p : Σ _ : Unit, Fin 2 := ⟨(), 0⟩
  have hQ : (Ideal.span {X p} : Ideal (MRingOver F fun _ : Unit => Fin 2)).IsPrime := by
    rw [← inhV_singleton]; infer_instance
  have hrel : IsRelevant (Ideal.span {X p} : Ideal (MRingOver F fun _ : Unit => Fin 2)) := by
    rw [← inhV_singleton]; exact inhV_relevant _ (by decide)
  have hpt : I (Ideal.span {X p}) 0 Fin.elim0 = 1 := by
    rw [← inhV_singleton]
    exact inh_pointValue hI {p} (fun _ => 1)
      (inhV_projVar _ 0 (by decide) (by rw [inh_card]; decide)) (by decide) (by decide) _
  have hP1 := lineIsVar_thm F
  have hXm : ∀ m : ℕ, (X p ^ m : MRingOver F fun _ : Unit => Fin 2) ∉ (⊥ : Ideal _) := fun m => by
    rw [Ideal.mem_bot]; exact pow_ne_zero _ (X_ne_zero _)
  have h1 : (1 : MRingOver F fun _ : Unit => Fin 2) ∉ (⊥ : Ideal _) := by
    rw [Ideal.mem_bot]; exact one_ne_zero
  have hhom : ∀ m : ℕ, IsMultiHomog (X p ^ m : MRingOver F fun _ : Unit => Fin 2) (fun _ => m) :=
    fun m => by
      have := inh_homog_X_pow (F := F) p m
      rwa [show p.1 = () from rfl, inh_single_unit] at this
  have e : ∀ A : Unit → ℤ, (![A] : Fin 1 → Unit → ℤ) =
      Fin.snoc (α := fun _ => Unit → ℤ) Fin.elim0 A := by
    intro A; funext j; fin_cases j; rfl
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rw [e, hI.2 ⊥ 0 Fin.elim0 _ (X p ^ m) 1 hP1
      ⟨fun _ => m, 0, hhom m, inh_homog_one, hXm m, h1, fun _ => by simp⟩,
      ratDiv, inh_divCycle_pow (X p) (X_ne_zero _) hrel, inh_divCycle_one]
    simp [inh_cycEval_single, hpt]
  · rw [e, hI.2 ⊥ 0 Fin.elim0 _ 1 (X p ^ m) hP1
      ⟨0, fun _ => m, inh_homog_one, hhom m, h1, hXm m, fun _ => by simp⟩,
      ratDiv, inh_divCycle_pow (X p) (X_ne_zero _) hrel, inh_divCycle_one]
    simp only [Finsupp.mapRange_zero, Finsupp.mapRange_single, zero_sub]
    rw [← Finsupp.single_neg, inh_cycEval_single, hpt, mul_one]
end ReciprocityTheory.ChartRestriction.G.AI.I1
