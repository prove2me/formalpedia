-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.quadric_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:28.704578+00:00
-- url     : https://prove2.me/submissions/1680994c-9097-40f3-9570-3397d136ff32

import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Theorems.hex_6e.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_card
import Theorems.hex_69.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_pointValue
import Theorems.hex_5a.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_one_nmem
import Theorems.hex_ce.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_ratSec_X
import Theorems.hex_98.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_X_mem
import Theorems.hex_6b.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_X_nmem
import Theorems.hex_34.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_empty
import Theorems.hex_f9.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_insert
import Theorems.hex_33.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_projVar
import Theorems.hex_cb.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_relevant
import Theorems.hex_44.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_singleton
import Theorems.hex_70.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_cycEval_single
import Theorems.hex_04.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_irrel
import Theorems.hex_80.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_one
import Theorems.hex_41.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_prime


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
theorem _root_.solution (F : Type*) [Field F] : QuadricStatement F := by
  intro I hI
  let σ := Σ _ : Fin 2, Fin 2
  have e : ∀ a b : Fin 2 → ℤ, (![a, b] : Fin 2 → Fin 2 → ℤ) =
      Fin.snoc (α := fun _ => Fin 2 → ℤ) ![a] b := by
    intro a b; funext j; fin_cases j <;> rfl
  have e1 : ∀ a : Fin 2 → ℤ, (![a] : Fin 1 → Fin 2 → ℤ) =
      Fin.snoc (α := fun _ => Fin 2 → ℤ) Fin.elim0 a := by
    intro a; funext j; fin_cases j; rfl
  have hP : IsProjVarF (⊥ : Ideal (MRingOver F fun _ : Fin 2 => Fin 2)) 2 := by
    rw [← inhV_empty]
    exact inhV_projVar _ 2 (by decide) (by rw [inh_card]; decide)
  have hW : ∀ p : σ, p.2 = 0 → IsProjVarF (inhV F ({p} : Finset σ)) 1 := by
    intro p hp
    refine inhV_projVar _ 1 ?_ (by rw [inh_card]; simp)
    intro k; refine ⟨1, ?_⟩
    rw [Finset.mem_singleton]; intro h; rw [← h] at hp; simp at hp
  have hbot : ∀ p : σ, (⊥ : Ideal (MRingOver F fun _ : Fin 2 => Fin 2)) ⊔ Ideal.span {X p} =
      inhV F ({p} : Finset σ) := fun p => by rw [bot_sup_eq, inhV_singleton]
  have hsec : ∀ (S : Finset σ) (p : σ), p ∉ S →
      IsRatSection (inhV F S) (Pi.single p.1 1) (X p) 1 :=
    fun S p hp => inh_ratSec_X _ p (inhV_X_nmem F S hp) (inh_one_nmem S)
  constructor
  ·
    have hpt : I (inhV F ({⟨0, 0⟩, ⟨1, 0⟩} : Finset σ)) 0 Fin.elim0 = 1 :=
      inh_pointValue hI _ (fun _ => 1)
        (inhV_projVar _ 0 (by decide) (by rw [inh_card]; decide)) (by decide) (by decide) _
    have hline : I (inhV F ({⟨1, 0⟩} : Finset σ)) 1 ![Pi.single 0 1] = 1 := by
      rw [e1, hI.2 _ 0 Fin.elim0 _ (X ⟨0, 0⟩) 1 (hW ⟨1, 0⟩ rfl) (hsec _ ⟨0, 0⟩ (by decide)), ratDiv,
        inh_divCycle_prime _ _ (inhV F ({⟨0, 0⟩, ⟨1, 0⟩} : Finset σ)) (inhV_insert F _ _)
          (inhV_relevant _ (by decide)), inh_divCycle_one]
      simp only [Finsupp.mapRange_zero, Finsupp.mapRange_single, sub_zero, Nat.cast_one]
      rw [inh_cycEval_single, hpt, one_mul]
    rw [e, hI.2 ⊥ 1 _ _ (X ⟨1, 0⟩) 1 hP (by rw [← inhV_empty]; exact hsec ∅ ⟨1, 0⟩ (by decide)),
      ratDiv, inh_divCycle_prime _ _ _ (hbot _) (inhV_relevant _ (by decide)), inh_divCycle_one]
    simp only [Finsupp.mapRange_zero, Finsupp.mapRange_single, sub_zero, Nat.cast_one]
    rw [inh_cycEval_single, hline, one_mul]
  ·

    have hline : I (inhV F ({⟨0, 0⟩} : Finset σ)) 1 ![Pi.single 0 1] = 0 := by
      have hirr : ¬ IsRelevant (inhV F ({⟨0, 1⟩, ⟨0, 0⟩} : Finset σ)) := by
        intro h
        obtain ⟨i, hi⟩ := h 0
        exact hi (inhV_X_mem F _ (by fin_cases i <;> decide))
      rw [e1, hI.2 _ 0 Fin.elim0 _ (X ⟨0, 1⟩) 1 (hW ⟨0, 0⟩ rfl) (hsec _ ⟨0, 1⟩ (by decide)), ratDiv,
        inh_divCycle_irrel _ _ _ (inhV_insert F _ _) hirr, inh_divCycle_one]
      simp [cycEval]
    rw [e, hI.2 ⊥ 1 _ _ (X ⟨0, 0⟩) 1 hP (by rw [← inhV_empty]; exact hsec ∅ ⟨0, 0⟩ (by decide)),
      ratDiv, inh_divCycle_prime _ _ _ (hbot _) (inhV_relevant _ (by decide)), inh_divCycle_one]
    simp only [Finsupp.mapRange_zero, Finsupp.mapRange_single, sub_zero, Nat.cast_one]
    rw [inh_cycEval_single, hline, mul_zero]
end ReciprocityTheory.ChartRestriction.G.AI.I1
