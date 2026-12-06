-- Prove2me | solution 1 for GlobalTheory.GenFibreDim.topologicalKrullDim_genericFibre_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:27:37.635481+00:00
-- url     : https://prove2.me/submissions/88cf8c8a-34c6-4442-88ca-5c824be970de

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_c3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreDimensionLe
import Theorems.hex_5f.hex_d9.Thm_GlobalTheory_GenFibreDim_le_height_of_specializingMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
open GlobalTheory GlobalTheory.GenFibreDim
attribute [local instance low] specializationOrder
theorem solution : ∀ (B Y : Scheme.{0}) [IsIntegral B] (d e : ℕ),
    topologicalKrullDim B = (d : ℕ) → topologicalKrullDim Y ≤ (d + e : ℕ) →
    ∀ (f : Y ⟶ B) [UniversallyClosed f] (G : Scheme.{0}) (j : G ⟶ Y) (s : G ⟶ Sp B.functionField),
    IsPullback j s f (B.fromSpecStalk (genericPoint B)) → topologicalKrullDim G ≤ (e : ℕ) := by
  intro B Y _ d e hB hY f _ G j s h
  have hpre : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) h.flip inferInstance
  have hinj : Function.Injective j := (IsPreimmersion.isEmbedding j).injective
  have hm : StrictMono (j : G → Y) := fun a b hab =>
    lt_of_le_of_ne (Specializes.map hab.le j.continuous) (hinj.ne hab.ne)
  have hfj : ∀ x : G, f (j x) = genericPoint B := by
    intro x
    have e1 : f (j x) = (B.fromSpecStalk (genericPoint B)) (s x) := by
      rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
    have e2 : (B.fromSpecStalk (genericPoint B)) (s x) ⤳ genericPoint B := by
      have : (B.fromSpecStalk (genericPoint B)) (s x) ∈
          Set.range (B.fromSpecStalk (genericPoint B)) := ⟨_, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    rw [e1]
    exact (e2.antisymm (genericPoint_specializes _)).eq
  have eB : Order.krullDim B = (d : WithBot ℕ∞) := by
    rw [← hB]; exact (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := B))).symm
  have eY : topologicalKrullDim Y = Order.krullDim Y :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))
  have eG : topologicalKrullDim G = Order.krullDim G :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := G))

  have hη : (d : ℕ∞) ≤ Order.height (genericPoint B) := by
    rw [Order.krullDim_eq_iSup_height_of_nonempty] at eB
    have : (⨆ b : B, Order.height b) = (d : ℕ∞) := by exact_mod_cast eB
    rw [← this]
    exact iSup_le fun b => Order.height_mono (genericPoint_specializes b)
  have hsp : SpecializingMap f := f.isClosedMap.specializingMap
  rw [eG]
  rcases isEmpty_or_nonempty G with _ | _
  · simp [Order.krullDim_eq_bot]
  haveI : Nonempty Y := Nonempty.map j inferInstance
  rw [eY, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at hY
  have hY' : (⨆ y : Y, Order.height y + Order.coheight y) ≤ ((d + e : ℕ) : ℕ∞) := by
    exact_mod_cast hY
  rw [Order.krullDim_eq_iSup_coheight_of_nonempty]
  have : (⨆ x : G, Order.coheight x) ≤ (e : ℕ∞) := by
    refine iSup_le fun x => ?_
    have h1 : (d : ℕ∞) ≤ Order.height (j x) :=
      le_height_of_specializingMap hsp d (j x) (by rw [hfj x]; exact hη)
    have h2 := Order.coheight_le_coheight_apply_of_strictMono _ hm x
    have h3 : Order.height (j x) + Order.coheight (j x) ≤ ((d + e : ℕ) : ℕ∞) :=
      (le_iSup (fun y : Y => Order.height y + Order.coheight y) (j x)).trans hY'
    have h4 : (d : ℕ∞) + Order.coheight x ≤ (d : ℕ∞) + (e : ℕ∞) := by
      push_cast at h3
      exact (add_le_add h1 h2).trans h3
    exact (WithTop.add_le_add_iff_left (ENat.coe_ne_top d)).1 h4
  exact_mod_cast this
