-- Prove2me | solution 1 for GlobalTheory.OrbitDoubleCount.fibre_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:34:31.201396+00:00
-- url     : https://prove2.me/submissions/c00150f5-1102-4243-a864-eaaa0ad1988c

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightedFibreSumsEq
import Theorems.hex_75.hex_97.Thm_GlobalTheory_OrbitDoubleCount_transporter_finite
import Theorems.hex_5e.hex_5b.Thm_GlobalTheory_OrbitDoubleCount_sum_transporter
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.OrbitDoubleCount
namespace GlobalTheory.OrbitDoubleCount
theorem _root_.solution {Γ X Y Z I' : Type} [Group Γ] [MulAction Γ Y] [Fintype I']
    (p : Z → X) (q : Z → Y) (x₀ : X) (y : I' → Y) (φ : Z → ℂ)
    (hy : ∀ u : Y, ∃! i, u ∈ MulAction.orbit Γ (y i))
    (hf : ∀ i, Finite (MulAction.stabilizer Γ (y i))) (hx : {z | p z = x₀}.Finite) :
    ∑ᶠ z ∈ {z | p z = x₀}, φ z = ∑ j, ((Nat.card (MulAction.stabilizer Γ (y j)) : ℂ))⁻¹ *
      ∑ᶠ t : {t : Z × Γ // p t.1 = x₀ ∧ t.2 • q t.1 = y j}, φ t.1.1 := by
  haveI : Fintype {z | p z = x₀} := hx.fintype
  have key : ∀ j, ∑ᶠ t : {t : Z × Γ // p t.1 = x₀ ∧ t.2 • q t.1 = y j}, φ t.1.1 =
      ∑ z : {z | p z = x₀}, (Nat.card {γ : Γ // γ • q z.1 = y j} : ℂ) * φ z.1 := by
    intro j
    haveI := hf j
    haveI : ∀ z : {z | p z = x₀}, Fintype {γ : Γ // γ • q z.1 = y j} := fun z =>
      @Fintype.ofFinite _ (transporter_finite _ _)
    rw [← finsum_comp_equiv (pairEquiv p q x₀ (y j)), finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    show ∑ _γ : {γ : Γ // γ • q z.1 = y j}, φ z.1 = _
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
  simp_rw [key, Finset.mul_sum]
  rw [Finset.sum_comm, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sum_transporter y hy hf, one_mul]
end GlobalTheory.OrbitDoubleCount
