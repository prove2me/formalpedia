-- Prove2me | solution 1 for GlobalTheory.Nef.degLine_ge_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:52.713473+00:00
-- url     : https://prove2.me/submissions/2a1633fc-bb5b-4f63-b567-6d993025c8e9

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_a8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAtOfNe
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSection
import Theorems.hex_ab.hex_22.Thm_GlobalTheory_Nef_LineBound_le_ordVec
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_Nef_twistAt_of_ne
import Theorems.hex_86.hex_64.Thm_GlobalTheory_Nef_twistAt_self
import Theorems.hex_ef.hex_9a.Thm_GlobalTheory_T_admissibleAdelicMatrixFamily_orders_finite
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Polynomial
set_option autoImplicit false
namespace GlobalTheory.Nef
theorem _root_.solution : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F → ∀ (n : ℕ) (h : Place k F → Matrix (Fin n) (Fin n) F), admitted h → ∀ (v₀ : Place k F) (π : F), π ≠ 0 → ord v₀ π = 1 → ∀ (e : ℤ) (p : Fin n → F), p ≠ 0 → (∀ (v : Place k F) (i : Fin n), v.1 ((twistAt v₀ (π ^ (-e)) h v).mulVec p i) ≤ 1) → e ≤ degLine h p := by
  intro k F _ _ _ _ _ hF n h hA v₀ π hπ hord e p hp hle
  classical
  obtain ⟨-, hw⟩ := GlobalTheory.T.admissibleAdelicMatrixFamily_orders_finite k F hF n h hA
  obtain ⟨hfin, hne⟩ := hw p hp
  set d : Place k F → ℤ := fun v => ordVec v ((h v).mulVec p) with hd
  have hsupp : Function.support d ⊆ {v : Place k F | nrm v ((h v).mulVec p) ≠ 1} := fun v hv => by
    intro h1
    apply hv
    simp only [hd, ordVec, h1, WithZero.log_one, neg_zero]
  have hnn : ∀ v, v ≠ v₀ → 0 ≤ d v := fun v hv => by
    refine GlobalTheory.Nef.LineBound.le_ordVec v _ (hne v) 0 fun i => ?_
    have := hle v i
    rw [twistAt_of_ne _ _ _ _ hv] at this
    simpa using this
  have hv₀ : e ≤ d v₀ := by
    refine GlobalTheory.Nef.LineBound.le_ordVec v₀ _ (hne v₀) e fun i => ?_
    have h1 := hle v₀ i
    rw [twistAt_self, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, map_zpow₀] at h1
    have hπ0 : v₀.1 π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ
    have hπv : v₀.1 π = WithZero.exp (-1) := by
      rw [← WithZero.exp_log hπ0]
      congr 1
      unfold ord at hord
      omega
    rw [hπv, ← WithZero.exp_zsmul, smul_eq_mul] at h1
    set y := v₀.1 ((h v₀).mulVec p i)
    have : y = WithZero.exp (-e) * (WithZero.exp (-e * -1) * y) := by
      rw [← mul_assoc, ← WithZero.exp_add]
      ring_nf
      simp
    rw [this]
    calc WithZero.exp (-e) * (WithZero.exp (-e * -1) * y) ≤ WithZero.exp (-e) * 1 := by gcongr
      _ = WithZero.exp (-e) := mul_one _
  have hs : Function.support d ⊆ ↑(hfin.toFinset ∪ {v₀}) := fun v hv => by
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finset.coe_singleton]
    exact Or.inl (hsupp hv)
  show e ≤ ∑ᶠ v, d v
  rw [finsum_eq_sum_of_support_subset _ hs, ← Finset.add_sum_erase _ _ (show v₀ ∈ hfin.toFinset ∪ {v₀} by simp)]
  have : 0 ≤ ∑ x ∈ (hfin.toFinset ∪ {v₀}).erase v₀, d x :=
    Finset.sum_nonneg fun v hv => hnn v (Finset.ne_of_mem_erase hv)
  omega
end GlobalTheory.Nef
