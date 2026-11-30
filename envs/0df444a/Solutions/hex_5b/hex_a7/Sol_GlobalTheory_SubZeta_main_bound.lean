-- Prove2me | solution 1 for GlobalTheory.SubZeta.main_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:31:35.526419+00:00
-- url     : https://prove2.me/submissions/5b772259-0ad5-4ad4-baed-d0e2429f7717

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
import Theorems.hex_43.hex_52.Thm_GlobalTheory_SubZeta_sum_ideal_le
import Theorems.hex_f9.hex_14.Thm_GlobalTheory_SubZeta_index_split
import Theorems.hex_41.hex_30.Thm_GlobalTheory_SubZeta_fiber_card_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.SubZeta
theorem _root_.solution [Finite (IsLocalRing.ResidueField O)] : ∀ (r : ℕ) (σ : ℝ), (r : ℝ) - 1 < σ →
    ∀ C : Finset (Submodule O (Fin r → O)), (∀ M ∈ C, M.toAddSubgroup.index ≠ 0) →
    ∑ M ∈ C, (M.toAddSubgroup.index : ℝ) ^ (-σ) ≤
      ∏ i ∈ Finset.range r, (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹ := by
  classical
  intro r
  induction r with
  | zero =>
    intro σ _ C _
    have hC : C ⊆ {⊤} := fun M _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _)
    calc ∑ M ∈ C, (M.toAddSubgroup.index : ℝ) ^ (-σ)
        ≤ ∑ M ∈ ({⊤} : Finset (Submodule O (Fin 0 → O))), (M.toAddSubgroup.index : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => by positivity)
      _ = ∏ i ∈ Finset.range 0,
            (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹ := by simp
  | succ r ih =>
    intro σ hσ C hC
    set q : ℝ := (Nat.card (IsLocalRing.ResidueField O) : ℝ) with hqdef
    have hσ' : (r : ℝ) - 1 < σ - 1 := by push_cast at hσ; linarith
    have hσ0 : 0 < σ := by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      push_cast at hσ; linarith
    let p : Submodule O (Fin (r+1) → O) → Ideal O × Submodule O (Fin r → O) :=
      fun M => (M.map (headL r), M.comap (consL r))
    have hidx : ∀ M : Submodule O (Fin (r+1) → O), M.toAddSubgroup.index =
        (p M).1.toAddSubgroup.index * (p M).2.toAddSubgroup.index := fun M => index_split M
    have hC1 : ∀ x ∈ C.image p, x.1.toAddSubgroup.index ≠ 0 ∧ x.2.toAddSubgroup.index ≠ 0 := by
      intro x hx
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hx
      have := hC M hM
      rw [hidx] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    set D1 := (C.image p).image Prod.fst
    set D2 := (C.image p).image Prod.snd
    have hD1 : ∀ I ∈ D1, I.toAddSubgroup.index ≠ 0 := by
      intro I hI
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hI
      exact (hC1 x hx).1
    have hD2 : ∀ N ∈ D2, N.toAddSubgroup.index ≠ 0 := by
      intro N hN
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hN
      exact (hC1 x hx).2
    have hq1 : (1 : ℝ) < q := by
      have := Finite.one_lt_card (α := IsLocalRing.ResidueField O)
      rw [hqdef]
      exact_mod_cast this
    have hx1 : q ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    calc ∑ M ∈ C, (M.toAddSubgroup.index : ℝ) ^ (-σ)
        = ∑ x ∈ C.image p, ∑ M ∈ C with p M = x, (M.toAddSubgroup.index : ℝ) ^ (-σ) :=
          (Finset.sum_fiberwise_of_maps_to (fun M hM => Finset.mem_image_of_mem p hM) _).symm
      _ ≤ ∑ x ∈ C.image p, (x.1.toAddSubgroup.index : ℝ) ^ (-σ) *
            (x.2.toAddSubgroup.index : ℝ) ^ (-(σ - 1)) := by
          apply Finset.sum_le_sum
          intro x hx
          have hterm : ∀ M ∈ C.filter (fun M => p M = x), (M.toAddSubgroup.index : ℝ) ^ (-σ) =
              (x.1.toAddSubgroup.index : ℝ) ^ (-σ) * (x.2.toAddSubgroup.index : ℝ) ^ (-σ) := by
            intro M hM
            rw [Finset.mem_filter] at hM
            rw [hidx M, hM.2, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((C.filter (fun M => p M = x)).card : ℝ) ≤ x.2.toAddSubgroup.index := by
            exact_mod_cast fiber_card_le x.1 x.2 (hC1 x hx).2 _ (fun M hM => by
              rw [Finset.mem_filter] at hM
              rw [← hM.2]
              exact ⟨rfl, rfl⟩)
          have hpos2 : (0 : ℝ) < x.2.toAddSubgroup.index := by
            exact_mod_cast Nat.pos_of_ne_zero (hC1 x hx).2
          have hsplit : (x.2.toAddSubgroup.index : ℝ) ^ (-(σ - 1)) =
              x.2.toAddSubgroup.index * (x.2.toAddSubgroup.index : ℝ) ^ (-σ) := by
            rw [show -(σ - 1) = 1 + -σ by ring, Real.rpow_add hpos2, Real.rpow_one]
          rw [hsplit]
          have ha : (0 : ℝ) ≤ (x.1.toAddSubgroup.index : ℝ) ^ (-σ) := by positivity
          have hb : (0 : ℝ) ≤ (x.2.toAddSubgroup.index : ℝ) ^ (-σ) := by positivity
          calc ((C.filter (fun M => p M = x)).card : ℝ) *
                ((x.1.toAddSubgroup.index : ℝ) ^ (-σ) * (x.2.toAddSubgroup.index : ℝ) ^ (-σ))
              = (x.1.toAddSubgroup.index : ℝ) ^ (-σ) *
                  (((C.filter (fun M => p M = x)).card : ℝ) * (x.2.toAddSubgroup.index : ℝ) ^ (-σ)) := by
                ring
            _ ≤ (x.1.toAddSubgroup.index : ℝ) ^ (-σ) *
                  ((x.2.toAddSubgroup.index : ℝ) * (x.2.toAddSubgroup.index : ℝ) ^ (-σ)) := by
                gcongr
      _ ≤ ∑ x ∈ D1 ×ˢ D2, (x.1.toAddSubgroup.index : ℝ) ^ (-σ) *
            (x.2.toAddSubgroup.index : ℝ) ^ (-(σ - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
          · intro _ _ _
            positivity
      _ = (∑ I ∈ D1, (I.toAddSubgroup.index : ℝ) ^ (-σ)) *
            ∑ N ∈ D2, (N.toAddSubgroup.index : ℝ) ^ (-(σ - 1)) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ (1 - q ^ (-σ))⁻¹ * ∏ i ∈ Finset.range r, (1 - q ^ ((i : ℝ) - (σ - 1)))⁻¹ := by
          apply mul_le_mul (sum_ideal_le σ hσ0 D1 hD1) (ih (σ - 1) hσ' D2 hD2)
          · exact Finset.sum_nonneg (fun _ _ => by positivity)
          · exact (inv_pos.mpr (by linarith)).le
      _ = ∏ i ∈ Finset.range (r + 1), (1 - q ^ ((i : ℝ) - σ))⁻¹ := by
          rw [Finset.prod_range_succ', mul_comm]
          congr 1
          · apply Finset.prod_congr rfl
            intro i _
            congr 3
            push_cast
            ring
          · simp
end GlobalTheory.SubZeta
