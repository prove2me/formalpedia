-- Prove2me | solution 1 for GlobalTheory.ShiftBasis.shift_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:08.331656+00:00
-- url     : https://prove2.me/submissions/2ce30e5d-54ac-480f-a8d8-e88243d939c6

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders
import Theorems.hex_dc.hex_9f.Thm_GlobalTheory_ShiftBasis_mem_quotLattice_iff
import Theorems.hex_de.hex_ff.Thm_GlobalTheory_ShiftBasis_iotaMulti_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ShiftBasis
namespace GlobalTheory.ShiftBasis
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (a b h : ℕ) (D : Datum ε h Λ) (τ : Λ →+* O) (w : Fin a → Fin h → C) (n : Fin b → Fin h → C), IsBasisOf C (wQuot C D τ) w → IsBasisOf C (alQuot C D τ) n → ∃ x : Fin (a + b) → eig C (actT D) τ, (∀ i, (x (Fin.castAdd b i) : Fin h → C) = w i) ∧ (∀ i, alC C D (x (Fin.natAdd a i)) = n i) ∧ IsBasisOf C (eigPart C (actT D) τ ⊤) (fun i => (x i : Fin h → C)) ∧ detLattice C (actT D) τ (a + b) = Submodule.span O {exteriorPower.ιMulti C (a + b) x} := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ a b h D τ w n hw hn
  set E := eigPart C (actT D) τ ⊤ with hE
  have hwQ : ∀ i, w i ∈ E ∧ alC C D (w i) = 0 := by
    intro i
    have : w i ∈ wQuot C D τ := hw.2 ▸ Submodule.subset_span ⟨i, rfl⟩
    exact ⟨this.1, this.2⟩
  have hnQ : ∀ j, ∃ y, y ∈ E ∧ alC C D y = n j := by
    intro j
    have : n j ∈ alQuot C D τ := hn.2 ▸ Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨y, hy, hyj⟩ := Submodule.mem_map.1 this
    exact ⟨y, hy, hyj⟩
  choose t htE htn using hnQ
  set vec : Fin (a + b) → Fin h → C := Fin.append w t with hvec
  have hvecE : ∀ i, vec i ∈ E := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [vec] using (hwQ j).1
    · simpa [vec] using htE j
  have hEeig : ∀ y ∈ E, y ∈ eig C (actT D) τ := fun y hy => hy.1
  let x : Fin (a + b) → eig C (actT D) τ := fun i => ⟨vec i, hEeig _ (hvecE i)⟩
  have hxv : ∀ i, (x i : Fin h → C) = vec i := fun i => rfl
  have hspan : Submodule.span O (Set.range vec) = E := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hvecE i
    · intro y hy
      have h1 : alC C D y ∈ alQuot C D τ := Submodule.mem_map_of_mem (f := (alC C D).restrictScalars O) hy
      rw [← hn.2] at h1
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 h1
      have h2 : y - ∑ j, c j • t j ∈ wQuot C D τ := by
        refine ⟨E.sub_mem hy (E.sum_mem fun j _ => E.smul_mem _ (htE j)), ?_⟩
        show alC C D (y - ∑ j, c j • t j) = 0
        rw [map_sub, map_sum, ← hc]
        simp only [LinearMap.map_smul_of_tower, htn, sub_self]
      rw [← hw.2] at h2
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 h2
      have : y = ∑ i, d i • vec (Fin.castAdd b i) + ∑ j, c j • vec (Fin.natAdd a j) := by
        simp only [vec, Fin.append_left, Fin.append_right]
        rw [hd]; abel
      rw [this]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_) <;>
        exact Submodule.subset_span ⟨_, rfl⟩
  have hind : LinearIndependent C vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [vec, Fin.append_left, Fin.append_right] at hg
    have h1 := congrArg (alC C D) hg
    simp only [map_add, map_sum, map_smul, (hwQ _).2, smul_zero, Finset.sum_const_zero, zero_add,
      htn, map_zero] at h1
    have hb : ∀ j, g (Fin.natAdd a j) = 0 :=
      (Fintype.linearIndependent_iff.1 hn.1) (fun j => g (Fin.natAdd a j)) h1
    simp only [hb, zero_smul, Finset.sum_const_zero, add_zero] at hg
    have ha : ∀ i, g (Fin.castAdd b i) = 0 :=
      (Fintype.linearIndependent_iff.1 hw.1) (fun i => g (Fin.castAdd b i)) hg
    intro i
    exact Fin.addCases ha hb i
  refine ⟨x, fun i => by simp [x, vec], fun i => by simp [x, vec, htn], ⟨hind, hspan⟩, ?_⟩
  apply le_antisymm
  · rw [detLattice, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have hzE : ∀ i, (z i : Fin h → C) ∈ Submodule.span O (Set.range vec) := fun i => by
      rw [hspan]; exact (mem_quotLattice_iff C _ _ _).1 (hz i)
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (hzE i)
    have hzc : z = fun i => ∑ j, (Matrix.of fun i j => algebraMap O C (c i j)) i j • x j := by
      funext i; apply Subtype.ext
      rw [← hc i, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, hxv, Matrix.of_apply, algebraMap_smul]
    have hdet : (Matrix.of fun i j => algebraMap O C (c i j)).det
        = algebraMap O C (Matrix.of c).det := by
      rw [RingHom.map_det]; rfl
    rw [hzc, iotaMulti_comb, hdet, algebraMap_smul]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, fun i => (mem_quotLattice_iff C _ _ _).2 (hvecE i), rfl⟩
end GlobalTheory.ShiftBasis
