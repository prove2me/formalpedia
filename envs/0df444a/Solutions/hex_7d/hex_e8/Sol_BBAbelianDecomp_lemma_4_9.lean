-- Prove2me | solution 1 for BBAbelianDecomp.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:29:59.225453+00:00
-- url     : https://prove2.me/submissions/9dffd64c-6f06-4fe5-8eda-a25a76ed965b

import Mathlib
import Definitions.hex_38.hex_ee.Def_BBAbelianDecomp_Lattice

open BBAbelianDecomp

namespace P2M_7de8057c

lemma range_evalHom {G ι : Type*} [AddCommGroup G] [Fintype ι] (e : ι → G) :
    (evalHom e).range = AddSubgroup.closure (Set.range e) := by
  apply le_antisymm
  · rintro x ⟨z, rfl⟩
    show ∑ i, z i • e i ∈ _
    exact AddSubgroup.sum_mem _
      (fun i _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _)
  · rw [AddSubgroup.closure_le]
    rintro x ⟨i, rfl⟩
    classical
    refine ⟨Pi.single i 1, ?_⟩
    show ∑ j, (Pi.single i 1 : ι → ℤ) j • e j = e i
    simp [Pi.single_apply]

end P2M_7de8057c

theorem solution (G : Type*) [AddCommGroup G] [Finite G] (K : AddSubgroup G) (d b : ℕ)
    (hd : 1 ≤ d) (g : Fin d → G) (w : Fin b → G) :
    let L := preLattice K (Sum.elim g w)
    let H := AddSubgroup.closure (Set.range g ∪ Set.range w)
    L.FiniteIndex ∧ Nonempty (((Fin d ⊕ Fin b) → ℤ) ⧸ L ≃+ H ⧸ K.addSubgroupOf H) ∧
      L.index = Nat.card (H ⧸ K.addSubgroupOf H) ∧ L.index ≤ Nat.card G := by
  intro L H
  have hrange : (evalHom (Sum.elim g w)).range = H := by
    rw [P2M_7de8057c.range_evalHom, Set.Sum.elim_range]
  have hmem : ∀ z, evalHom (Sum.elim g w) z ∈ H := fun z => hrange ▸ ⟨z, rfl⟩
  let φ₀ : ((Fin d ⊕ Fin b) → ℤ) →+ H := (evalHom (Sum.elim g w)).codRestrict H hmem
  let φ : ((Fin d ⊕ Fin b) → ℤ) →+ H ⧸ K.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp φ₀
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hh : (h : G) ∈ (evalHom (Sum.elim g w)).range := by rw [hrange]; exact h.2
    obtain ⟨z, hz⟩ := hh
    refine ⟨z, ?_⟩
    show QuotientAddGroup.mk (φ₀ z) = _
    congr 1
    exact Subtype.ext hz
  have hker : φ.ker = L := by
    ext z
    rw [AddMonoidHom.mem_ker]
    show (QuotientAddGroup.mk (φ₀ z) : H ⧸ K.addSubgroupOf H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    rfl
  let E : ((Fin d ⊕ Fin b) → ℤ) ⧸ L ≃+ H ⧸ K.addSubgroupOf H :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have hidx : L.index = Nat.card (H ⧸ K.addSubgroupOf H) := by
    rw [AddSubgroup.index]
    exact Nat.card_congr E.toEquiv
  have hle : Nat.card (H ⧸ K.addSubgroupOf H) ≤ Nat.card G :=
    (Nat.card_le_card_of_surjective _ QuotientAddGroup.mk_surjective).trans
      (Nat.card_le_card_of_injective _ Subtype.coe_injective)
  refine ⟨⟨?_⟩, ⟨E⟩, hidx, hidx ▸ hle⟩
  rw [hidx]
  exact Nat.card_pos.ne'

