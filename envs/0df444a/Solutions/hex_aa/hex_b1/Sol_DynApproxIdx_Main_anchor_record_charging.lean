-- Prove2me | solution 1 for DynApproxIdx.Main.anchor_record_charging
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:44:54.515874+00:00
-- url     : https://prove2.me/submissions/35b9212d-9268-430f-9a3b-b2d2a1d946a0

import Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
import Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM

open DynApproxIdx.Main

theorem solution (k t m : ℕ) (A : Finset ℕ) (a : AnchorTrace)
    (g : AnchorGeometry k A a) (h : RecoveryGeometry t m A a.seeds a.raw) :
    a.records.card ≤ A.card * a.slots * a.levels * (2*k+1) ∧
      a.work t m ≤ a.fanout k * A.card := by
  let f (r : SplitRecord) := (a.owner r, r.1, r.2.1, r.2.2 + k - (a.owner r + a.splitPos r.1))
  let target := A ×ˢ (Finset.range a.slots ×ˢ (Finset.range a.levels ×ˢ Finset.range (2*k+1)))
  have into : Set.MapsTo f (↑a.records) (↑target) := by
    intro r hr
    refine Finset.mem_product.mpr ⟨g.owned r hr, Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (g.slots_bound r hr), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (g.levels_bound r hr), ?_⟩⟩⟩
    apply Finset.mem_range.mpr
    dsimp [f]
    have := g.near_right r hr
    omega
  have inj : Set.InjOn f (↑a.records) := by
    rintro ⟨u,n,r⟩ hp ⟨v,j,z⟩ hq eq
    obtain ⟨howner,hu'⟩ := Prod.ext_iff.mp eq
    obtain ⟨hu,hn'⟩ := Prod.ext_iff.mp hu'
    obtain ⟨hn,hpos⟩ := Prod.ext_iff.mp hn'
    change u = v at hu
    change n = j at hn
    subst v j
    change a.owner (u,n,r) = a.owner (u,n,z) at howner
    change r+k-(a.owner (u,n,r)+a.splitPos u) = z+k-(a.owner (u,n,z)+a.splitPos u) at hpos
    have hl := g.near_left (u,n,r) hp
    have hz := g.near_left (u,n,z) hq
    dsimp at hl hz
    rw [howner] at hpos hl
    have : r=z := by omega
    subst z
    rfl
  have cr : a.records.card ≤ A.card * a.slots * a.levels * (2*k+1) := by
    simpa [target, Nat.mul_assoc] using Finset.card_le_card_of_injOn f into inj
  have chits : (∑ r ∈ a.records, (a.hits r).card) ≤ a.records.card * (4*k+1) := by
    calc
      _ ≤ ∑ _r ∈ a.records, (4*k+1) := Finset.sum_le_sum (g.window_size)
      _ = _ := by simp
  obtain ⟨_,_,blocks,overlaps⟩ := sparse_block_recovery t m A a.seeds a.raw h
  refine ⟨cr, ?_⟩
  change a.records.card + _ + _ + _ ≤ _
  calc
    _ ≤ a.records.card + a.records.card*(4*k+1) + 2*A.card + 3*A.card := by omega
    _ = a.records.card*(4*k+2) + 5*A.card := by ring
    _ ≤ (A.card * a.slots * a.levels * (2*k+1))*(4*k+2) + 5*A.card :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ cr) _
    _ = a.fanout k * A.card := by unfold AnchorTrace.fanout; ring
