-- Prove2me | solution 1 for ConstGapCircuits.CG.brick_from_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:29.935034+00:00
-- url     : https://prove2.me/submissions/a3c774a5-745d-4dc2-a876-51fd4428daa5

import Theorems.hex_e2.hex_a7.Thm_ConstGapCircuits_detectability
import Theorems.hex_40.hex_67.Thm_ConstGapCircuits_CG_moment_measureProduct

open scoped ComplexOrder
open ConstGapCircuits

namespace BRKAux

theorem brick_perm (m : ℕ) :
    ((List.finRange m).filter (fun j => j.val % 2 = 0) ++
      (List.finRange m).filter (fun j => j.val % 2 = 1)).Perm (List.finRange m) := by
  have h := List.filter_append_perm (fun j : Fin m => decide (j.val % 2 = 0)) (List.finRange m)
  have hc : (List.finRange m).filter (fun j => j.val % 2 = 1) =
      (List.finRange m).filter (fun j => !decide (j.val % 2 = 0)) := by
    apply List.filter_congr
    intro x _
    have := Nat.mod_two_eq_zero_or_one x.val
    rcases this with h0 | h1 <;> simp [*]
  rw [hc]; exact h

theorem card_le_two {m : ℕ} (v : Fin m) (S : Finset (Fin m))
    (hS : ∀ k ∈ S, k.val + 1 = v.val ∨ v.val + 1 = k.val) : S.card ≤ 2 := by
  have h1 : S.card ≤ ({v.val - 1, v.val + 1} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn (fun k => k.val)
    · intro k hk
      rcases hS k hk with h | h <;> simp <;> omega
    · intro a _ b _ hab; exact Fin.ext hab
  exact h1.trans (Finset.card_le_two)

end BRKAux

open BRKAux in
theorem solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (n : ℕ) (hn : 2 ≤ n) (H : Fin (n - 1) → ClosedSubgroup G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → ∀ a ∈ H i, ∀ b ∈ H j, a * b = b * a)
    (ρ : UnitaryRep G) (c : ℝ) (hc : 0 ≤ c)
    (hchain : opNorm (((n - 1 : ℕ) : ℂ)⁻¹ • ∑ j, subgroupProjector (H j) ρ - invariantProjector ρ) ≤ 1 - c) :
    opNorm (moment (brickwork n (fun j => haarOn (H j))) ρ - invariantProjector ρ) ≤
      1 - (1 / 4) * min 1 (((n - 1 : ℕ) : ℝ) / 4 * c) := by
  classical
  set l : List (Fin (n - 1)) := (List.finRange (n - 1)).filter (fun j => j.val % 2 = 0) ++
      (List.finRange (n - 1)).filter (fun j => j.val % 2 = 1) with hl
  have hperm : l.Perm (List.finRange (n - 1)) := brick_perm (n - 1)
  have hlen : l.length = n - 1 := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  have hmem : ∀ x, x ∈ l := fun x => hperm.mem_iff.mpr (List.mem_finRange x)
  let e : Fin l.length ≃ Fin (n - 1) := hnodup.getEquivOfForallMemList l hmem
  have he : ∀ j, e j = l.get j := fun j => rfl
  set P : Fin (n - 1) → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := fun j => subgroupProjector (H j) ρ with hP
  have hmom : moment (brickwork n (fun j => haarOn (H j))) ρ = (l.map P).prod := by
    have h1 : brickwork n (fun j => haarOn (H j)) = measureProduct (l.map (fun j => haarOn (H j))) := by
      simp only [brickwork, hl, List.map_append]
    rw [h1, CG.moment_measureProduct _ (by
      intro μ hμ
      rw [List.mem_map] at hμ
      obtain ⟨j, -, rfl⟩ := hμ
      infer_instance) ρ, List.map_map]
    rfl
  have hprod : ((List.finRange l.length).map (fun j => subgroupProjector (H (l.get j)) ρ)).prod = (l.map P).prod := by
    congr 1
    have : (List.finRange l.length).map (fun j => subgroupProjector (H (l.get j)) ρ) =
        ((List.finRange l.length).map l.get).map P := by rw [List.map_map]; rfl
    rw [this, ← List.ofFn_eq_map, List.ofFn_get]
  have hsum : (∑ j : Fin l.length, subgroupProjector (H (l.get j)) ρ) = ∑ j, P j := by
    exact Equiv.sum_comp e P
  have hL1 : 1 ≤ l.length := by omega
  have hdet := (detectability l.length 2 hL1 (by norm_num) (fun j => H (l.get j)) (by
    intro i
    rw [← Finset.card_map e.toEmbedding]
    apply card_le_two (e i)
    intro k' hk'
    rw [Finset.mem_map] at hk'
    obtain ⟨k, hk, rfl⟩ := hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨hki, hnc⟩ := hk
    have hne : e k ≠ e i := fun h => hki (e.injective h)
    have hne' : (e k).val ≠ (e i).val := fun h => hne (Fin.ext h)
    simp only [Equiv.coe_toEmbedding]
    by_contra hcon
    apply hnc
    intro a b
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have h2 : (e k).val + 2 ≤ (e i).val := by omega
      exact (hcomm (e k) (e i) h2 b b.2 a a.2).symm
    · have h2 : (e i).val + 2 ≤ (e k).val := by omega
      exact hcomm (e i) (e k) h2 a a.2 b b.2) ρ).2
  rw [hprod, hsum, hlen] at hdet
  rw [hmom]
  have hmono : min 1 (((n - 1 : ℕ) : ℝ) / 4 * c) ≤
      min 1 (((n - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ 2 *
        (1 - opNorm (((n - 1 : ℕ) : ℂ)⁻¹ • ∑ j, P j - invariantProjector ρ))) := by
    apply min_le_min_left
    have : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith
