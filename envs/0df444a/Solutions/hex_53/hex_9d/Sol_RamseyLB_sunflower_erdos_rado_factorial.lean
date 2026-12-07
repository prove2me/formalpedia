-- Prove2me | solution 1 for RamseyLB.sunflower_erdos_rado_factorial
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T16:06:05.297018+00:00
-- url     : https://prove2.me/submissions/ab862b0b-12a4-4482-9e75-6b6b485a4576

import Mathlib
import Definitions.hex_24.hex_08.Def_ramsey_lb_core

set_option autoImplicit false

namespace RamseyLBSunflowerProof

open MinKCutII.Main

private theorem sunflower_r_zero (d N : ℕ) : IsSunflowerBound d 0 N := by
  intro F _ _
  refine ⟨∅, Finset.empty_subset F, rfl, ∅, ?_⟩
  intro X hX; exact absurd hX (Finset.notMem_empty X)

private theorem sunflower_r_one (d : ℕ) : IsSunflowerBound d 1 (d.factorial * (1 - 1) ^ d) := by
  intro F hcard hF
  have hpos : 0 < F.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hF
  obtain ⟨X, hX⟩ := Finset.card_pos.mp hpos
  refine ⟨{X}, Finset.singleton_subset_iff.mpr hX, Finset.card_singleton X, ∅, ?_⟩
  intro A hA B hB hAB
  rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB] at hAB
  exact absurd rfl hAB

private theorem sunflower_d_zero (r : ℕ) : IsSunflowerBound 0 r (Nat.factorial 0 * (r - 1) ^ 0) := by
  intro F hcard hF
  exfalso
  have hsub : F ⊆ {∅} := by
    intro X hX
    rw [Finset.mem_singleton]
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard X hX))
  have hle : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  simp only [Nat.factorial_zero, pow_zero, mul_one] at hF
  omega

private theorem sunflower_erdos_rado_aux :
    ∀ (d r : ℕ), 2 ≤ r → IsSunflowerBound d r (d.factorial * (r - 1) ^ d)
  | 0, r, _ => sunflower_d_zero r
  | d + 1, r, hr => by
      have ih := sunflower_erdos_rado_aux d r hr
      intro F hcard hF
      classical
      let P : Finset (Finset (Finset ℕ)) :=
        F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
      have hPne : P.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
        intro A hA; exact absurd hA (Finset.notMem_empty A)
      obtain ⟨M, hMP, hMmax⟩ := Finset.exists_max_image P Finset.card hPne
      have hMsub : M ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hMP).1
      have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hMP).2
      by_cases hMr : r ≤ M.card
      · obtain ⟨G, hGM, hGcard⟩ := Finset.exists_subset_card_eq hMr
        refine ⟨G, hGM.trans hMsub, hGcard, ∅, ?_⟩
        intro X hX Y hY hXY
        exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj X (hGM hX) Y (hGM hY) hXY)
      · have hMlt : M.card < r := Nat.lt_of_not_ge hMr
        let U : Finset ℕ := M.biUnion id
        let F' : Finset (Finset ℕ) := F.erase ∅
        have hcover : ∀ X ∈ F', ∃ x ∈ U, x ∈ X := by
          intro X hX'
          have hXF : X ∈ F := Finset.mem_of_mem_erase hX'
          have hXne : X ≠ ∅ := (Finset.mem_erase.mp hX').1
          by_cases hXM : X ∈ M
          · obtain ⟨x, hxX⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
            exact ⟨x, Finset.mem_biUnion.mpr ⟨X, hXM, hxX⟩, hxX⟩
          · by_contra hno
            push Not at hno
            have hdisjX : ∀ A ∈ M, Disjoint X A := by
              intro A hAM
              rw [Finset.disjoint_left]
              intro x hxX hxA
              exact hno x (Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩) hxX
            have hinsP : insert X M ∈ P := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hXF hMsub), ?_⟩
              intro A hA B hB hAB
              rcases Finset.mem_insert.mp hA with rfl | hAM <;>
                rcases Finset.mem_insert.mp hB with rfl | hBM
              · exact absurd rfl hAB
              · exact hdisjX B hBM
              · exact (hdisjX A hAM).symm
              · exact hMdisj A hAM B hBM hAB
            have hle := hMmax (insert X M) hinsP
            rw [Finset.card_insert_of_notMem hXM] at hle
            omega
        have hU_bound : U.card * (d.factorial * (r - 1) ^ d) < F'.card := by
          have hfact_step : (d + 1).factorial * (r - 1) ^ (d + 1) =
              ((r - 1) * (d + 1)) * (d.factorial * (r - 1) ^ d) := by
            rw [Nat.factorial_succ, pow_succ]
            ring
          by_cases hemp : (∅ : Finset ℕ) ∈ F
          · have hempM : (∅ : Finset ℕ) ∈ M := by
              by_contra hnot
              have hinsP : insert (∅ : Finset ℕ) M ∈ P := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hemp hMsub), ?_⟩
                intro A hA B hB hAB
                rcases Finset.mem_insert.mp hA with rfl | hAM <;>
                  rcases Finset.mem_insert.mp hB with rfl | hBM
                · exact absurd rfl hAB
                · exact Finset.disjoint_empty_left B
                · exact Finset.disjoint_empty_right A
                · exact hMdisj A hAM B hBM hAB
              have hle := hMmax (insert ∅ M) hinsP
              rw [Finset.card_insert_of_notMem hnot] at hle
              omega
            have hU_eq : U = (M.erase ∅).biUnion id := by
              ext x
              simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
              constructor
              · rintro ⟨A, hAM, hxA⟩
                exact ⟨A, ⟨fun h => by subst h; exact Finset.notMem_empty x hxA, hAM⟩, hxA⟩
              · rintro ⟨A, ⟨_, hAM⟩, hxA⟩
                exact ⟨A, hAM, hxA⟩
            have hU_le : U.card ≤ (M.erase ∅).card * (d + 1) := by
              rw [hU_eq]
              calc ((M.erase ∅).biUnion id).card
                  ≤ ∑ A ∈ M.erase ∅, A.card := Finset.card_biUnion_le
                _ ≤ ∑ _A ∈ M.erase ∅, (d + 1) :=
                    Finset.sum_le_sum (fun A hA => hcard A (hMsub (Finset.mem_of_mem_erase hA)))
                _ = (M.erase ∅).card * (d + 1) := by simp
            have hM_er : (M.erase ∅).card ≤ r - 2 := by
              rw [Finset.card_erase_of_mem hempM]
              omega
            have hU_le2 : U.card ≤ (r - 2) * (d + 1) :=
              hU_le.trans (Nat.mul_le_mul_right (d + 1) hM_er)
            have hF'_card : F'.card + 1 = F.card := by
              have hpos : 0 < F.card := Finset.card_pos.mpr ⟨∅, hemp⟩
              rw [Finset.card_erase_of_mem hemp]
              omega
            have hterm_pos : 1 ≤ (d + 1) * (d.factorial * (r - 1) ^ d) :=
              Nat.mul_pos (Nat.succ_pos d) (Nat.mul_pos (Nat.factorial_pos d) (Nat.pow_pos (by omega)))
            have hr_eq : r - 1 = (r - 2) + 1 := by omega
            have hmul : U.card * (d.factorial * (r - 1) ^ d) + 1 ≤
                (d + 1).factorial * (r - 1) ^ (d + 1) := by
              calc U.card * (d.factorial * (r - 1) ^ d) + 1
                  ≤ ((r - 2) * (d + 1)) * (d.factorial * (r - 1) ^ d) +
                      (d + 1) * (d.factorial * (r - 1) ^ d) :=
                    Nat.add_le_add (Nat.mul_le_mul_right _ hU_le2) hterm_pos
                _ = (((r - 2) + 1) * (d + 1)) * (d.factorial * (r - 1) ^ d) := by ring
                _ = ((r - 1) * (d + 1)) * (d.factorial * (r - 1) ^ d) := by rw [← hr_eq]
                _ = (d + 1).factorial * (r - 1) ^ (d + 1) := hfact_step.symm
            omega
          · have hF'_eq : F' = F := Finset.erase_eq_of_notMem hemp
            have hU_le : U.card ≤ M.card * (d + 1) := by
              calc (M.biUnion id).card
                  ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
                _ ≤ ∑ _A ∈ M, (d + 1) := Finset.sum_le_sum (fun A hA => hcard A (hMsub hA))
                _ = M.card * (d + 1) := by simp
            have hU_le2 : U.card ≤ (r - 1) * (d + 1) :=
              hU_le.trans (Nat.mul_le_mul_right (d + 1) (by omega))
            have hmul : U.card * (d.factorial * (r - 1) ^ d) ≤
                (d + 1).factorial * (r - 1) ^ (d + 1) := by
              rw [hfact_step]
              exact Nat.mul_le_mul_right _ hU_le2
            rw [hF'_eq]
            omega
        have hF'_le_sum : F'.card ≤ ∑ x ∈ U, (F'.filter (fun X => x ∈ X)).card := by
          have hsub : F' ⊆ U.biUnion (fun x => F'.filter (fun X => x ∈ X)) := by
            intro X hX'
            obtain ⟨x, hxU, hxX⟩ := hcover X hX'
            exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hX', hxX⟩⟩
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hsum_gt : ∑ _x ∈ U, (d.factorial * (r - 1) ^ d) <
            ∑ x ∈ U, (F'.filter (fun X => x ∈ X)).card := by
          rw [Finset.sum_const, smul_eq_mul]
          exact lt_of_lt_of_le hU_bound hF'_le_sum
        obtain ⟨x, _, hx_gt⟩ := Finset.exists_lt_of_sum_lt hsum_gt
        let Fx : Finset (Finset ℕ) := F'.filter (fun X => x ∈ X)
        let Fx' : Finset (Finset ℕ) := Fx.image (fun X => X.erase x)
        have hinj : Set.InjOn (fun X : Finset ℕ => X.erase x) (Fx : Set (Finset ℕ)) := by
          intro A hA B hB hEq
          dsimp only at hEq
          have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
          have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
          rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hEq]
        have hFx'_card : d.factorial * (r - 1) ^ d < Fx'.card := by
          rw [Finset.card_image_of_injOn hinj]
          exact hx_gt
        have hFx'_rank : ∀ Y ∈ Fx', Y.card ≤ d := by
          intro Y hY
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
          have hXF : X ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hX).1
          have hxX : x ∈ X := (Finset.mem_filter.mp hX).2
          have hXle := hcard X hXF
          rw [Finset.card_erase_of_mem hxX]
          omega
        obtain ⟨G', hG'sub, hG'card, C', hG'core⟩ := ih Fx' hFx'_rank hFx'_card
        let G : Finset (Finset ℕ) := G'.image (insert x)
        have hnot_mem_G' : ∀ Y ∈ G', x ∉ Y := by
          intro Y hY
          obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp (hG'sub hY)
          exact Finset.notMem_erase x X
        have hinj_ins : Set.InjOn (insert x : Finset ℕ → Finset ℕ) (G' : Set (Finset ℕ)) := by
          intro A hA B hB hEq
          have := congrArg (fun S => S.erase x) hEq
          simpa [Finset.erase_insert (hnot_mem_G' A hA), Finset.erase_insert (hnot_mem_G' B hB)] using this
        refine ⟨G, ?_, ?_, insert x C', ?_⟩
        · intro X hX
          obtain ⟨Y, hYG', rfl⟩ := Finset.mem_image.mp hX
          obtain ⟨Z, hZFx, hZY⟩ := Finset.mem_image.mp (hG'sub hYG')
          have hxZ : x ∈ Z := (Finset.mem_filter.mp hZFx).2
          have hZF : Z ∈ F := Finset.mem_of_mem_erase (Finset.mem_filter.mp hZFx).1
          have hZeq : insert x Y = Z := by
            rw [← hZY, Finset.insert_erase hxZ]
          rw [hZeq]; exact hZF
        · rw [Finset.card_image_of_injOn hinj_ins, hG'card]
        · intro A hA B hB hAB
          obtain ⟨Y₁, hY₁, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨Y₂, hY₂, rfl⟩ := Finset.mem_image.mp hB
          have hYne : Y₁ ≠ Y₂ := fun h => hAB (by rw [h])
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          rw [← hG'core Y₁ hY₁ Y₂ hY₂ hYne, Finset.mem_inter]
          tauto

theorem sunflower_erdos_rado_factorial (d r : ℕ) :
    IsSunflowerBound d r (d.factorial * (r - 1) ^ d) := by
  match r with
  | 0 => exact sunflower_r_zero d _
  | 1 => exact sunflower_r_one d
  | r + 2 => exact sunflower_erdos_rado_aux d (r + 2) (by omega)

end RamseyLBSunflowerProof

theorem solution (d r : ℕ) :
    MinKCutII.Main.IsSunflowerBound d r (d.factorial * (r - 1) ^ d) :=
  RamseyLBSunflowerProof.sunflower_erdos_rado_factorial d r
