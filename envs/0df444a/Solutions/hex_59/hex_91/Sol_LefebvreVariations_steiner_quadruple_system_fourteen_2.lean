-- Prove2me | solution 2 for LefebvreVariations.steiner_quadruple_system_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:47:29.039233+00:00
-- url     : https://prove2.me/submissions/df4b5f3b-0be1-48e1-a1d2-e2c8927f9967

import Mathlib
import Definitions.hex_f6.hex_d5.Def_SteinerSystem

lemma steiner_of (n k t m : ℕ) (f : Fin m → Finset (Fin n)) (htk : t ≤ k)
    (hsize : ∀ i, (f i).card = k)
    (hint : ∀ i j, i ≠ j → (f i ∩ f j).card < t)
    (hcount : m * k.choose t = n.choose t) : Nonempty (SteinerSystem n k t) := by
  classical
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have := hint i j hne
    rw [hij, Finset.inter_self, hsize] at this
    omega
  set B := Finset.univ.image f
  have hBint : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → (b₁ ∩ b₂).card < t := by
    intro b₁ h₁ b₂ h₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h₂
    exact hint i j (fun h => hne (by rw [h]))
  have hBsize : ∀ b ∈ B, b.card = k := by
    intro b hb; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb; exact hsize i
  have hBcard : B.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨B, fun b hb => hBsize b hb, fun c hc => ?_⟩⟩
  have hdisj : (B : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard t) := by
    intro b₁ h₁ b₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_powersetCard] at hd₁ hd₂
    have := Finset.card_le_card (Finset.subset_inter hd₁.1 hd₂.1)
    have := hBint b₁ h₁ b₂ h₂ hne
    omega
  have hU : B.biUnion (fun b => b.powersetCard t) = (Finset.univ : Finset (Fin n)).powersetCard t := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨b, -, hd⟩ := Finset.mem_biUnion.mp hd
      rw [Finset.mem_powersetCard] at hd ⊢
      exact ⟨Finset.subset_univ _, hd.2⟩
    · rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Finset.sum_congr rfl (fun b hb => by rw [Finset.card_powersetCard, hBsize b hb]),
        Finset.sum_const, smul_eq_mul, hBcard, hcount]
  have hc' : c ∈ B.biUnion (fun b => b.powersetCard t) := by
    rw [hU, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hc⟩
  obtain ⟨b, hb, hcb⟩ := Finset.mem_biUnion.mp hc'
  rw [Finset.mem_powersetCard] at hcb
  refine ⟨b, ⟨hb, hcb.1⟩, fun b' ⟨hb', hcb'⟩ => ?_⟩
  by_contra hne
  have := Finset.card_le_card (Finset.subset_inter hcb' hcb.1)
  have := hBint b' hb' b hb hne
  omega

def fam : Fin 91 → Finset (Fin 14) := ![{0, 1, 2, 5}, {0, 1, 3, 13}, {0, 1, 4, 8}, {0, 1, 6, 10}, {0, 1, 7, 12}, {0, 1, 9, 11}, {0, 2, 3, 11}, {0, 2, 4, 13}, {0, 2, 6, 9}, {0, 2, 7, 8}, {0, 2, 10, 12}, {0, 3, 6, 7}, {0, 4, 6, 11}, {0, 4, 7, 9}, {0, 4, 5, 10}, {0, 3, 4, 12}, {0, 3, 5, 8}, {0, 3, 9, 10}, {0, 5, 6, 12}, {0, 5, 9, 13}, {0, 5, 7, 11}, {0, 6, 8, 13}, {0, 7, 10, 13}, {0, 8, 9, 12}, {0, 8, 10, 11}, {0, 11, 12, 13}, {1, 2, 3, 8}, {1, 2, 6, 11}, {1, 2, 9, 12}, {1, 2, 7, 13}, {1, 2, 4, 10}, {1, 5, 6, 8}, {1, 6, 7, 9}, {1, 7, 8, 10}, {1, 8, 9, 13}, {1, 8, 11, 12}, {1, 5, 9, 10}, {1, 3, 4, 9}, {1, 3, 6, 12}, {1, 10, 12, 13}, {1, 4, 5, 12}, {1, 5, 11, 13}, {1, 4, 7, 11}, {1, 3, 10, 11}, {1, 4, 6, 13}, {1, 3, 5, 7}, {4, 9, 12, 13}, {7, 9, 11, 13}, {5, 7, 8, 9}, {4, 5, 8, 11}, {3, 4, 11, 13}, {6, 10, 11, 13}, {2, 9, 10, 13}, {7, 9, 10, 12}, {2, 7, 10, 11}, {5, 10, 11, 12}, {4, 9, 10, 11}, {2, 4, 11, 12}, {2, 3, 7, 9}, {6, 8, 9, 10}, {4, 5, 6, 9}, {2, 4, 8, 9}, {3, 8, 9, 11}, {2, 5, 8, 10}, {2, 3, 6, 10}, {2, 5, 9, 11}, {3, 5, 10, 13}, {3, 6, 9, 13}, {3, 5, 6, 11}, {6, 9, 11, 12}, {6, 7, 8, 11}, {3, 4, 6, 8}, {3, 4, 7, 10}, {4, 6, 10, 12}, {4, 8, 10, 13}, {3, 8, 10, 12}, {3, 7, 11, 12}, {2, 3, 12, 13}, {3, 5, 9, 12}, {6, 7, 12, 13}, {2, 5, 7, 12}, {5, 8, 12, 13}, {4, 7, 8, 12}, {2, 5, 6, 13}, {2, 3, 4, 5}, {2, 4, 6, 7}, {5, 6, 7, 10}, {2, 6, 8, 12}, {4, 5, 7, 13}, {3, 7, 8, 13}, {2, 8, 11, 13}]

theorem solution : Nonempty (SteinerSystem 14 4 3) :=
  steiner_of 14 4 3 91 fam (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
