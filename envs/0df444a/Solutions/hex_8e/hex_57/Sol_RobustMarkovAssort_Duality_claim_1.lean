-- Prove2me | solution 1 for RobustMarkovAssort.Duality.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:48.91564+00:00
-- url     : https://prove2.me/submissions/b7cb4815-2a34-49a9-a511-ce4d3a5e7591

import Definitions.hex_35.hex_71.Def_RobustMarkovAssort_Duality_GeneralPrograms

open RobustMarkovAssort.Duality

theorem solution {n : ℕ} {α : Type*} (G : GeneralModel n α)
    (h3 : Assumption3 G) (h4 : Assumption4 G)
    (h5 : Assumption5 G) (h6 : Assumption6 G) (S : Assortment n) :
    ∃! v : Vec n, SeparatedBalance G S v := by
  classical
  -- Existence is immediate from the least-value part of Assumption 6.
  rcases h6 S with ⟨_, z, hzJoint, hzSep⟩
  rcases hzSep.1 with ⟨v, hvSB, _⟩
  refine ⟨v, hvSB, ?_⟩

  -- Uniqueness via the monotone fixed-point map and a maximum-difference argument.
  have hle : ∀ (a b : Vec n), SeparatedBalance G S a →
      SeparatedBalance G S b → ∀ i, a i ≤ b i := by
    intro a b ha hb i
    by_contra hnot
    push_neg at hnot

    let Dset : Finset ℝ := Finset.univ.image (fun j : Fin n => a j - b j)
    have hDne : Dset.Nonempty :=
      ⟨a i - b i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    let D : ℝ := Dset.max' hDne

    have hmemD : D ∈ Dset := Finset.max'_mem Dset hDne
    obtain ⟨k, _, hkD⟩ := Finset.mem_image.mp hmemD

    have hDi : a i - b i ≤ D := by
      simpa [D] using
        Finset.le_max' Dset (a i - b i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

    have hDpos : 0 < D := lt_of_lt_of_le (sub_pos.mpr hnot) hDi

    have hmax : ∀ j, a j - b j ≤ D := by
      intro j
      simpa [D] using
        Finset.le_max' Dset (a j - b j)
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

    -- The maximizing coordinate is outside S, because coordinates in S are fixed.
    have hkS : k ∉ S := by
      intro hkSin
      have hak : a k = G.r k := ha.1 k hkSin
      have hbk : b k = G.r k := hb.1 k hkSin
      have hzero : a k - b k = 0 := by rw [hak, hbk]; ring
      linarith only [hkD, hzero, hDpos]

    -- Row-minimality at the smaller solution and the upper bound at the larger one.
    have hRa : RowMin G a k (a k) := ha.2 k hkS
    have hRb : RowMin G b k (b k) := hb.2 k hkS
    unfold RowMin MinValue at hRa hRb

    obtain ⟨u, huU, hub⟩ := hRb.1
    dsimp only at hub
    have ha_le : a k ≤ rowExpression G u a k := hRa.2 ⟨u, huU, rfl⟩
    have hD_le_expr :
        a k - b k ≤ rowExpression G u a k - rowExpression G u b k := by
      rw [hub]
      linarith

    obtain ⟨hdiag, hoff, hrowpos⟩ := h4 u huU
    have hAkk_pos : 0 < G.A u k k := hdiag k

    -- Difference of row expressions is the nonnegative-coefficient affine error.
    have hrow_diff :
        rowExpression G u a k - rowExpression G u b k =
          ∑ j ∈ Finset.univ.erase k,
            (-G.A u k j / G.A u k k) * (a j - b j) := by
      unfold rowExpression
      calc
        ((∑ j ∈ Finset.univ.erase k,
              (-G.A u k j / G.A u k k) * a j) +
            G.b u k / G.A u k k) -
          ((∑ j ∈ Finset.univ.erase k,
              (-G.A u k j / G.A u k k) * b j) +
            G.b u k / G.A u k k)
            = (∑ j ∈ Finset.univ.erase k,
                  (-G.A u k j / G.A u k k) * a j) -
                (∑ j ∈ Finset.univ.erase k,
                  (-G.A u k j / G.A u k k) * b j) := by
              ring
        _ = ∑ j ∈ Finset.univ.erase k,
              ((-G.A u k j / G.A u k k) * a j -
                (-G.A u k j / G.A u k k) * b j) := by
              rw [← Finset.sum_sub_distrib]
        _ = ∑ j ∈ Finset.univ.erase k,
              (-G.A u k j / G.A u k k) * (a j - b j) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring

    -- Total influence coefficients are strictly below one.
    let T : ℝ := ∑ j ∈ Finset.univ.erase k, G.A u k j
    have hsum_split : (∑ j, G.A u k j) = G.A u k k + T := by
      dsimp [T]
      simpa only [add_comm] using
        (Finset.sum_erase_add Finset.univ (fun j => G.A u k j) (Finset.mem_univ k)).symm

    have hcsum_eq :
        (∑ j ∈ Finset.univ.erase k, (-G.A u k j / G.A u k k)) =
          1 - (∑ j, G.A u k j) / G.A u k k := by
      calc
        (∑ j ∈ Finset.univ.erase k, (-G.A u k j / G.A u k k))
            = (∑ j ∈ Finset.univ.erase k, -G.A u k j) /
                G.A u k k := by
              rw [Finset.sum_div]
        _ = (-(∑ j ∈ Finset.univ.erase k, G.A u k j)) /
                G.A u k k := by
              rw [Finset.sum_neg_distrib]
        _ = (-T) / G.A u k k := by
              rfl
        _ = 1 - (G.A u k k + T) / G.A u k k := by
              field_simp [ne_of_gt hAkk_pos] <;> ring
        _ = 1 - (∑ j, G.A u k j) / G.A u k k := by
              rw [hsum_split]

    have hcsum_lt :
        (∑ j ∈ Finset.univ.erase k, (-G.A u k j / G.A u k k)) < 1 := by
      rw [hcsum_eq]
      have hpos : 0 < (∑ j, G.A u k j) / G.A u k k :=
        div_pos (hrowpos k) hAkk_pos
      linarith

    -- Bound the affine error by (sum of coefficients) * D.
    have hsum_le :
        (∑ j ∈ Finset.univ.erase k,
            (-G.A u k j / G.A u k k) * (a j - b j)) ≤
          ∑ j ∈ Finset.univ.erase k,
            (-G.A u k j / G.A u k k) * D := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left (hmax j)
      apply div_nonneg
      · linarith [hoff k j (Ne.symm (Finset.mem_erase.mp hj).1)]
      · exact le_of_lt (hdiag k)

    have hlt : a k - b k < D := by
      calc
        a k - b k
            ≤ rowExpression G u a k - rowExpression G u b k := hD_le_expr
        _ = ∑ j ∈ Finset.univ.erase k,
              (-G.A u k j / G.A u k k) * (a j - b j) := hrow_diff
        _ ≤ ∑ j ∈ Finset.univ.erase k,
              (-G.A u k j / G.A u k k) * D := hsum_le
        _ = (∑ j ∈ Finset.univ.erase k,
              (-G.A u k j / G.A u k k)) * D := by
              rw [Finset.sum_mul]
        _ < 1 * D := mul_lt_mul_of_pos_right hcsum_lt hDpos
        _ = D := by ring

    linarith

  -- Apply the coordinatewise comparison in the two possible directions.
  intro w hwSB
  funext i
  exact le_antisymm (hle w v hwSB hvSB i) (hle v w hvSB hwSB i)
