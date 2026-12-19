-- Prove2me | solution 1 for HotellingEq.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:42.169366+00:00
-- url     : https://prove2.me/submissions/41151e04-f57c-44d8-a254-e96fdc24c9a8

import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

open HotellingEq MeasureTheory

theorem solution : ∃ C : ℝ, ∀ {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ),
    1 ≤ Pc.card → 1 ≤ m →
      (VsetMulti V.μ (↑(PcR Pc) : Set ℝ) m).Finite ∧
      ((VsetMulti V.μ (↑(PcR Pc) : Set ℝ) m).ncard : ℝ) ≤ C * (Pc.card : ℝ) ^ 4 * (m : ℝ) ^ 3 := by
  refine ⟨32, ?_⟩
  intro R V Pc m hn hm
  let P := PcR Pc
  let L := insert (⊥ : WithBot ℝ) (P.image fun x : ℝ => (x : WithBot ℝ))
  let U := insert (⊤ : WithTop ℝ) (P.image fun x : ℝ => (x : WithTop ℝ))
  let N := Finset.range (m + 1)
  let T := P ×ˢ L ×ˢ U ×ˢ N ×ˢ N ×ˢ N
  let f : ℝ × WithBot ℝ × WithTop ℝ × ℕ × ℕ × ℕ → ℝ := fun (x,l,r,n,i,j) =>
    let a := lowerBd l x
    let b := upperBd x r
    (1 / (n : ℝ)) * (massOf V.μ (region a b) - i * atomBot V.μ a / ((i : ℝ) + n)
      - j * atomTop V.μ b / ((n : ℝ) + j))
  have sub : VsetMulti V.μ (↑P : Set ℝ) m ⊆ (↑(T.image f) : Set ℝ) := by
    rintro _ ⟨c, ⟨hc, hsum⟩, x, hx, rfl⟩
    have bound : ∀ y ∈ c.support, c y ∈ N := by
      intro y hy
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
      exact Finset.single_le_sum (f := fun z => c z) (fun z _ => Nat.zero_le _) hy
    obtain ⟨i, hi, ei, hl⟩ : ∃ i ∈ N, multBot c (leftNbr c.support x) = (i : ℝ) ∧
        leftNbr c.support x ∈ L := by
      cases h : leftNbr c.support x using WithBot.recBotCoe with
      | bot => exact ⟨0, by simp [N], by rw [Nat.cast_zero]; rfl, by simp [L]⟩
      | coe y =>
        have hy := (Finset.mem_filter.mp (Finset.mem_of_max h)).1
        exact ⟨c y, bound _ hy, rfl, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hc hy, rfl⟩)⟩
    obtain ⟨j, hj, ej, hr⟩ : ∃ j ∈ N, multTop c (rightNbr c.support x) = (j : ℝ) ∧
        rightNbr c.support x ∈ U := by
      cases h : rightNbr c.support x using WithTop.recTopCoe with
      | top => exact ⟨0, by simp [N], by rw [Nat.cast_zero]; rfl, by simp [U]⟩
      | coe y =>
        have hy := (Finset.mem_filter.mp (Finset.mem_of_min h)).1
        exact ⟨c y, bound _ hy, rfl, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hc hy, rfl⟩)⟩
    apply Finset.mem_image.mpr
    refine ⟨(x, leftNbr c.support x, rightNbr c.support x, c x, i, j), ?_, ?_⟩
    · simp only [T, Finset.mem_product]; exact ⟨hc hx, hl, hr, bound _ hx, hi, hj⟩
    · simp only [f, utilMulti, ei, ej]
  refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
  have hp : P.card ≤ Pc.card := Finset.card_image_le
  have hl : L.card ≤ 2 * Pc.card := by
    apply (Finset.card_insert_le _ _).trans
    exact (Nat.add_le_add_right Finset.card_image_le 1).trans (by omega)
  have hu : U.card ≤ 2 * Pc.card := by
    apply (Finset.card_insert_le _ _).trans
    exact (Nat.add_le_add_right Finset.card_image_le 1).trans (by omega)
  have hN : N.card ≤ 2 * m := by simp [N]; omega
  have ht : T.card ≤ Pc.card ^ 2 * ((2 * Pc.card) * ((2 * Pc.card) * ((2*m) * ((2*m) * (2*m))))) := by
    simp only [T, Finset.card_product]
    exact Nat.mul_le_mul (hp.trans (by nlinarith)) (Nat.mul_le_mul hl (Nat.mul_le_mul hu
      (Nat.mul_le_mul hN (Nat.mul_le_mul hN hN))))
  have h := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  have hh := h.trans (Finset.card_image_le.trans ht)
  rw [show (32 : ℝ) * (Pc.card : ℝ) ^ 4 * (m : ℝ) ^ 3 =
    (Pc.card : ℝ) ^ 2 * ((2 * Pc.card) * ((2 * Pc.card) * ((2*m) * ((2*m) * (2*(m : ℝ)))))) by ring]
  exact_mod_cast hh
