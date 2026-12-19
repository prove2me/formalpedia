-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_not_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:07:16.009333+00:00
-- url     : https://prove2.me/submissions/ad0b0729-f354-48b1-b93e-a2933be982b0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : Fin 2 → N.Path → ℝ := fun j ip =>
      if j = 0 then (if ip.2 = 0 then 1 else 0) else (if ip.2 = 2 then 0 else 1)
    let B : Fin 2 → ℝ := ![3 / 10, 1 / 5]
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      1 * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    (1 / 2 : ℝ) * ∑ j, ∑ ip, g j ip ^ 2 < 2 * 1 ∧
    ∀ xs : (Fin 2 → ℝ) → N.Flow,
      (∀ l : Fin 2 → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l) →
      ∀ lam : ℕ → Fin 2 → ℝ, lam 0 = 0 →
        (∀ k j, lam (k + 1) j =
          max 0 (lam k j + 1 / 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) →
        lam 1 0 = 1 / 60 ∧ lam 1 1 = 7 / 30 ∧ lam 2 0 = 0 := by
  intro N τ g B
  have f01 : (0 : Fin 3) ≠ 1 := by decide
  have f02 : (0 : Fin 3) ≠ 2 := by decide
  have f10 : (1 : Fin 3) ≠ 0 := by decide
  have f12 : (1 : Fin 3) ≠ 2 := by decide
  have f20 : (2 : Fin 3) ≠ 0 := by decide
  have f21 : (2 : Fin 3) ≠ 1 := by decide
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_three]
  have hsumP : ∀ f : Fin 3 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 + f 2 :=
    fun f => Fin.sum_univ_three f
  have hall : ∀ p : N.Path, p = ⟨(), 0⟩ ∨ p = ⟨(), 1⟩ ∨ p = ⟨(), 2⟩ := by
    rintro ⟨⟨⟩, q⟩; fin_cases q <;> simp
  have hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      1 * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x _ y _
    apply le_of_eq
    simp only [τ, one_mul]
    exact Finset.sum_congr rfl fun ip _ => by ring
  -- priced costs
  have hcost : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g) l x ⟨(), 0⟩ = x ⟨(), 0⟩ + l 0 + l 1 ∧
      Inst.pricedCost τ (Inst.constExt g) l x ⟨(), 1⟩ = x ⟨(), 1⟩ + l 1 ∧
      Inst.pricedCost τ (Inst.constExt g) l x ⟨(), 2⟩ = x ⟨(), 2⟩ := by
    intro l x
    refine ⟨?_, ?_, ?_⟩ <;> simp [Inst.pricedCost, Inst.constExt, τ, g, Fin.sum_univ_two, f01, f02, f10, f12, f20, f21] <;> ring
  have hG : ∀ x : N.Flow, Inst.totalExt (Inst.constExt g) 0 x = x ⟨(), 0⟩ ∧
      Inst.totalExt (Inst.constExt g) 1 x = x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
    intro x
    refine ⟨?_, ?_⟩ <;> simp [Inst.totalExt, Inst.constExt, g, hsum, f01, f02, f10, f12, f20, f21]
  -- a flow with equal priced costs on all paths is an equilibrium
  have hWE : ∀ (l : Fin 2 → ℝ) (x : N.Flow), (∀ ip, 0 ≤ x ip) →
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 →
      x ⟨(), 0⟩ + l 0 + l 1 = x ⟨(), 2⟩ → x ⟨(), 1⟩ + l 1 = x ⟨(), 2⟩ →
      x ∈ N.WE τ (Inst.constExt g) l := by
    intro l x hx0 hd h02 h12
    refine ⟨⟨hx0, fun i => ?_⟩, fun i p q _ => ?_⟩
    · cases i; rw [hsumP]; exact hd
    · cases i
      obtain ⟨c0, c1, c2⟩ := hcost l x
      have hc : ∀ r : Fin 3, Inst.pricedCost τ (Inst.constExt g) l x ⟨(), r⟩ = x ⟨(), 2⟩ := by
        intro r; fin_cases r
        · simpa [c0] using h02
        · simpa [c1] using h12
        · simpa [c2]
      rw [hc p, hc q]
  -- uniqueness of equilibria (strong monotonicity)
  have huniq : ∀ (l : Fin 2 → ℝ) (x y : N.Flow), x ∈ N.WE τ (Inst.constExt g) l →
      y ∈ N.WE τ (Inst.constExt g) l → y = x := by
    intro l x y hx hy
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ 1 one_pos hsm g l l x y hx hy).2
    simp only [sub_self, zero_mul, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, one_mul] at h
    have h0 : ∑ ip, (y ip - x ip) ^ 2 = 0 :=
      le_antisymm h (Finset.sum_nonneg fun ip _ => sq_nonneg _)
    funext ip
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ip _ => sq_nonneg _)).mp h0 ip
      (Finset.mem_univ ip)
    have := pow_eq_zero_iff two_ne_zero |>.mp this
    linarith
  let mk : ℝ → ℝ → ℝ → N.Flow := fun a b c ip =>
    if ip.2 = 0 then a else if ip.2 = 1 then b else c
  have hmk : ∀ a b c : ℝ, mk a b c ⟨(), 0⟩ = a ∧ mk a b c ⟨(), 1⟩ = b ∧ mk a b c ⟨(), 2⟩ = c := by
    intro a b c; simp [mk, f01, f02, f10, f12, f20, f21]
  have hmk0 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → ∀ ip, 0 ≤ mk a b c ip := by
    intro a b c ha hb hc ip
    rcases hall ip with rfl | rfl | rfl
    · rw [(hmk a b c).1]; exact ha
    · rw [(hmk a b c).2.1]; exact hb
    · rw [(hmk a b c).2.2]; exact hc
  refine ⟨hsm, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, hsum, g]; simp [f01, f02, f10, f12, f20, f21]; norm_num
  intro xs hxs lam h0 hstep
  -- round 0: price (0,0), flow (1/3,1/3,1/3)
  have hx0 : xs (lam 0) = mk (1 / 3) (1 / 3) (1 / 3) := by
    have hl : ∀ j, 0 ≤ lam 0 j := by intro j; rw [h0]; simp
    apply huniq (lam 0) _ _ _ (hxs _ hl)
    obtain ⟨a, b, c⟩ := hmk (1 / 3) (1 / 3) (1 / 3)
    apply hWE _ _ (hmk0 _ _ _ (by norm_num) (by norm_num) (by norm_num))
    · rw [a, b, c]; norm_num
    · rw [a, c, h0]; simp
    · rw [b, c, h0]; simp
  have hl10 : lam 1 0 = 1 / 60 := by
    rw [hstep 0 0, hx0, h0, (hG _).1, (hmk _ _ _).1]
    simp only [Pi.zero_apply, B]; norm_num
  have hl11 : lam 1 1 = 7 / 30 := by
    rw [hstep 0 1, hx0, h0, (hG _).2, (hmk _ _ _).1, (hmk _ _ _).2.1]
    simp only [Pi.zero_apply, B]; norm_num
  refine ⟨hl10, hl11, ?_⟩
  -- round 1: price (1/60, 7/30), flow (11/45, 47/180, 89/180)
  have hx1 : xs (lam 1) = mk (11 / 45) (47 / 180) (89 / 180) := by
    have hl : ∀ j, 0 ≤ lam 1 j := by
      intro j; fin_cases j
      · simp only [Fin.zero_eta]; rw [hl10]; norm_num
      · simp only [Fin.mk_one]; rw [hl11]; norm_num
    apply huniq (lam 1) _ _ _ (hxs _ hl)
    obtain ⟨a, b, c⟩ := hmk (11 / 45) (47 / 180) (89 / 180)
    apply hWE _ _ (hmk0 _ _ _ (by norm_num) (by norm_num) (by norm_num))
    · rw [a, b, c]; norm_num
    · rw [a, c, hl10, hl11]; norm_num
    · rw [b, c, hl11]; norm_num
  rw [hstep 1 0, hx1, hl10, (hG _).1, (hmk _ _ _).1]
  simp only [B]
  norm_num
