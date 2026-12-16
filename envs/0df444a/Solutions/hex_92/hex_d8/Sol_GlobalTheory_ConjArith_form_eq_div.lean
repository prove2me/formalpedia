-- Prove2me | solution 1 for GlobalTheory.ConjArith.form_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:31:49.518358+00:00
-- url     : https://prove2.me/submissions/a8f03db4-133c-4ea3-91f5-78acd00db586

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_86.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionRatioDetermined
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjArith
theorem solution : ∀ (S : Type) (f f' : S → ℝ) (A : ℝ), 0 < A → (∀ s, ∃ n : ℤ, f' s = n) →
    (∀ k : ℕ, 0 < k → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ Nat.Coprime b k ∧ IsCoprime a (k : ℤ) ∧
      ∀ s, (∃ n : ℤ, (b : ℝ) / A * f s = n) ∧ ∃ n : ℤ, f' s - a * ((b : ℝ) / A * f s) = k * n) →
    (∃ s, f s ≠ 0 ∧ 0 < f s * f' s) → ∀ s, f' s = f s / A := by
  intro S f f' A hA hf' hk hex
  have core : ∀ (m n : S → ℤ), (∀ k : ℕ, 0 < k → ∃ a : ℤ, ∃ b : ℕ, Nat.Coprime b k ∧ IsCoprime a (k : ℤ) ∧
      ∀ s, (k : ℤ) ∣ n s - a * b * m s) → ∀ s₀, m s₀ ≠ 0 → 0 < m s₀ * n s₀ → ∀ s, n s = m s := by
    intro m n h s₀ hm hpos
    intro s
    have hn0 : n s₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
    obtain ⟨a, b, -, -, hk⟩ := h (m s₀).natAbs (Int.natAbs_pos.mpr hm)
    have d1 : m s₀ ∣ n s₀ := by
      have h3 := hk s₀
      rw [Int.natCast_natAbs, abs_dvd] at h3
      have h4 : m s₀ ∣ a * b * m s₀ := dvd_mul_left _ _
      have := dvd_add h3 h4
      rwa [sub_add_cancel] at this
    obtain ⟨a', b', hb', ha', hk'⟩ := h (n s₀).natAbs (Int.natAbs_pos.mpr hn0)
    have d2 : n s₀ ∣ m s₀ := by
      have h3 := hk' s₀
      rw [Int.natCast_natAbs, abs_dvd] at h3
      have h4 : n s₀ ∣ m s₀ * (a' * b') := by
        have := dvd_sub (dvd_refl (n s₀)) h3
        rw [sub_sub_cancel] at this
        rw [mul_comm]; exact this
      have hca : IsCoprime a' (n s₀) := ha'.of_isCoprime_of_dvd_right (Int.dvd_natAbs.mpr dvd_rfl)
      have hcb : IsCoprime (b' : ℤ) (n s₀) :=
        (Nat.isCoprime_iff_coprime.mpr hb').of_isCoprime_of_dvd_right (Int.dvd_natAbs.mpr dvd_rfl)
      exact (hca.mul_left hcb).symm.dvd_of_dvd_mul_right h4
    have heq : n s₀ = m s₀ := by
      have := Int.natAbs_eq_of_dvd_dvd d1 d2
      rcases Int.natAbs_eq_natAbs_iff.mp this with h5 | h5
      · exact h5.symm
      · rw [h5] at hpos; nlinarith [sq_nonneg (n s₀)]
    have hprop : n s * m s₀ - n s₀ * m s = 0 := by
      obtain ⟨c, d, -, -, hk2⟩ := h ((n s * m s₀ - n s₀ * m s).natAbs + 1) (Nat.succ_pos _)
      have hd : (((n s * m s₀ - n s₀ * m s).natAbs + 1 : ℕ) : ℤ) ∣ n s * m s₀ - n s₀ * m s := by
        have e : n s * m s₀ - n s₀ * m s = (n s - c * d * m s) * m s₀ - (n s₀ - c * d * m s₀) * m s := by ring
        have h6 := dvd_sub (dvd_mul_of_dvd_left (hk2 s) (m s₀)) (dvd_mul_of_dvd_left (hk2 s₀) (m s))
        rwa [← e] at h6
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      rw [Int.natAbs_natCast]
      omega
    rw [heq] at hprop
    have : (n s - m s) * m s₀ = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hm
    linarith
  obtain ⟨s₀, hs0, hpos⟩ := hex
  have hint : ∀ s, ∃ z : ℤ, f s / A = z := by
    obtain ⟨a1, b1, hb1, -, -, H1⟩ := hk 1 one_pos
    obtain ⟨a2, b2, hb2, hcop, -, H2⟩ := hk b1 hb1
    intro s
    obtain ⟨n1, h1⟩ := (H1 s).1
    obtain ⟨n2, h2⟩ := (H2 s).1
    have hg := Nat.gcd_eq_gcd_ab b2 b1
    rw [Nat.Coprime.gcd_eq_one hcop] at hg
    have hgR : (1 : ℝ) = (b2 : ℝ) * (Nat.gcdA b2 b1 : ℝ) + (b1 : ℝ) * (Nat.gcdB b2 b1 : ℝ) := by
      exact_mod_cast hg
    have e1 : (b1 : ℝ) * (f s / A) = n1 := by rw [← h1]; ring
    have e2 : (b2 : ℝ) * (f s / A) = n2 := by rw [← h2]; ring
    refine ⟨n2 * Nat.gcdA b2 b1 + n1 * Nat.gcdB b2 b1, ?_⟩
    push_cast
    rw [← e1, ← e2]
    linear_combination (f s / A) * hgR
  choose m hm using hint
  choose n hn using hf'
  have hcore := core m n (by
    intro k hk0
    obtain ⟨a, b, -, hb, ha, H⟩ := hk k hk0
    refine ⟨a, b, hb, ha, fun s => ?_⟩
    obtain ⟨z, hz⟩ := (H s).2
    refine ⟨z, ?_⟩
    have : ((n s - a * b * m s : ℤ) : ℝ) = ((k * z : ℤ) : ℝ) := by
      push_cast
      rw [← hn s, ← hm s, ← hz]
      ring
    exact_mod_cast this) s₀ (by
      intro h0
      have : f s₀ / A = 0 := by rw [hm s₀, h0]; simp
      exact hs0 (by
        rcases div_eq_zero_iff.mp this with h7 | h7
        · exact h7
        · exact absurd h7 hA.ne')) (by
      have : (0 : ℝ) < (m s₀ : ℝ) * (n s₀ : ℝ) := by
        rw [← hm s₀, ← hn s₀, div_mul_eq_mul_div]
        exact div_pos hpos hA
      exact_mod_cast this)
  intro s
  rw [hn s, hm s, hcore s]
