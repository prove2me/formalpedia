-- Prove2me | solution 2 for GlobalTheory.ConjArith.form_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:02:09.117667+00:00
-- url     : https://prove2.me/submissions/6145c57d-e138-4542-bd7f-68ea88b85428

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_86.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionRatioDetermined
import Theorems.hex_bd.hex_e2.Thm_GlobalTheory_ConjArith_int_of_coprime_denoms
import Theorems.hex_e7.hex_79.Thm_GlobalTheory_ConjArith_int_core
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
namespace GlobalTheory.ConjArith
theorem _root_.solution : ∀ (S : Type) (f f' : S → ℝ) (A : ℝ), 0 < A → (∀ s, ∃ n : ℤ, f' s = n) →
    (∀ k : ℕ, 0 < k → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ Nat.Coprime b k ∧ IsCoprime a (k : ℤ) ∧
      ∀ s, (∃ n : ℤ, (b : ℝ) / A * f s = n) ∧ ∃ n : ℤ, f' s - a * ((b : ℝ) / A * f s) = k * n) →
    (∃ s, f s ≠ 0 ∧ 0 < f s * f' s) → ∀ s, f' s = f s / A := by
  intro S f f' A hA hint hk hex
  have hF : ∀ s, ∃ n : ℤ, f s / A = n := by
    intro s
    apply int_of_coprime_denoms
    intro k hk0
    obtain ⟨a, b, hb, hc, -, hs⟩ := hk k hk0
    obtain ⟨n, hn⟩ := (hs s).1
    exact ⟨b, hb, hc, n, by rw [← hn]; ring⟩
  choose m hm using hF
  choose n hn using hint
  have hcore : ∀ k : ℕ, 0 < k → ∃ a : ℤ, ∃ b : ℕ, Nat.Coprime b k ∧ IsCoprime a (k : ℤ) ∧
      ∀ s, (k : ℤ) ∣ n s - a * b * m s := by
    intro k hk0
    obtain ⟨a, b, -, hc, ha, hs⟩ := hk k hk0
    refine ⟨a, b, hc, ha, fun s => ?_⟩
    obtain ⟨t, ht⟩ := (hs s).2
    refine ⟨t, ?_⟩
    have : ((n s - a * b * m s : ℤ) : ℝ) = ((k * t : ℤ) : ℝ) := by
      push_cast
      rw [← hn s, ← ht, ← hm s]; ring
    exact_mod_cast this
  obtain ⟨s₀, hf0, hpos⟩ := hex
  have hmR : ((m s₀ : ℤ) : ℝ) * (n s₀ : ℝ) = f s₀ * f' s₀ / A := by
    rw [← hm s₀, ← hn s₀]; ring
  have hposZ : 0 < m s₀ * n s₀ := by
    have : (0 : ℝ) < ((m s₀ * n s₀ : ℤ) : ℝ) := by
      push_cast; rw [hmR]; exact div_pos hpos hA
    exact_mod_cast this
  have hm0 : m s₀ ≠ 0 := by
    rintro h0; rw [h0, zero_mul] at hposZ; exact lt_irrefl _ hposZ
  intro s
  rw [hn s, hm s]
  exact_mod_cast int_core m n hcore s₀ hm0 hposZ s
end GlobalTheory.ConjArith
