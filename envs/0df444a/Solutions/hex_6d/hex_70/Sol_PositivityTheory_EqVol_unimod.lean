-- Prove2me | solution 1 for PositivityTheory.EqVol.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:50:45.224943+00:00
-- url     : https://prove2.me/submissions/411fb7ee-fc3f-408e-94a6-71d036e46780

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Theorems.hex_6f.hex_36.Thm_PositivityTheory_EqVol_conjBy_mul
import Theorems.hex_03.hex_9d.Thm_PositivityTheory_EqVol_relIndex_conjBy
import Theorems.hex_69.hex_be.Thm_PositivityTheory_EqVol_conjBy_eq_of
import Theorems.hex_66.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_ratUnit_eq_one_of_divisible
import Theorems.hex_b4.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_relIndex_ratio_cocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]
namespace PositivityTheory.EqVol
theorem _root_.solution (S Γ K : Subgroup G) (hc : ∀ g : G, K.relIndex (conjBy g K) ≠ 0 ∧ (conjBy g K).relIndex K ≠ 0)
    (hS : ∀ s ∈ S, ∃ γ ∈ Γ, ∃ k ∈ K, s = γ * k)
    (hΓ : Γ ≤ Subgroup.closure {x : G | ∀ n : ℕ, 0 < n → ∃ y : G, y ^ n = x})
    (hp : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ z ∈ Subgroup.center G, ∃ s ∈ S, g ^ n = z * s) (g : G) :
    K.relIndex (conjBy g K) = (conjBy g K).relIndex K := by
  let f : G → ℚ := fun g => ((conjBy g K).relIndex K : ℚ) / (K.relIndex (conjBy g K) : ℚ)
  have hpos : ∀ g, 0 < f g := fun g =>
    div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hc g).2)) (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hc g).1))
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    have h := (GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_ratio_cocycle G K (conjBy a K) (conjBy a (conjBy b K)) (hc a).1 (hc a).2
      (by rw [relIndex_conjBy]; exact (hc b).1) (by rw [relIndex_conjBy]; exact (hc b).2)).2.2
    rw [relIndex_conjBy, relIndex_conjBy, ← conjBy_mul] at h
    have h' := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at h'
    have e1 : (K.relIndex (conjBy a K) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hc a).1
    have e2 : (K.relIndex (conjBy b K) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hc b).1
    have e3 : (K.relIndex (conjBy (a * b) K) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hc (a * b)).1
    simp only [f]
    field_simp
    linear_combination -h'
  let c : G →* ℚˣ := MonoidHom.mk' (fun g => Units.mk0 (f g) (hpos g).ne') fun a b => Units.ext (hmul a b)
  have h1 : ∀ x, conjBy x K = K → c x = 1 := by
    intro x hx
    refine Units.ext ?_
    show f x = 1
    simp only [f, hx, Subgroup.relIndex_self]
    norm_num
  have hK : ∀ k ∈ K, c k = 1 := fun k hk => h1 k (conjBy_eq_of fun x =>
    ⟨fun hx => K.mul_mem (K.mul_mem hk hx) (K.inv_mem hk), fun hx => by
      simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hk) hx) hk⟩)
  have hZ : ∀ z ∈ Subgroup.center G, c z = 1 := fun z hz => h1 z (conjBy_eq_of fun x => by
    rw [← Subgroup.mem_center_iff.1 hz x, mul_inv_cancel_right])
  have hG : ∀ γ ∈ Γ, c γ = 1 := by
    intro γ hγ
    have : Subgroup.closure {x : G | ∀ n : ℕ, 0 < n → ∃ y : G, y ^ n = x} ≤ c.ker := by
      rw [Subgroup.closure_le]
      intro x hx
      refine GlobalTheory.CompanionTheory.Ar.Cmp.ratUnit_eq_one_of_divisible (c x) fun n hn => ?_
      obtain ⟨y, hy⟩ := hx n hn
      exact ⟨c y, by rw [← map_pow, hy]⟩
    exact this (hΓ hγ)
  obtain ⟨n, hn, z, hz, s, hs, e⟩ := hp g
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hS s hs
  have h2 : c g ^ n = 1 := by rw [← map_pow, e, map_mul, map_mul, hZ z hz, hG γ hγ, hK k hk]; simp
  have h3 : f g ^ n = 1 := by
    have := congrArg Units.val h2
    rwa [Units.val_pow_eq_pow_val] at this
  have h4 : f g = 1 := (pow_eq_one_iff_of_nonneg (hpos g).le hn.ne').1 h3
  have e1 : (K.relIndex (conjBy g K) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hc g).1
  exact_mod_cast ((div_eq_one_iff_eq e1).1 h4).symm
end PositivityTheory.EqVol
