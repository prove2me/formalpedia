-- Prove2me | solution 1 for Young.Hybrid.sum_r_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:48.291873+00:00
-- url     : https://prove2.me/submissions/5f895f97-11e6-485e-97eb-a573f6c4f088

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_0e.hex_34.Thm_Young_Hybrid_kCompl_mul_eq
import Theorems.hex_ec.hex_6e.Thm_Young_Hybrid_kPart_mul_eq
import Theorems.hex_3f.hex_5f.Thm_Young_Hybrid_kPart_mul_kCompl
import Theorems.hex_fe.hex_81.Thm_Young_Hybrid_mul_zCoef_eq
import Theorems.hex_b7.hex_57.Thm_Young_Hybrid_w_div_mul_eq_dual
import Theorems.hex_f9.hex_48.Thm_Young_Hybrid_w_eq_zero_of_notMem
import Theorems.hex_f1.hex_75.Thm_Young_Hybrid_zCoef_eq_zero
import Mathlib

/-!
# Primitive reduction of the `r`-sum in `O₊` (blueprint, Prop. 5.5, Steps 6–7)

For one pair `m₁ > m₂` (with `D = m₁ − m₂`) the detected `r`-sum of `O₊` is
`∑_r φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁) \bar χ(m₂) W(r)`, `W(r) = w(D/(krQ)) (D/kr) k`.

Write `K = kg`, `r = r₀ r₁` with `r₀ = r_K` `K`-smooth and `(r₁, K) = 1`. Then
* the character sum factors as `1[dkr₀] · 1[r₁]` (`charSum_split`), where
  `1[ℓ] = 1[(m₂, ℓ) = 1, m₁ ≡ m₂ (ℓ)]` (`indC`);
* `1[r₁]` is detected by the primitive characters `χ*` of conductor `c ∣ r₁` (`indC_eq_prim`);
* for fixed `r₀` and `χ*`, the sum over `r₁ = cs` is the `Z_{c, KM}` series with the dual
  weight, `M = m₁m₂` (`sum_r_eq_tsum`).

The result is `sum_r_prim_eq`.
-/

open Finset ArithmeticFunction
open scoped ComplexConjugate

namespace Young.Hybrid





theorem totient_ne_zero_complex {n : ℕ} (hn : n ≠ 0) : (n.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'



















end Young.Hybrid



open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The sum over `r₁ = cs` as a `Z_{c, KM}` series with the dual weight.** For `r₀`
`K`-smooth, `(c, KM) = 1` and `B ≥ 4D/(kQ)`, with `a = D/(k r₀ c Q)`:
`∑_{r : r_K = r₀, c ∣ r', (r', M) = 1} W(r)/φ(r') = (Qk/(4a))/φ(c) ∑_s zCoef_{c,KM}(s) w^♯(s/(2a))`. -/
theorem solution (w : YWeight) {Q D : ℝ} (hQ : 0 < Q) (hD : 0 < D) {k K M r₀ c B : ℕ}
    (hk : k ≠ 0) (hr₀0 : r₀ ≠ 0) (hr₀ : ∀ p, p.Prime → p ∣ r₀ → p ∣ K) (hc0 : c ≠ 0)
    (hcd : Nat.Coprime c (K * M)) (hB : 4 * D / (k * Q) ≤ B) :
    ∑ r ∈ Icc 1 B, (if kPart r K = r₀ ∧ c ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
        wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹ else 0) =
      ((Q * k / (4 * (D / (k * r₀ * c * Q))) : ℝ) : ℂ) / (c.totient : ℂ) *
        ∑' s : ℕ, zCoef c (K * M) s * (wDual w).w (s / (2 * (D / (k * r₀ * c * Q)))) := by
  set a := D / (k * r₀ * c * Q) with ha_def
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
  have hc' : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have ha : 0 < a := by positivity
  have h4a : 4 * a ≤ 4 * D / (k * Q) := by
    rw [ha_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ r₀ * c := by
      have : 1 ≤ r₀ * c := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hr₀0 hc0)
      exact_mod_cast this
    have hD4 : 0 ≤ 4 * D * (k * Q) := by positivity
    nlinarith
  -- the value at `r = r₀ c s`
  have hval : ∀ s : ℕ, s ≠ 0 → Nat.Coprime s (K * M) →
      (if kPart (r₀ * c * s) K = r₀ ∧ c ∣ kCompl (r₀ * c * s) K ∧
          Nat.Coprime (kCompl (r₀ * c * s) K) M then
        wInf w Q D k (r₀ * c * s) * ((kCompl (r₀ * c * s) K).totient : ℂ)⁻¹ else 0) =
        ((Q * k / (4 * a) : ℝ) : ℂ) / (c.totient : ℂ) *
          (zCoef c (K * M) s * (wDual w).w (s / (2 * a))) := by
    intro s hs hsd
    have hcs0 : c * s ≠ 0 := mul_ne_zero hc0 hs
    have hcsK : Nat.Coprime (c * s) K :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right_right hcd)
        (Nat.Coprime.coprime_mul_right_right hsd)
    have hcsM : Nat.Coprime (c * s) M :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left_right hcd)
        (Nat.Coprime.coprime_mul_left_right hsd)
    rw [mul_assoc r₀ c s, kPart_mul_eq hr₀0 hcs0 hr₀ hcsK, kCompl_mul_eq hr₀0 hcs0 hr₀ hcsK,
      if_pos ⟨rfl, dvd_mul_right c s, hcsM⟩]
    have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
    have hW : wInf w Q D k (r₀ * (c * s)) =
        ((Q * k * s * ((wDual w).w (s / (2 * a)) / (4 * a)) : ℝ) : ℂ) := by
      rw [← w_div_mul_eq_dual w ha hs']
      unfold wInf
      have e1 : D / (k * ((r₀ * (c * s) : ℕ) : ℝ)) / Q = a / s := by
        rw [ha_def]; push_cast; field_simp
      have e2 : D / (k * ((r₀ * (c * s) : ℕ) : ℝ)) * k = Q * k * s * (a / s ^ 2) := by
        rw [ha_def]; push_cast; field_simp
      rw [e1, e2]
      push_cast
      ring
    have hz := mul_zCoef_eq hc0 hs hsd
    have hφ : (((c * s).totient : ℕ) : ℂ)⁻¹ =
        (c : ℂ) / (c.totient : ℂ) * zCoef c (K * M) s / ((c * s : ℕ) : ℂ) := by
      rw [hz]
      have : ((c * s : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hcs0
      field_simp
    rw [hW, hφ]
    have hc0' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
    have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hφc := totient_ne_zero_complex hc0
    push_cast
    field_simp
  rw [tsum_eq_sum (s := Icc 1 B) fun s hs ↦ ?_, mul_sum]
  swap
  · rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    · have hsB : (B : ℝ) < s := by
        have : B < s := by
          by_contra h; push Not at h
          exact hs (mem_Icc.2 ⟨hs0, h⟩)
        exact_mod_cast this
      have : (s : ℝ) / (2 * a) ∉ Set.Ioo (1 / 4 : ℝ) 2 := fun h ↦ by
        have h2 := h.2
        rw [div_lt_iff₀ (by positivity)] at h2
        linarith
      rw [w_eq_zero_of_notMem (wDual w) this]; simp
  symm
  refine sum_bij_ne_zero (fun s _ _ ↦ r₀ * c * s) ?_ ?_ ?_ ?_
  · intro s hs hne
    have hs1 := (mem_Icc.1 hs).1
    have hw : (wDual w).w (s / (2 * a)) ≠ 0 := fun h ↦ hne (by simp [h])
    have h2 := ((wDual w).supp _ hw).2
    rw [div_lt_iff₀ (by positivity)] at h2
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero hr₀0 hc0) (by omega)),
      ?_⟩
    have : ((r₀ * c * s : ℕ) : ℝ) ≤ B := by
      have e : ((r₀ * c * s : ℕ) : ℝ) = r₀ * c * s := by push_cast; ring
      rw [e]
      have : (r₀ : ℝ) * c * s < r₀ * c * (2 * (2 * a)) := by
        have : (0 : ℝ) < r₀ * c := by positivity
        nlinarith
      have e4 : (r₀ : ℝ) * c * (2 * (2 * a)) = 4 * D / (k * Q) := by
        rw [ha_def]; field_simp; ring
      linarith
    exact_mod_cast this
  · intro s₁ _ _ s₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero hr₀0 hc0)) h
  · intro r hr hne
    have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
    have hcond : kPart r K = r₀ ∧ c ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M := by
      by_contra h; exact hne (if_neg h)
    obtain ⟨h1, ⟨m, hm⟩, h3⟩ := hcond
    have hre : r = r₀ * c * m := by
      rw [← kPart_mul_kCompl hr0 K, h1, hm, mul_assoc]
    have hm0 : m ≠ 0 := by rintro rfl; simp at hre; omega
    have hmd : Nat.Coprime m (K * M) := by
      have hk' : Nat.Coprime m K :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) (kCompl_coprime r K)
      have hM' : Nat.Coprime m M := Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) h3
      exact Nat.Coprime.mul_right hk' hM'
    have hmB : m ∈ Icc 1 B := by
      refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, le_trans ?_ (mem_Icc.1 hr).2⟩
      rw [hre]; exact Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (mul_ne_zero hr₀0 hc0))
    refine ⟨m, hmB, ?_, hre.symm⟩
    rw [← hval m hm0 hmd, ← hre]; exact hne
  · intro s _ hne
    have hs0 : s ≠ 0 := by rintro rfl; simp at hne
    have hsd : Nat.Coprime s (K * M) := by
      by_contra h; exact hne (by rw [zCoef_eq_zero hcd h]; simp)
    exact (hval s hs0 hsd).symm
