-- Prove2me | solution 1 for MultiSpinCounting.Positive.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:19.36692+00:00
-- url     : https://prove2.me/submissions/6f9d0fa9-f6e5-4885-a3aa-0ada61dfe197

import Mathlib
import Theorems.hex_c1.hex_53.Thm_MultiSpinCounting_Positive_self_reduction
import Theorems.hex_af.hex_4e.Thm_MultiSpinCounting_Positive_soundness
import Theorems.hex_38.hex_32.Thm_MultiSpinCounting_Positive_corollary_4_4
import Theorems.hex_a1.hex_44.Thm_MultiSpinCounting_Positive_machine_estimate

namespace MSCMain
open MultiSpinCounting.Positive OnlineCRS.Combine

theorem inv_le_invScale {ε : ℚ} (hε : 0 < ε) : ((1 / ε : ℚ) : ℝ) ≤ (invScale ε : ℝ) := by
  have hnum : 0 < ε.num := Rat.num_pos.mpr hε
  set p := ε.num.natAbs with hp
  have hpz : (p : ℤ) = ε.num := Int.natAbs_of_nonneg hnum.le
  have hp0 : 0 < p := by omega
  have hcast : ((1 / ε : ℚ) : ℝ) = (ε.den : ℝ) / (p : ℝ) := by
    have e1 : (ε : ℝ) = (ε.num : ℝ) / (ε.den : ℝ) := by
      rw [Rat.cast_def]
    have e2 : (ε.num : ℝ) = (p : ℝ) := by rw [← hpz]; norm_cast
    push_cast; rw [e1, e2]; field_simp
  rw [hcast]; unfold invScale
  have hdm := Nat.lt_div_mul_add (a := ε.den) hp0
  rw [div_le_iff₀ (by exact_mod_cast hp0)]
  have : (ε.den : ℝ) < ((ε.den / p : ℕ) : ℝ) * p + p := by exact_mod_cast hdm
  push_cast; nlinarith

theorem log_le_size (m : ℕ) (hm : 0 < m) : Real.log m ≤ Nat.size m * Real.log 2 := by
  have h := Nat.lt_size_self m
  have : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.size m) := by exact_mod_cast h.le
  calc Real.log m ≤ Real.log ((2 : ℝ) ^ Nat.size m) :=
        Real.log_le_log (by exact_mod_cast hm) this
    _ = Nat.size m * Real.log 2 := by rw [Real.log_pow]

theorem exp_half_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (x / 2) ≤ 1 + x := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (show (0 : ℝ) ≤ 1 - x by linarith) h0 (show (1 - x) + x = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have he : Real.exp (1 / 2) ≤ 2 := by
    have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9; linarith
    nlinarith [Real.exp_pos (1 / 2)]
  have : x * (1 / 2) = x / 2 := by ring
  rw [this] at hc
  nlinarith

/-- Main arithmetic: a natural constant dominating the depth (4.6) at accuracy `ε/(2n)`. -/
theorem exists_cR (K α D c : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α) (hD : 1 ≤ D) (hc : 0 < c)
    (hDc : D * c < 1) :
    ∃ cR : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℚ, 0 < ε → ε < 1 →
      accuracyDepth n K α D c ((ε : ℝ) / (2 * n)) ≤ depthOf cR n ε := by
  set M := max 1 (4 * Real.artanh c)
  have hM : 1 ≤ M := le_max_left _ _
  have hρ0 : 0 < D * c := by positivity
  have hlρ : 0 < Real.log (1 / (D * c)) := by
    apply Real.log_pos; rw [one_div]; exact one_lt_inv₀ hρ0 |>.mpr hDc
  set A := Real.log (8 * K * D * M) / Real.log (1 / (D * c))
  set B := (α + 2) * Real.log 2 / Real.log (1 / (D * c))
  have hA : 0 ≤ A := by
    apply div_nonneg _ hlρ.le; apply Real.log_nonneg
    have h1 : 1 ≤ K * D := by nlinarith
    have h2 : 1 ≤ K * D * M := by nlinarith
    linarith
  have hB : 0 ≤ B := by
    apply div_nonneg _ hlρ.le; have := Real.log_pos (by norm_num : (1:ℝ) < 2); nlinarith
  refine ⟨⌈A + B⌉₊ + 1, fun n hn ε hε hε1 => ?_⟩
  unfold accuracyDepth depthOf sizeParam
  apply Nat.ceil_le.mpr
  set s1 := Nat.size n
  set s2 := Nat.size (invScale ε)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hinv := inv_le_invScale hε
  have hinvpos : 0 < invScale ε := by unfold invScale; exact Nat.succ_pos _
  have hl1 := log_le_size n hn
  have hl2 := log_le_size (invScale ε) hinvpos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the argument of the logarithm
  have harg : 4 * K * (n : ℝ) ^ α * D * M / ((ε : ℝ) / (2 * n)) =
      (8 * K * D * M) * ((n : ℝ) ^ α * n) * (1 / (ε : ℝ)) := by
    field_simp; ring
  have hpos1 : 0 < 8 * K * D * M := by positivity
  have hlogarg : Real.log (4 * K * (n : ℝ) ^ α * D * M / ((ε : ℝ) / (2 * n))) ≤
      Real.log (8 * K * D * M) + (α + 1) * (s1 * Real.log 2) + s2 * Real.log 2 := by
    have elog : Real.log ((8 * K * D * M) * ((n : ℝ) ^ α * n) * (1 / (ε : ℝ))) =
        Real.log (8 * K * D * M) + (α * Real.log n + Real.log n) + Real.log (1 / (ε : ℝ)) := by
      rw [Real.log_mul (x := (8 * K * D * M) * ((n : ℝ) ^ α * n)) (by positivity) (by positivity),
        Real.log_mul (x := 8 * K * D * M) (by positivity) (by positivity),
        Real.log_mul (x := (n : ℝ) ^ α) (by positivity) (by positivity), Real.log_rpow hn']
    rw [harg, elog]
    have h1e : Real.log (1 / (ε : ℝ)) ≤ Real.log (invScale ε) := by
      apply Real.log_le_log (by positivity); simpa using hinv
    have : α * Real.log n ≤ α * (s1 * Real.log 2) := mul_le_mul_of_nonneg_left hl1 hα
    nlinarith
  have hs1 : (0 : ℝ) ≤ s1 := by positivity
  have hs2 : (0 : ℝ) ≤ s2 := by positivity
  rw [div_le_iff₀ hlρ]
  have hceil : A + B ≤ (⌈A + B⌉₊ : ℝ) := Nat.le_ceil _
  have key : Real.log (8 * K * D * M) + (α + 1) * (s1 * Real.log 2) + s2 * Real.log 2 ≤
      (A + B) * ((s1 : ℝ) + s2 + 1) * Real.log (1 / (D * c)) := by
    have eA : A * Real.log (1 / (D * c)) = Real.log (8 * K * D * M) := by
      simp only [A]; field_simp
    have eB : B * Real.log (1 / (D * c)) = (α + 2) * Real.log 2 := by
      simp only [B]; field_simp
    have : (A + B) * ((s1 : ℝ) + s2 + 1) * Real.log (1 / (D * c)) =
        A * Real.log (1 / (D * c)) * (s1 + s2 + 1) + B * Real.log (1 / (D * c)) * (s1 + s2 + 1) := by
      ring
    rw [this, eA, eB]
    have hL8 : 0 ≤ Real.log (8 * K * D * M) := by
      apply Real.log_nonneg
      have h1 : 1 ≤ K * D := by nlinarith
      have h2 : 1 ≤ K * D * M := by nlinarith
      linarith
    nlinarith [mul_nonneg hL8 (add_nonneg hs1 hs2), mul_nonneg (mul_nonneg hα hs2) hlog2.le,
      mul_nonneg hs1 hlog2.le, mul_nonneg hα hlog2.le, mul_nonneg hs2 hlog2.le]
  calc Real.log (4 * K * (n : ℝ) ^ α * D * M / ((ε : ℝ) / (2 * n)))
      ≤ (A + B) * ((s1 : ℝ) + s2 + 1) * Real.log (1 / (D * c)) := hlogarg.trans key
    _ ≤ ((⌈A + B⌉₊ + 1 : ℕ) : ℝ) * ((s1 + s2 + 1 : ℕ) : ℝ) * Real.log (1 / (D * c)) := by
        apply mul_le_mul_of_nonneg_right _ hlρ.le
        push_cast
        apply mul_le_mul _ le_rfl (by positivity) (by positivity)
        linarith
    _ = _ := by push_cast; ring

theorem exists_cP (K α D c : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α) (hD : 1 ≤ D) (hc : 0 < c)
    (hDc : D * c < 1) :
    ∃ cP : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℚ, 0 < ε → ε < 1 →
      accuracyPrecision n K α D c ((ε : ℝ) / (2 * n)) ≤ precOf cP n ε := by
  have h1ρ : 0 < 1 - D * c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := Real.log (64 * K * D / (1 - D * c)) / Real.log 2
  have hA : 0 ≤ A := by
    apply div_nonneg _ hlog2.le; apply Real.log_nonneg
    rw [le_div_iff₀ h1ρ]; nlinarith
  refine ⟨⌈A + α + 1⌉₊ + 1, fun n hn ε hε hε1 => ?_⟩
  unfold accuracyPrecision precOf sizeParam
  apply max_le (by omega)
  have hle : ⌈Real.log (32 * K * (n : ℝ) ^ α * D / ((ε : ℝ) / (2 * n) * (1 - D * c))) /
      Real.log 2⌉₊ ≤ (⌈A + α + 1⌉₊ + 1) * (Nat.size n + Nat.size (invScale ε) + 1) := by
    apply Nat.ceil_le.mpr
    set s1 := Nat.size n
    set s2 := Nat.size (invScale ε)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
    have hinv := inv_le_invScale hε
    have hinvpos : 0 < invScale ε := by unfold invScale; exact Nat.succ_pos _
    have hl1 := log_le_size n hn
    have hl2 := log_le_size (invScale ε) hinvpos
    have harg : 32 * K * (n : ℝ) ^ α * D / ((ε : ℝ) / (2 * n) * (1 - D * c)) =
        (64 * K * D / (1 - D * c)) * ((n : ℝ) ^ α * n) * (1 / (ε : ℝ)) := by
      field_simp; ring
    have hpos1 : 0 < 64 * K * D / (1 - D * c) := by positivity
    have elog : Real.log ((64 * K * D / (1 - D * c)) * ((n : ℝ) ^ α * n) * (1 / (ε : ℝ))) =
        Real.log (64 * K * D / (1 - D * c)) + (α * Real.log n + Real.log n) + Real.log (1 / (ε : ℝ)) := by
      rw [Real.log_mul (x := (64 * K * D / (1 - D * c)) * ((n : ℝ) ^ α * n)) (by positivity) (by positivity),
        Real.log_mul (x := 64 * K * D / (1 - D * c)) (by positivity) (by positivity),
        Real.log_mul (x := (n : ℝ) ^ α) (by positivity) (by positivity), Real.log_rpow hn']
    rw [harg, elog, div_le_iff₀ hlog2]
    have h1e : Real.log (1 / (ε : ℝ)) ≤ Real.log (invScale ε) := by
      apply Real.log_le_log (by positivity); simpa using hinv
    have hα1 : α * Real.log n ≤ α * (s1 * Real.log 2) := mul_le_mul_of_nonneg_left hl1 hα
    have eA : A * Real.log 2 = Real.log (64 * K * D / (1 - D * c)) := by
      simp only [A]; field_simp
    have hceil : A + α + 1 ≤ (⌈A + α + 1⌉₊ : ℝ) := Nat.le_ceil _
    have hs1 : (0 : ℝ) ≤ s1 := by positivity
    have hs2 : (0 : ℝ) ≤ s2 := by positivity
    push_cast
    have : (A + α + 1) * ((s1 : ℝ) + s2 + 1) * Real.log 2 ≤
        ((⌈A + α + 1⌉₊ : ℝ) + 1) * ((s1 : ℝ) + s2 + 1) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hlog2.le
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    nlinarith [mul_nonneg (mul_nonneg hα hs2) hlog2.le, mul_nonneg hs1 hlog2.le,
      mul_nonneg hα hlog2.le, mul_nonneg hs2 hlog2.le, mul_nonneg (mul_nonneg hA hs1) hlog2.le,
      mul_nonneg (mul_nonneg hA hs2) hlog2.le]
  omega

theorem real_outerPinned {n q : ℕ} (Φ : Instance n q ℚ) (σ : Fin n → Fin q) (j : ℕ) :
    realInstance (outerPinned Φ σ j) = outerPinned (realInstance Φ) σ j := by
  unfold realInstance outerPinned
  simp

end MSCMain

open MultiSpinCounting.Positive OnlineCRS.Combine MSCMain in
theorem solution (q : ℕ) (hq : 3 ≤ q) (K α D c : ℝ)
    (hK : 1 ≤ K) (hα : 0 ≤ α) (hD : 1 ≤ D) (hc : 0 < c) (hDc : D*c < 1) :
    ∃ (C : ℕ) (M : BitMachine), 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (Φ : Instance n q ℚ),
        Φ.active = Finset.univ → IsPositive Φ → WalkBound Φ n K α D →
        (∀ e ∈ edges Φ, cB ((realInstance Φ).interaction e.1 e.2) ≤ c) →
        ∀ ε : ℚ, 0 < ε → ε < 1 →
        ∃ (Zhat : ℚ) (m : ℕ),
          (m : ℝ) ≤ (((n : ℝ) + (encInstance Φ).length + (encRat ε).length) / (ε : ℝ)) ^ C ∧
          Runs M (inputEncoding Φ ε) (encRat Zhat) m ∧
          partition (realInstance Φ) ≤ (Zhat : ℝ) ∧
          (Zhat : ℝ) ≤ (1 + (ε : ℝ)) * partition (realInstance Φ) := by
  obtain ⟨cR, hcR⟩ := exists_cR K α D c hK hα hD hc hDc
  obtain ⟨cP, hcP⟩ := exists_cP K α D c hK hα hD hc hDc
  obtain ⟨C, M, hC, hM⟩ := machine_estimate q hq K α D hK hα hD cR cP
  refine ⟨C, M, hC, fun n hn Φ hfull hpos hwalk hcoef ε hε hε1 => ?_⟩
  obtain ⟨Zhat, m, hZ, hm, hrun⟩ := hM n hn Φ hfull hpos hwalk ε hε hε1
  refine ⟨Zhat, m, hm, hrun, ?_⟩
  set a0 : Fin q := ⟨0, by omega⟩
  set σ : Fin n → Fin q := fun _ => a0
  set R := depthOf cR n ε
  set P := precOf cP n ε
  have hP3 : 3 ≤ P := by simp only [P, precOf]; omega
  set ε' : ℝ := (ε : ℝ) / (2 * n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε1r : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the real instance
  set Φr := realInstance Φ
  have hposr : IsPositive Φr := by
    obtain ⟨h1, h2⟩ := hpos
    refine ⟨fun u hu a => by simpa [Φr, realInstance] using h1 u hu a, fun u hu v hv hadj => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h2 u hu v hv hadj
    refine ⟨fun a b => by simpa [Φr, realInstance] using g1 a b,
      fun a b => by simp [Φr, realInstance, g2 a b], fun a b => by simp [Φr, realInstance, g3 a b]⟩
  obtain ⟨hSR, hsaw⟩ := self_reduction (by omega) Φr (by simpa [Φr, realInstance] using hfull)
    hposr σ
  -- per-vertex facts
  set Ψ : Fin n → Instance n q ℚ := fun j => outerPinned Φ σ j.val
  set μ : Fin n → ℝ := fun j => marginal (outerPinned Φr σ j.val) j (σ j)
  set ℓ : Fin n → ℝ := fun j => lowMarg P R (Ψ j) j a0
  have hΨpos : ∀ j, IsPositive (Ψ j) := by
    intro j
    obtain ⟨h1, h2⟩ := hpos
    refine ⟨fun u hu a => ?_, fun u hu v hv hadj => ?_⟩
    · simp only [Ψ, outerPinned, Finset.mem_filter] at hu ⊢
      apply mul_pos (h1 u hu.1 a)
      apply Finset.prod_pos
      intro w hw
      simp only [Finset.mem_filter] at hw
      exact (h2 w hw.1 u hu.1 hw.2.2).1 _ _
    · simp only [Ψ, outerPinned, Finset.mem_filter] at hu hv ⊢
      exact h2 u hu.1 v hv.1 hadj
  have hjact : ∀ j : Fin n, j ∈ (Ψ j).active := by
    intro j; simp [Ψ, outerPinned, hfull]
  have hμeq : ∀ j, μ j = marginal (realInstance (Ψ j)) j a0 := by
    intro j; simp only [μ, Ψ, real_outerPinned]; rfl
  have hwalkj : ∀ j : Fin n, WalkBound (Ψ j) n K α D := by
    intro j l
    have h1 := hsaw j.val l
    have h2 := hwalk l
    have : (sawMax (Ψ j) l : ℝ) ≤ sawMax Φ l := by
      have e1 : sawMax (Ψ j) l = sawMax (outerPinned Φr σ j.val) l := rfl
      have e2 : sawMax Φ l = sawMax Φr l := rfl
      rw [e1, e2]; exact_mod_cast h1
    exact this.trans h2
  have hcoefj : ∀ j : Fin n, ∀ e ∈ edges (Ψ j), cB ((realInstance (Ψ j)).interaction e.1 e.2) ≤ c := by
    classical
    intro j e he
    apply hcoef e
    unfold edges at he ⊢
    rw [Finset.mem_filter, Finset.mem_product] at he ⊢
    have h1 := he.1.1
    have h2 := he.1.2
    simp only [Ψ, outerPinned, Finset.mem_filter] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, he.2⟩
  -- bounds on ℓ j
  have hbounds : ∀ j : Fin n, Real.exp (-ε') * μ j ≤ ℓ j ∧ ℓ j ≤ μ j ∧ 0 < μ j := by
    intro j
    obtain ⟨hwd, -, hmem⟩ := soundness hq (Ψ j) (hΨpos j) P R hP3 j (hjact j)
    obtain ⟨-, -, hacc⟩ := corollary_4_4 hq n hn K α D c hK hα hD hc hDc (Ψ j) (hΨpos j)
      (hwalkj j) (hcoefj j) j (hjact j) R P hP3
    have hacc' := hacc ε' hε' hε'1 R P (hcR n hn ε hε hε1) (hcP n hn ε hε hε1)
    obtain ⟨hne, -, hposz, -⟩ := hwd
    have hμmem : (fun a => marginal (realInstance (Ψ j)) j a) ∈ polytope P R (Ψ j) j := hmem
    have hμpos : 0 < μ j := by rw [hμeq]; exact hposz _ hμmem a0
    have hbdd : BddBelow ((fun z : Fin q → ℝ => z a0) '' polytope P R (Ψ j) j) :=
      ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (hposz z hz a0).le⟩
    refine ⟨?_, ?_, hμpos⟩
    · apply le_csInf (hne.image _)
      rintro _ ⟨z, hz, rfl⟩
      rw [hμeq]; exact (hacc' z hz a0).1
    · rw [hμeq]
      exact csInf_le hbdd ⟨_, hμmem, rfl⟩
  have hℓpos : ∀ j, 0 < ℓ j := fun j =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hbounds j).2.2) (hbounds j).1
  have hZr : (Zhat : ℝ) = weight Φr (fun _ => a0) * ∏ j : Fin n, (ℓ j)⁻¹ := by
    rw [hZ]; rfl
  have hZpart : partition Φr = weight Φr (fun _ => a0) * ∏ j : Fin n, (μ j)⁻¹ := by
    rw [hSR]
  have hwpos : 0 < weight Φr (fun _ => a0) := by
    unfold weight
    apply mul_pos
    · apply Finset.prod_pos; intro u _; exact hposr.1 u.val u.prop a0
    · apply Finset.prod_pos; intro u _; apply Finset.prod_pos; intro v _
      split_ifs with h
      · exact (hposr.2 u.val u.prop v.val v.prop h.2).1 a0 a0
      · exact one_pos
  constructor
  · rw [hZr, hZpart]
    apply mul_le_mul_of_nonneg_left _ hwpos.le
    apply Finset.prod_le_prod (fun j _ => (inv_pos.mpr (hbounds j).2.2).le)
    intro j _
    exact inv_anti₀ (hℓpos j) (hbounds j).2.1
  · rw [hZr, hZpart]
    have hprod : ∏ j : Fin n, (ℓ j)⁻¹ ≤ ∏ j : Fin n, (Real.exp ε' * (μ j)⁻¹) := by
      apply Finset.prod_le_prod (fun j _ => (inv_pos.mpr (hℓpos j)).le)
      intro j _
      have h1 := (hbounds j).1
      have hμ := (hbounds j).2.2
      rw [← div_eq_mul_inv, le_div_iff₀ hμ]
      have : Real.exp (-ε') * μ j * (ℓ j)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (hℓpos j)]; linarith
      have he : Real.exp ε' * Real.exp (-ε') = 1 := by rw [← Real.exp_add]; simp
      calc (ℓ j)⁻¹ * μ j = Real.exp ε' * (Real.exp (-ε') * μ j * (ℓ j)⁻¹) := by
            rw [show Real.exp ε' * (Real.exp (-ε') * μ j * (ℓ j)⁻¹) =
              (Real.exp ε' * Real.exp (-ε')) * (μ j * (ℓ j)⁻¹) by ring, he, one_mul, mul_comm]
        _ ≤ Real.exp ε' * 1 := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = Real.exp ε' := mul_one _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul] at hprod
    have hnε : (n : ℝ) * ε' = (ε : ℝ) / 2 := by simp only [ε']; field_simp
    rw [hnε] at hprod
    have hexp := exp_half_le hεr.le hε1r.le
    have hμprod : 0 ≤ ∏ j : Fin n, (μ j)⁻¹ :=
      Finset.prod_nonneg (fun j _ => (inv_pos.mpr (hbounds j).2.2).le)
    calc weight Φr (fun _ => a0) * ∏ j : Fin n, (ℓ j)⁻¹
        ≤ weight Φr (fun _ => a0) * (Real.exp ((ε : ℝ) / 2) * ∏ j : Fin n, (μ j)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod hwpos.le
      _ ≤ weight Φr (fun _ => a0) * ((1 + (ε : ℝ)) * ∏ j : Fin n, (μ j)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ hwpos.le
          exact mul_le_mul_of_nonneg_right hexp hμprod
      _ = (1 + (ε : ℝ)) * (weight Φr (fun _ => a0) * ∏ j : Fin n, (μ j)⁻¹) := by ring
