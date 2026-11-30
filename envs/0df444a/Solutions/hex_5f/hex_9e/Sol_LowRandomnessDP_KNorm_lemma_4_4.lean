-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:01:10.653053+00:00
-- url     : https://prove2.me/submissions/774f75da-ace8-4f2b-9034-83d816838256

import Theorems.hex_25.hex_fa.Thm_LowRandomnessDP_KNorm_lemma_3_10
import Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_E44

theorem cd_nonneg {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v : Vec d) : 0 ≤ cellDistance K P c v := by
  unfold cellDistance
  apply Real.sInf_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact (Aux.kNorm_basic K hK).1 _

theorem cd_le {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (c : P.Cell) (v x : Vec d) (hx : x ∈ c.val) : cellDistance K P c v ≤ kNorm K (v - x) := by
  unfold cellDistance
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (Aux.kNorm_basic K hK).1 _⟩
  · exact ⟨x, hx, rfl⟩

theorem cd_zero {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (v : Vec d) : ∃ c : P.Cell, cellDistance K P c v = 0 := by
  obtain ⟨c, ⟨hc, hv⟩, _⟩ := P.covers_uniquely v
  refine ⟨⟨c, hc⟩, le_antisymm ?_ (cd_nonneg K hK P _ v)⟩
  have := cd_le K hK P ⟨c, hc⟩ v v hv
  simpa [kNorm, gauge_zero] using this

theorem rep_le {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d) (ρ : ℝ)
    (hrep : ∀ c : P.Cell, ∀ x ∈ c.val, kNorm K (P.representative c - x) ≤ ρ)
    (c : P.Cell) (v : Vec d) :
    kNorm K (P.representative c - v) ≤ ρ + cellDistance K P c v := by
  obtain ⟨x0, hx0⟩ := P.nonempty c.val c.prop
  have hb := Aux.kNorm_basic K hK
  have key : kNorm K (P.representative c - v) - ρ ≤ cellDistance K P c v := by
    unfold cellDistance
    apply le_csInf (Set.Nonempty.image _ ⟨x0, hx0⟩)
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hb.2.1 (P.representative c - x) (x - v)
    have h2 : kNorm K (x - v) = kNorm K (v - x) := by
      rw [← hb.2.2.1 (v - x)]; congr 1; abel
    have h3 := hrep c x hx
    have h4 : P.representative c - x + (x - v) = P.representative c - v := by abel
    rw [h4] at h1
    linarith
  linarith

theorem layer (Δ u : ℝ) (hΔ : 0 ≤ Δ) (hu : 0 < u) :
    ENNReal.ofReal Δ ≤ ENNReal.ofReal u + ENNReal.ofReal u *
      ∑' j : ℕ, (if ((j : ℝ) + 1) * u ≤ Δ then (1 : ℝ≥0∞) else 0) := by
  set n := ⌊Δ / u⌋₊ with hn_def
  have hn : Δ < u * (n + 1) := by
    have := Nat.lt_floor_add_one (Δ / u)
    rw [div_lt_iff₀ hu] at this; linarith
  have hsum : (n : ℝ≥0∞) ≤ ∑' j : ℕ, (if ((j : ℝ) + 1) * u ≤ Δ then (1 : ℝ≥0∞) else 0) := by
    calc (n : ℝ≥0∞) = ∑ j ∈ Finset.range n,
          (if ((j : ℝ) + 1) * u ≤ Δ then (1 : ℝ≥0∞) else 0) := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
          · simp
          · intro j hj
            rw [if_pos]
            have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.1 hj)
            have : (n : ℝ) ≤ Δ / u := Nat.floor_le (div_nonneg hΔ hu.le)
            rw [le_div_iff₀ hu] at this
            nlinarith
      _ ≤ _ := ENNReal.sum_le_tsum _
  calc ENNReal.ofReal Δ ≤ ENNReal.ofReal (u * ((n + 1 : ℕ) : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal; push_cast; linarith
    _ = ENNReal.ofReal u + ENNReal.ofReal u * n := by
        rw [ENNReal.ofReal_mul hu.le, ENNReal.ofReal_natCast]; push_cast; ring
    _ ≤ _ := by gcongr

theorem exp_le_half_pow (j : ℕ) :
    ENNReal.ofReal (Real.exp (-((j : ℝ) + 1))) ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
  have h1 : Real.exp (-((j : ℝ) + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    rw [show -((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * (-1) by push_cast; ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg]
    have := Real.add_one_le_exp (1 : ℝ)
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  calc ENNReal.ofReal (Real.exp (-((j : ℝ) + 1))) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) :=
        ENNReal.ofReal_le_ofReal h1
    _ = (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        congr 1
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp

theorem geo_tail (Pj : ℕ → ℝ≥0∞) (a : ℝ) (ha : 1 ≤ a) (h1 : ∀ j, Pj j ≤ 1)
    (h2 : ∀ j, Pj j ≤ ENNReal.ofReal (a * Real.exp (-((j : ℝ) + 1)))) :
    ∑' j, Pj j ≤ ENNReal.ofReal (Real.log a + 2) := by
  set N := ⌈Real.log a⌉₊
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have hN : (N : ℝ) < Real.log a + 1 := Nat.ceil_lt_add_one hloga
  have hN' : Real.log a ≤ N := Nat.le_ceil _
  have hsplit := (ENNReal.summable (f := fun n => Pj (n + N))).sum_add_tsum_nat_add'
  rw [← hsplit]
  have hA : ∑ i ∈ Finset.range N, Pj i ≤ N := by
    calc ∑ i ∈ Finset.range N, Pj i ≤ ∑ i ∈ Finset.range N, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = N := by simp
  have hB : ∑' i, Pj (i + N) ≤ 1 := by
    calc ∑' i, Pj (i + N) ≤ ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
          apply ENNReal.tsum_le_tsum
          intro i
          refine le_trans (h2 (i + N)) ?_
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) (exp_le_half_pow i)
          have : a ≤ Real.exp N := by
            calc a = Real.exp (Real.log a) := (Real.exp_log (by linarith)).symm
              _ ≤ Real.exp N := Real.exp_le_exp.2 hN'
          have e1 : Real.exp (-(((i + N : ℕ) : ℝ) + 1)) = Real.exp (-((i : ℝ) + 1)) * (Real.exp N)⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
          rw [e1]
          calc a * (Real.exp (-((i : ℝ) + 1)) * (Real.exp ↑N)⁻¹)
              = Real.exp (-((i : ℝ) + 1)) * (a * (Real.exp ↑N)⁻¹) := by ring
            _ ≤ Real.exp (-((i : ℝ) + 1)) * 1 := by
                gcongr
                rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
            _ = _ := by ring
      _ = 1 := by
          rw [ENNReal.tsum_geometric_add_one]
          rw [ENNReal.one_sub_inv_two, inv_inv]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc ∑ i ∈ Finset.range N, Pj i + ∑' i, Pj (i + N) ≤ (N : ℝ≥0∞) + 1 := add_le_add hA hB
    _ = ENNReal.ofReal ((N : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem real_bound (B : ℝ) (hB : 1 ≤ B) (d : ℕ) (hd : 2 ≤ d) :
    Real.log (2 * (B * d * Real.log (d + 1) + 1)) + 6 ≤
      ((Real.log (4 * B) + 6) / Real.log 2 + 2) * Real.log d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log ((d : ℝ) + 1) ≤ d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by linarith); linarith
  have hl0 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hM : 2 * (B * d * Real.log (d + 1) + 1) ≤ 4 * B * (d : ℝ) ^ 2 := by
    have h1 : B * d * Real.log (d + 1) ≤ B * d * d := by
      apply mul_le_mul_of_nonneg_left hl1; positivity
    have h2 : 1 ≤ B * d * d := by
      nlinarith [mul_le_mul_of_nonneg_right hB (show (0:ℝ) ≤ d * d by positivity)]
    nlinarith
  have hMpos : 0 < 2 * (B * d * Real.log (d + 1) + 1) := by positivity
  have hlogM : Real.log (2 * (B * d * Real.log (d + 1) + 1)) ≤ Real.log (4 * B) + 2 * Real.log d := by
    calc Real.log (2 * (B * d * Real.log (d + 1) + 1)) ≤ Real.log (4 * B * (d : ℝ) ^ 2) :=
          Real.log_le_log hMpos hM
      _ = Real.log (4 * B) + 2 * Real.log d := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hX : 0 ≤ Real.log (4 * B) + 6 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * B by linarith); linarith
  have hld : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hdR
  have hkey : Real.log (4 * B) + 6 ≤ (Real.log (4 * B) + 6) / Real.log 2 * Real.log d := by
    calc Real.log (4 * B) + 6 = (Real.log (4 * B) + 6) / Real.log 2 * Real.log 2 := by
          field_simp
      _ ≤ _ := by gcongr
  nlinarith

end LRDP_E44

open LRDP_E44 in
theorem solution :
    ∀ B : ℝ, 1 ≤ B → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∃ Cdist Ce : ℝ, 0 < Cdist ∧ 0 < Ce ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (Vec d), IsBody K →
      ∀ ε : ℝ, 0 < ε → ∀ (P : CellPartition d) (k : ℕ → ℕ),
      IsMSSP K P k (S * d / ε) → RateBound B d k →
      ∀ v : Vec d, Normalizable ε (fun c => cellDistance K P c v) ∧
        ∃ p : PMF P.Cell, (∀ c, p c = gibbsMass ε (fun a => cellDistance K P a v) c) ∧
          cellExpectation P p (fun c => cellDistance K P c v) ≤
            ENNReal.ofReal (Cdist * Real.log d / ε) ∧
          cellExpectation P p (fun c => kNorm K (P.representative c - v)) ≤
            ENNReal.ofReal (Ce * d / ε) := by
  intro B hB
  refine ⟨10, by norm_num, ?_⟩
  intro S hS
  have hSpos : 0 < S := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4B : 0 ≤ Real.log (4 * B) := Real.log_nonneg (by linarith)
  set Cd : ℝ := S * ((Real.log (4 * B) + 6) / Real.log 2 + 2) with hCd
  have hCdpos : 0 < Cd := by positivity
  refine ⟨Cd, S + Cd, hCdpos, by linarith, ?_⟩
  intro d hd K hK ε hε P k hP hrate v
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set M : ℝ := B * d * Real.log (d + 1) + 1 with hM
  have hlogd1 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hM1 : 1 ≤ M := by
    have : 0 ≤ B * d * Real.log (d + 1) := by positivity
    linarith
  have hscale : (2 * max (2 * (1 : ℝ)) (1 + 3) + 2) * 1 * d / ε ≤ S * d / ε := by
    have e : (2 * max (2 * (1 : ℝ)) (1 + 3) + 2) = 10 := by norm_num
    rw [e]
    gcongr
    linarith
  have hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → (k ℓ : ℝ) ≤ M * Real.exp (1 * 1 * d / ℓ) := by
    intro ℓ h1 h2
    have := hrate ℓ h1 h2
    simp only [one_mul]
    refine le_trans this ?_
    gcongr
    linarith
  obtain ⟨-, hnorm, p, hp, htail⟩ := lemma_3_10 K hK P k (S * d / ε) hP ε 1 M 1 hε le_rfl hM1
    one_pos hscale hk v (fun c => cellDistance K P c v) (fun c => cd_nonneg K hK P c v)
    (fun c => le_rfl) (cd_zero K hK P v)
  set u : ℝ := S / ε with hu_def
  have hu : 0 < u := div_pos hSpos hε
  set a : ℝ := 2 * M * Real.exp 3 with ha_def
  have ha : 1 ≤ a := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)
    rw [ha_def]; nlinarith
  let Pj : ℕ → ℝ≥0∞ := fun j => eventMass p (nearCells K P (S * d / ε) (((j : ℝ) + 1) / d) v)ᶜ
  have hPj_eq : ∀ j : ℕ, ∑' c, p c * (if ((j : ℝ) + 1) * u ≤ cellDistance K P c v then 1 else 0)
      = Pj j := by
    intro j
    have e : ((j : ℝ) + 1) / d * (S * d / ε) = ((j : ℝ) + 1) * u := by
      rw [hu_def]; field_simp
    simp only [Pj, eventMass, nearCells]
    rw [tsum_subtype]
    refine tsum_congr (fun c => ?_)
    rw [Set.indicator_apply]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, e, not_lt]
    split_ifs <;> simp
  have hP1 : ∀ j, Pj j ≤ 1 := by
    intro j
    rw [← hPj_eq]
    calc ∑' c, p c * (if ((j : ℝ) + 1) * u ≤ cellDistance K P c v then 1 else 0)
        ≤ ∑' c, p c * 1 := by
          apply ENNReal.tsum_le_tsum
          intro c
          gcongr
          split_ifs <;> simp
      _ = 1 := by simp [PMF.tsum_coe]
  have hP2 : ∀ j : ℕ, Pj j ≤ ENNReal.ofReal (a * Real.exp (-((j : ℝ) + 1))) := by
    intro j
    have hγ : 1 / (d : ℝ) ≤ ((j : ℝ) + 1) / d := by
      apply div_le_div_of_nonneg_right _ hdpos.le
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    refine le_trans (htail _ hγ) (le_of_eq ?_)
    congr 1
    have e : (2 * 1 + 1) * 1 - 1 * (d : ℝ) * (((j : ℝ) + 1) / d) = 3 + (-((j : ℝ) + 1)) := by
      field_simp; ring
    rw [e, Real.exp_add, ha_def]; ring
  have hgeo := geo_tail Pj a ha hP1 hP2
  have hloga : Real.log a = Real.log (2 * M) + 3 := by
    rw [ha_def, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hEΔ : cellExpectation P p (fun c => cellDistance K P c v) ≤
      ENNReal.ofReal (Cd * Real.log d / ε) := by
    unfold cellExpectation
    calc ∑' c, p c * ENNReal.ofReal (cellDistance K P c v)
        ≤ ∑' c, p c * (ENNReal.ofReal u + ENNReal.ofReal u *
            ∑' j : ℕ, (if ((j : ℝ) + 1) * u ≤ cellDistance K P c v then (1 : ℝ≥0∞) else 0)) := by
          apply ENNReal.tsum_le_tsum
          intro c
          gcongr
          exact layer _ u (cd_nonneg K hK P c v) hu
      _ = ENNReal.ofReal u * ∑' c, p c + ENNReal.ofReal u * ∑' j : ℕ, ∑' c,
            p c * (if ((j : ℝ) + 1) * u ≤ cellDistance K P c v then (1 : ℝ≥0∞) else 0) := by
          simp_rw [mul_add]
          rw [ENNReal.tsum_add]
          congr 1
          · rw [ENNReal.tsum_mul_right, mul_comm]
          · calc ∑' c, p c * (ENNReal.ofReal u * ∑' j : ℕ,
                  (if ((j : ℝ) + 1) * u ≤ cellDistance K P c v then (1 : ℝ≥0∞) else 0))
                = ∑' c, ENNReal.ofReal u * ∑' j : ℕ, p c *
                  (if ((j : ℝ) + 1) * u ≤ cellDistance K P c v then (1 : ℝ≥0∞) else 0) :=
                  tsum_congr (fun c => by rw [ENNReal.tsum_mul_left]; ring)
              _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      _ = ENNReal.ofReal u + ENNReal.ofReal u * ∑' j, Pj j := by
          simp_rw [hPj_eq]; simp [PMF.tsum_coe]
      _ ≤ ENNReal.ofReal u + ENNReal.ofReal u * ENNReal.ofReal (Real.log a + 2) := by gcongr
      _ = ENNReal.ofReal (u * (Real.log (2 * M) + 6)) := by
          rw [← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_add hu.le (by
            have := Real.log_nonneg ha; positivity)]
          congr 1; rw [hloga]; ring
      _ ≤ ENNReal.ofReal (Cd * Real.log d / ε) := by
          apply ENNReal.ofReal_le_ofReal
          have hb := real_bound B hB d hd
          calc u * (Real.log (2 * M) + 6)
              ≤ u * (((Real.log (4 * B) + 6) / Real.log 2 + 2) * Real.log d) :=
                mul_le_mul_of_nonneg_left hb hu.le
            _ = Cd * Real.log d / ε := by rw [hu_def, hCd]; ring
  refine ⟨hnorm, p, hp, hEΔ, ?_⟩
  have hrep : ∀ c : P.Cell, ∀ x ∈ c.val, kNorm K (P.representative c - x) ≤ S * d / ε :=
    ((hP.2.2 1 le_rfl (by omega)).2).2.1
  have hρ : 0 ≤ S * d / ε := by positivity
  unfold cellExpectation at hEΔ ⊢
  calc ∑' c, p c * ENNReal.ofReal (kNorm K (P.representative c - v))
      ≤ ∑' c, p c * (ENNReal.ofReal (S * d / ε) + ENNReal.ofReal (cellDistance K P c v)) := by
        apply ENNReal.tsum_le_tsum
        intro c
        gcongr
        rw [← ENNReal.ofReal_add hρ (cd_nonneg K hK P c v)]
        exact ENNReal.ofReal_le_ofReal (rep_le K hK P _ hrep c v)
    _ = ENNReal.ofReal (S * d / ε) + ∑' c, p c * ENNReal.ofReal (cellDistance K P c v) := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
        simp [PMF.tsum_coe]
    _ ≤ ENNReal.ofReal (S * d / ε) + ENNReal.ofReal (Cd * Real.log d / ε) := by gcongr
    _ = ENNReal.ofReal (S * d / ε + Cd * Real.log d / ε) := by
        rw [ENNReal.ofReal_add hρ]
        have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
        positivity
    _ ≤ ENNReal.ofReal ((S + Cd) * d / ε) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : Real.log (d : ℝ) ≤ d := by
          have := Real.log_le_sub_one_of_pos hdpos; linarith
        rw [add_mul, add_div]
        gcongr
