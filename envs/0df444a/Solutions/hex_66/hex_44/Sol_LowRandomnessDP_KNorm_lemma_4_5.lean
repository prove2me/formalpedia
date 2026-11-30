-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:02:20.407323+00:00
-- url     : https://prove2.me/submissions/34d3c7f7-87e7-4cdc-84bf-8297172cfee1

import Theorems.hex_5f.hex_9e.Thm_LowRandomnessDP_KNorm_lemma_4_4
import Theorems.hex_25.hex_fa.Thm_LowRandomnessDP_KNorm_lemma_3_10
import Theorems.hex_a4.hex_c2.Thm_LowRandomnessDP_KNorm_lemma_3_8
import Theorems.hex_24.hex_d8.Thm_LowRandomnessDP_KNorm_lemma_3_9
import Theorems.hex_fe.hex_15.Thm_LowRandomnessDP_KNorm_theorem_2_10

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_R45

theorem countLe_finite {ι : Type} (S : Set ι) (b : ℝ) (h : CountLe S b) : S.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈b⌉₊ + 1)
  have := h t (fun i hi => ht hi)
  rw [hcard] at this
  push_cast at this
  have := Nat.le_ceil b
  linarith

theorem tsum_subtype_le_of_countLe {ι : Type} (S : Set ι) (b : ℝ) (h : CountLe S b)
    (f : ι → ℝ≥0∞) (a : ℝ≥0∞) (hf : ∀ i ∈ S, f i ≤ a) :
    ∑' i : S, f i ≤ ENNReal.ofReal b * a := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ i ∈ s, f i ≤ s.card • a := Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i i.2)
    _ = (s.card : ℝ≥0∞) * a := by rw [nsmul_eq_mul]
    _ ≤ ENNReal.ofReal b * a := by
      gcongr
      have hb := h (s.map (Function.Embedding.subtype _)) (by
        intro i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact j.2)
      rw [Finset.card_map] at hb
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hb

theorem cellDistance_nonneg {d : ℕ} (K : Set (Vec d)) (P : CellPartition d) (c : P.Cell)
    (v : Vec d) : 0 ≤ cellDistance K P c v :=
  Real.sInf_nonneg (by
    rintro _ ⟨x, -, rfl⟩
    exact gauge_nonneg _)

theorem exists_cellDistance_zero {d : ℕ} (K : Set (Vec d)) (P : CellPartition d)
    (v : Vec d) : ∃ c : P.Cell, cellDistance K P c v = 0 := by
  obtain ⟨c, ⟨hc, hv⟩, -⟩ := P.covers_uniquely v
  refine ⟨⟨c, hc⟩, le_antisymm ?_ (cellDistance_nonneg K P _ v)⟩
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact gauge_nonneg _
  · simp [kNorm, gauge_zero]

theorem cells_countable {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ) : Countable P.Cell := by
  have hρ : 0 < ρ := hP.2.1
  have hcov : (Set.univ : Set P.Cell) ⊆ ⋃ n : ℕ, nearCells K P ρ ((n : ℝ) + 1) 0 := by
    intro c _
    obtain ⟨n, hn⟩ := exists_nat_gt (cellDistance K P c 0 / ρ)
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    show cellDistance K P c 0 < ((n : ℝ) + 1) * ρ
    rw [div_lt_iff₀ hρ] at hn
    nlinarith
  have hc : (Set.univ : Set P.Cell).Countable := by
    refine Set.Countable.mono hcov (Set.countable_iUnion fun n => ?_)
    refine (countLe_finite _ _ (lemma_3_9 K hK P k ρ hP 0 ((n : ℝ) + 1) ?_)).countable
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact Set.countable_univ_iff.1 hc

theorem pmf_map_tsum {α β : Type} (q : PMF α) (g : α → β)
    (h : β → ℝ≥0∞) : ∑' b, (q.map g) b * h b = ∑' a, q a * h (g a) := by
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1
  funext a
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [hb]

theorem map_toMeasure_eq {ι O : Type} [MeasurableSpace O] (ε : ℝ) (s : ι → ℝ)
    (out : ι → O) (p : PMF ι) (hp : ∀ c, p c = gibbsMass ε s c) :
    (p.map out).toMeasure = gibbsMeasure ε s out := by
  ext E hE
  rw [PMF.toMeasure_apply _ hE, gibbsMeasure, Measure.sum_apply _ hE]
  have h1 : ∀ z, E.indicator (p.map out) z = (p.map out) z * E.indicator 1 z := by
    intro z
    by_cases hz : z ∈ E <;> simp [hz]
  simp_rw [h1]
  rw [pmf_map_tsum]
  congr 1
  funext c
  rw [Measure.smul_apply, Measure.dirac_apply' _ hE, hp c, smul_eq_mul]

theorem entropy_eq {ι : Type} (ε : ℝ) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hε : 0 < ε) (h1 : 1 ≤ normalizer ε s) (hN : Normalizable ε s) (p : PMF ι)
    (hp : ∀ c, p c = gibbsMass ε s c) :
    entropyBits p = ENNReal.ofReal (ε / (2 * Real.log 2)) * (∑' c, p c * ENNReal.ofReal (s c))
      + ENNReal.ofReal (Real.log (normalizer ε s).toReal / Real.log 2) := by
  set Z := normalizer ε s with hZ
  have hZtop : Z ≠ ⊤ := hN.2.ne
  have hZ1 : (1 : ℝ) ≤ Z.toReal := by
    have := ENNReal.toReal_mono hZtop h1
    simpa using this
  have hZpos : 0 < Z.toReal := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogZ : 0 ≤ Real.log Z.toReal := Real.log_nonneg hZ1
  have hterm : ∀ c, ENNReal.ofReal (Real.negMulLog (p c).toReal / Real.log 2) =
      ENNReal.ofReal (ε / (2 * Real.log 2)) * (p c * ENNReal.ofReal (s c))
        + p c * ENNReal.ofReal (Real.log Z.toReal / Real.log 2) := by
    intro c
    have hpc : (p c).toReal = Real.exp (-(ε / 2) * s c) / Z.toReal := by
      rw [hp c, gibbsMass, gibbsWeight, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hy : 0 ≤ (p c).toReal := ENNReal.toReal_nonneg
    have hneg : Real.negMulLog (p c).toReal / Real.log 2 =
        (ε / (2 * Real.log 2)) * ((p c).toReal * s c) +
          (p c).toReal * (Real.log Z.toReal / Real.log 2) := by
      rw [Real.negMulLog]
      conv_lhs => rw [hpc]
      rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      rw [← hpc]
      field_simp
      ring
    have hpofReal : ENNReal.ofReal (p c).toReal = p c := ENNReal.ofReal_toReal (PMF.apply_ne_top p c)
    rw [hneg, ENNReal.ofReal_add (by have := hs c; positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hy, ENNReal.ofReal_mul hy, hpofReal]
  unfold entropyBits
  simp_rw [hterm]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem countLe_mono {ι : Type} {S : Set ι} {b b' : ℝ} (h : CountLe S b) (hb : b ≤ b') :
    CountLe S b' := fun t ht => le_trans (h t ht) hb

theorem Z_bound {d : ℕ} (hd : 2 ≤ d) (B : ℝ) (hB : 1 ≤ B) (S : ℝ) (hS : 10 ≤ S)
    (K : Set (Vec d)) (hK : IsBody K) (ε : ℝ) (hε : 0 < ε) (P : CellPartition d)
    (k : ℕ → ℕ) (hP : IsMSSP K P k (S * d / ε)) (hrate : RateBound B d k) (v : Vec d) :
    1 ≤ normalizer ε (fun c => cellDistance K P c v) ∧
    Normalizable ε (fun c => cellDistance K P c v) ∧
    (normalizer ε (fun c => cellDistance K P c v)).toReal ≤
      (16384 * Real.exp 12 * B ^ 5) * (d : ℝ) ^ 10 := by
  set s : P.Cell → ℝ := fun c => cellDistance K P c v with hsdef
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hlogd1 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  set M : ℝ := B * d * Real.log (d + 1) + 1 with hM
  have hM0 : 0 ≤ B * d * Real.log (d + 1) := by positivity
  have hM1 : 1 ≤ M := by linarith
  have hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → (k ℓ : ℝ) ≤ M * Real.exp (1 * 1 * d / ℓ) := by
    intro ℓ h1 h2
    refine le_trans (hrate ℓ h1 h2) ?_
    rw [one_mul, one_mul]
    have := Real.exp_pos ((d : ℝ) / ℓ)
    nlinarith
  have hk' : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → (k ℓ : ℝ) ≤ M * Real.exp (d / ℓ) := by
    intro ℓ h1 h2
    simpa using hk ℓ h1 h2
  have hscale : (2 * max (2 * 1) (1 + 3) + 2) * 1 * d / ε ≤ S * d / ε := by
    have : max (2 * (1 : ℝ)) (1 + 3) = 4 := by norm_num
    rw [this]
    gcongr
    linarith
  have hs0 : ∀ c, 0 ≤ s c := fun c => cellDistance_nonneg K P c v
  obtain ⟨h1, hN, p, hp, htail⟩ := lemma_3_10 K hK P k (S * d / ε) hP ε 1 M 1 hε le_rfl hM1
    one_pos hscale hk v s hs0 (fun c => le_rfl) (exists_cellDistance_zero K P v)
  refine ⟨h1, hN, ?_⟩
  set X : ℝ := 3 + Real.log (4 * M) with hX
  have hlog4M : 0 < Real.log (4 * M) := Real.log_pos (by linarith)
  set γ : ℝ := X / d with hγ
  have hdγ : (d : ℝ) * γ = X := by rw [hγ]; field_simp
  have hγlo : 1 / (d : ℝ) ≤ γ := by
    rw [hγ]; gcongr; linarith
  have ht := htail γ hγlo
  have hhalf : 2 * M * Real.exp ((2 * 1 + 1) * 1 - 1 * d * γ) = 1 / 2 := by
    have : (2 * 1 + 1) * 1 - 1 * (d : ℝ) * γ = -Real.log (4 * M) := by
      rw [one_mul, hdγ, hX]; ring
    rw [this, Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
    ring
  rw [hhalf] at ht
  -- count of near cells
  set N : ℝ := M * Real.exp (4 * X) with hNdef
  have hX0 : 0 ≤ X := by linarith
  have hcount : CountLe (nearCells K P (S * d / ε) γ v) N := by
    by_cases hγ1 : γ ≤ 1
    · refine countLe_mono (lemma_3_8 K hK P k _ hP M d (by linarith) hdpos.le hk' v γ hγlo hγ1) ?_
      rw [hNdef]
      have h2X : 2 * (d : ℝ) * γ = 2 * X := by rw [mul_assoc, hdγ]
      rw [h2X]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply Real.exp_le_exp.2
      linarith
    · push Not at hγ1
      refine countLe_mono (lemma_3_9 K hK P k _ hP v γ hγ1.le) ?_
      have hk1 : (k 1 : ℝ) ≤ M * Real.exp d := by simpa using hk' 1 le_rfl (by omega)
      have hdX : (d : ℝ) ≤ X := by nlinarith
      have hpow : (3 * γ) ^ d ≤ Real.exp (3 * X) := by
        have h3 : 3 * γ ≤ Real.exp (3 * γ) := by
          have := Real.add_one_le_exp (3 * γ); linarith
        calc (3 * γ) ^ d ≤ Real.exp (3 * γ) ^ d := by
              gcongr
          _ = Real.exp (d * (3 * γ)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (3 * X) := by rw [← hdγ]; ring_nf
      calc (k 1 : ℝ) * (3 * γ) ^ d ≤ (M * Real.exp d) * Real.exp (3 * X) := by
            gcongr
        _ ≤ M * Real.exp (4 * X) := by
            rw [mul_assoc, ← Real.exp_add]
            gcongr
            linarith
  -- mass of near cells is at least 1/2
  set Z := normalizer ε s with hZ
  have hZtop : Z ≠ ⊤ := hN.2.ne
  have hZ0 : Z ≠ 0 := hN.1.ne'
  have hsplit : (1 : ℝ≥0∞) = eventMass p (nearCells K P (S * d / ε) γ v) +
      eventMass p (nearCells K P (S * d / ε) γ v)ᶜ := by
    rw [eventMass, eventMass, ENNReal.summable.tsum_add_tsum_compl ENNReal.summable, PMF.tsum_coe]
  have hnear : eventMass p (nearCells K P (S * d / ε) γ v) ≤ ENNReal.ofReal N * Z⁻¹ := by
    refine tsum_subtype_le_of_countLe _ _ hcount (fun c => p c) _ ?_
    intro c _
    rw [hp c, gibbsMass, ENNReal.div_eq_inv_mul]
    have : gibbsWeight ε s c ≤ 1 := by
      rw [gibbsWeight, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
      have := hs0 c
      have : 0 ≤ ε / 2 * s c := by positivity
      linarith
    calc Z⁻¹ * gibbsWeight ε s c ≤ Z⁻¹ * 1 := by gcongr
      _ = Z⁻¹ := mul_one _
  have hhalf2 : (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal N * Z⁻¹ := by
    have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal N * Z⁻¹ + 1 / 2 := by
      calc (1 : ℝ≥0∞) = _ := hsplit
        _ ≤ ENNReal.ofReal N * Z⁻¹ + ENNReal.ofReal (1 / 2) := add_le_add hnear ht
        _ = ENNReal.ofReal N * Z⁻¹ + 1 / 2 := by
            congr 1
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]
            simp
    have hfin : ENNReal.ofReal N * Z⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hZ0)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, by simp⟩) h12
    rw [ENNReal.toReal_add hfin (by simp)] at this
    have h2 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
    rw [h2] at this
    rw [← ENNReal.ofReal_toReal hfin, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_one] at this
    linarith
  have hZr : Z.toReal ≤ 2 * N := by
    have hfin : ENNReal.ofReal N * Z⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hZ0)
    have := ENNReal.toReal_mono hfin hhalf2
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)] at this
    have hZpos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZtop
    have h2 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
    rw [h2] at this
    rw [← div_eq_mul_inv, le_div_iff₀ hZpos] at this
    linarith
  -- final arithmetic
  have hexp : Real.exp (4 * X) = Real.exp 12 * (4 * M) ^ 4 := by
    rw [hX, show 4 * (3 + Real.log (4 * M)) = 12 + (4 : ℕ) * Real.log (4 * M) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hMle : M ≤ 2 * B * (d : ℝ) ^ 2 := by
    have hl : Real.log ((d : ℝ) + 1) ≤ d := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by linarith); linarith
    have : B * d * Real.log (d + 1) ≤ B * d * d := by gcongr
    have : 1 ≤ B * (d : ℝ) ^ 2 := by nlinarith
    rw [hM]; nlinarith
  calc Z.toReal ≤ 2 * N := hZr
    _ = 512 * Real.exp 12 * M ^ 5 := by rw [hNdef, hexp]; ring
    _ ≤ 512 * Real.exp 12 * (2 * B * (d : ℝ) ^ 2) ^ 5 := by gcongr
    _ = (16384 * Real.exp 12 * B ^ 5) * (d : ℝ) ^ 10 := by ring

end LRDP_R45

open LRDP_R45 in
theorem solution :
    ∀ B : ℝ, 1 ≤ B → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∃ Ch Cb : ℝ, 0 < Ch ∧ 0 < Cb ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (Vec d), IsBody K →
      ∀ ε : ℝ, 0 < ε → ∀ (P : CellPartition d) (k : ℕ → ℕ),
      IsMSSP K P k (S * d / ε) → RateBound B d k →
      ∀ (D : Type) (f : D → Vec d),
        ∃ (p : D → PMF P.Cell) (T : D → DDG P.Cell),
          (∀ x c, p x c = gibbsMass ε (fun a => cellDistance K P a (f x)) c) ∧
          (∀ x, entropyBits (p x) ≤ ENNReal.ofReal (Ch * Real.log d)) ∧
          (∀ x, (T x).law = p x) ∧
          (∀ x, ((T x).law.map P.representative).toMeasure = expPart K P ε (f x)) ∧
          randomnessComplexity T ≤ ENNReal.ofReal (Cb * Real.log d) := by
  intro B hB
  obtain ⟨S₀a, hS₀a, h44⟩ := LowRandomnessDP.KNorm.lemma_4_4 B hB
  refine ⟨max S₀a 10, lt_of_lt_of_le hS₀a (le_max_left _ _), fun S hS => ?_⟩
  have hS10 : 10 ≤ S := le_trans (le_max_right _ _) hS
  obtain ⟨Cdist, Ce, hCd, hCe, h44'⟩ := h44 S (le_trans (le_max_left _ _) hS)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Q : ℝ := 16384 * Real.exp 12 * B ^ 5 with hQ
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ B ^ 5 := one_le_pow₀ hB
    rw [hQ]; nlinarith
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  set Ch : ℝ := (Real.log Q / Real.log 2 + 10 + Cdist / 2) / Real.log 2 with hCh
  have hChpos : 0 < Ch := by rw [hCh]; positivity
  refine ⟨Ch, Ch + 2 / Real.log 2, hChpos, by positivity, ?_⟩
  intro d hd K hK ε hε P k hP hrate D f
  have := cells_countable K hK P k _ hP
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hdR
  have hex : ∀ x, ∃ q : PMF P.Cell,
      (∀ c, q c = gibbsMass ε (fun a => cellDistance K P a (f x)) c) ∧
      cellExpectation P q (fun c => cellDistance K P c (f x)) ≤
        ENNReal.ofReal (Cdist * Real.log d / ε) := by
    intro x
    obtain ⟨-, q, hq, h1, -⟩ := h44' d hd K hK ε hε P k hP hrate (f x)
    exact ⟨q, hq, h1⟩
  choose p hp hpE using hex
  have hT : ∀ x, ∃ T : DDG P.Cell, T.law = p x ∧ T.expectedBits ≤ entropyBits (p x) + 2 :=
    fun x => (LowRandomnessDP.KNorm.theorem_2_10 (p x)).imp fun T h => ⟨h.1, h.2.1⟩
  choose T hTlaw hTbits using hT
  have hH : ∀ x, entropyBits (p x) ≤ ENNReal.ofReal (Ch * Real.log d) := by
    intro x
    obtain ⟨h1, hN, hZ⟩ := Z_bound hd B hB S hS10 K hK ε hε P k hP hrate (f x)
    rw [entropy_eq ε _ (fun c => cellDistance_nonneg K P c (f x)) hε h1 hN (p x) (hp x)]
    set Zr := (normalizer ε (fun c => cellDistance K P c (f x))).toReal
    have hZr1 : 1 ≤ Zr := by
      have := ENNReal.toReal_mono hN.2.ne h1
      simpa using this
    have hlogZ : Real.log Zr ≤ Real.log Q + 10 * Real.log d := by
      have hdpos : (0 : ℝ) < d := by linarith
      calc Real.log Zr ≤ Real.log (Q * (d : ℝ) ^ 10) := Real.log_le_log (by linarith) hZ
        _ = Real.log Q + 10 * Real.log d := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hE := hpE x
    unfold cellExpectation at hE
    calc ENNReal.ofReal (ε / (2 * Real.log 2)) *
          (∑' c, p x c * ENNReal.ofReal (cellDistance K P c (f x))) +
          ENNReal.ofReal (Real.log Zr / Real.log 2)
        ≤ ENNReal.ofReal (ε / (2 * Real.log 2)) * ENNReal.ofReal (Cdist * Real.log d / ε) +
          ENNReal.ofReal ((Real.log Q + 10 * Real.log d) / Real.log 2) := by
          gcongr
      _ = ENNReal.ofReal (ε / (2 * Real.log 2) * (Cdist * Real.log d / ε) +
            (Real.log Q + 10 * Real.log d) / Real.log 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by
            have : 0 ≤ Real.log d := by linarith
            positivity) (by
            have : 0 ≤ Real.log d := by linarith
            positivity)]
      _ ≤ ENNReal.ofReal (Ch * Real.log d) := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : ε / (2 * Real.log 2) * (Cdist * Real.log d / ε) =
              Cdist / 2 * Real.log d / Real.log 2 := by
            field_simp
          rw [e1, hCh]
          have hq : Real.log Q ≤ Real.log Q / Real.log 2 * Real.log d := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hlogd hlogQ
          have key : Cdist / 2 * Real.log d + (Real.log Q + 10 * Real.log d) ≤
              (Real.log Q / Real.log 2 + 10 + Cdist / 2) * Real.log d := by
            have : (Real.log Q / Real.log 2 + 10 + Cdist / 2) * Real.log d =
                Real.log Q / Real.log 2 * Real.log d + 10 * Real.log d + Cdist / 2 * Real.log d := by
              ring
            rw [this]; linarith
          calc Cdist / 2 * Real.log d / Real.log 2 + (Real.log Q + 10 * Real.log d) / Real.log 2
              = (Cdist / 2 * Real.log d + (Real.log Q + 10 * Real.log d)) / Real.log 2 := by ring
            _ ≤ ((Real.log Q / Real.log 2 + 10 + Cdist / 2) * Real.log d) / Real.log 2 := by gcongr
            _ = (Real.log Q / Real.log 2 + 10 + Cdist / 2) / Real.log 2 * Real.log d := by ring
  refine ⟨p, T, hp, hH, hTlaw, ?_, ?_⟩
  · intro x
    rw [hTlaw x]
    exact map_toMeasure_eq ε _ P.representative (p x) (hp x)
  · refine iSup_le fun x => ?_
    calc (T x).expectedBits ≤ entropyBits (p x) + 2 := hTbits x
      _ ≤ ENNReal.ofReal (Ch * Real.log d) + ENNReal.ofReal (2 / Real.log 2 * Real.log d) := by
          gcongr
          · exact hH x
          · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            linarith
      _ = ENNReal.ofReal ((Ch + 2 / Real.log 2) * Real.log d) := by
          have : 0 ≤ Real.log d := by linarith
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
