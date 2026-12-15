-- Prove2me | solution 1 for ReplicableDecisions.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:04:23.576782+00:00
-- url     : https://prove2.me/submissions/6685a935-92bd-4843-8cbc-9e9895dd5361

import Mathlib
import Definitions.hex_2b.hex_7b.Def_ReplicableDecisions_IsValid
import Definitions.hex_c7.hex_a4.Def_ReplicableDecisions_hopSeparation
import Definitions.hex_f3.hex_62.Def_ReplicableDecisions_confidenceBound

open MeasureTheory

open ReplicableDecisions

theorem p39_key {X : Type*} [Fintype X] (p q u v : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (huv : ∀ x, 1 ≤ u x + v x) (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ x, 0 ≤ v x) :
    (∑ x, Real.sqrt (p x * q x)) ^ 2 ≤ 2 * (∑ x, p x * u x + ∑ x, q x * v x) := by
  have h1 : ∀ x, Real.sqrt (p x * q x) = Real.sqrt (min (p x) (q x)) * Real.sqrt (max (p x) (q x)) := by
    intro x
    rw [← Real.sqrt_mul (le_min (hp x) (hq x)), min_mul_max]
  have h2 : (∑ x, Real.sqrt (p x * q x)) ^ 2 ≤
      (∑ x, Real.sqrt (min (p x) (q x)) ^ 2) * (∑ x, Real.sqrt (max (p x) (q x)) ^ 2) := by
    simp_rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x, Real.sqrt (min (p x) (q x)) ^ 2 = ∑ x, min (p x) (q x) :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (le_min (hp x) (hq x))
  have h4 : ∑ x, Real.sqrt (max (p x) (q x)) ^ 2 = ∑ x, max (p x) (q x) :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (le_max_of_le_left (hp x))
  have h5 : ∑ x, max (p x) (q x) ≤ 2 := by
    calc ∑ x, max (p x) (q x) ≤ ∑ x, (p x + q x) :=
          Finset.sum_le_sum fun x _ => max_le (by linarith [hq x]) (by linarith [hp x])
      _ = 2 := by rw [Finset.sum_add_distrib, sp, sq]; norm_num
  have h6 : ∑ x, min (p x) (q x) ≤ ∑ x, p x * u x + ∑ x, q x * v x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hm : 0 ≤ min (p x) (q x) := le_min (hp x) (hq x)
    have a1 : min (p x) (q x) * u x ≤ p x * u x := mul_le_mul_of_nonneg_right (min_le_left _ _) (hu x)
    have a2 : min (p x) (q x) * v x ≤ q x * v x := mul_le_mul_of_nonneg_right (min_le_right _ _) (hv x)
    nlinarith [huv x, mul_le_mul_of_nonneg_left (huv x) hm]
  have h7 : 0 ≤ ∑ x, min (p x) (q x) := Finset.sum_nonneg fun x _ => le_min (hp x) (hq x)
  rw [h3, h4] at h2
  nlinarith [mul_le_mul_of_nonneg_left h5 h7]

theorem p39_prod_sqrt {Z : Type} [Fintype Z] (P Q : Z → ℝ) (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    (n : ℕ) :
    ∑ x : Fin n → Z, Real.sqrt (productLaw P x * productLaw Q x) =
      (∑ z, Real.sqrt (P z * Q z)) ^ n := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold productLaw
  rw [← Finset.prod_mul_distrib]
  rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun j _ => mul_nonneg (hP _) (hQ _))
    (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (Real.mul_self_sqrt (mul_nonneg (hP _) (hQ _))).symm

theorem p39_bc_le_one {Z : Type} [Fintype Z] (P Q : Z → ℝ) (hP : P ∈ stdSimplex ℝ Z)
    (hQ : Q ∈ stdSimplex ℝ Z) : ∑ z, Real.sqrt (P z * Q z) ≤ 1 := by
  calc ∑ z, Real.sqrt (P z * Q z) ≤ ∑ z, (P z + Q z) / 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Real.sqrt_le_left (by linarith [hP.1 z, hQ.1 z])]
        nlinarith [sq_nonneg (P z - Q z)]
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hP.2, hQ.2]; norm_num

theorem p39_attain {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Bool) (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) :
    ∃ a ∈ forcedClass Γ false, ∃ b ∈ forcedClass Γ true,
      hopSeparation E Γ 1 = hellinger (E.P a) (E.P b) := by
  have hval : ∀ v ∈ chainValues E Γ 1, ∃ a ∈ forcedClass Γ false, ∃ b ∈ forcedClass Γ true,
      v = hellinger (E.P a) (E.P b) := by
    rintro v ⟨ℓ, h1, h2, Q, hQ0, hQ1, rfl⟩
    obtain rfl : ℓ = 1 := le_antisymm h2 h1
    refine ⟨Q 0, hQ0, Q (Fin.last 1), hQ1, ?_⟩
    unfold chainMaxStep
    rw [ciSup_unique]
    rfl
  have hfin : (chainValues E Γ 1).Finite := by
    refine (Set.finite_range (fun p : ι × ι => hellinger (E.P p.1) (E.P p.2))).subset ?_
    intro v hv
    obtain ⟨a, _, b, _, rfl⟩ := hval v hv
    exact ⟨(a, b), rfl⟩
  have hne : (chainValues E Γ 1).Nonempty := by
    obtain ⟨a, ha⟩ := hA₀
    obtain ⟨b, hb⟩ := hA₁
    exact ⟨_, 1, le_rfl, le_rfl, ![a, b], ha, hb, rfl⟩
  exact hval _ (hne.csInf_mem hfin)

theorem p39_first {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Bool) (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) {β : ℝ}
    (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : (Fin n → Z) → Ω → Bool) (hmeas : IsSeedMeasurable A)
    (hacc : ∀ i ∈ forcedClass Γ false ∪ forcedClass Γ true, err E Γ μ A i ≤ β) :
    (1 - hopSeparation E Γ 1 ^ 2) ^ (2 * n) ≤ 4 * β := by
  obtain ⟨a, ha, b, hb, hs⟩ := p39_attain E Γ hA₀ hA₁
  have hPa := E.mem_simplex a
  have hPb := E.mem_simplex b
  have hbc := p39_bc_le_one _ _ hPa hPb
  have hs2 : 1 - hopSeparation E Γ 1 ^ 2 = ∑ z, Real.sqrt (E.P a z * E.P b z) := by
    rw [hs]
    unfold hellinger hellingerSq FuchsVdGraaf.bhattacharyya
    rw [Real.sq_sqrt (by linarith)]
    ring
  have ea := hacc a (Or.inl ha)
  have eb := hacc b (Or.inr hb)
  have hprodnn : ∀ (P : Z → ℝ), (∀ z, 0 ≤ P z) → ∀ x : Fin n → Z, 0 ≤ productLaw P x :=
    fun P hP x => Finset.prod_nonneg fun j _ => hP _
  have hprodsum : ∀ (P : Z → ℝ), ∑ z, P z = 1 → ∑ x : Fin n → Z, productLaw P x = 1 := by
    intro P hP
    unfold productLaw
    rw [← Fintype.sum_pow, hP, one_pow]
  have key := p39_key (fun x : Fin n → Z => productLaw (E.P a) x)
    (fun x => productLaw (E.P b) x) (fun x => μ.real {ω | A x ω ∉ Γ a})
    (fun x => μ.real {ω | A x ω ∉ Γ b}) (hprodnn _ hPa.1) (hprodnn _ hPb.1)
    (hprodsum _ hPa.2) (hprodsum _ hPb.2) ?_ (fun x => measureReal_nonneg)
    (fun x => measureReal_nonneg)
  · rw [p39_prod_sqrt _ _ hPa.1 hPb.1] at key
    rw [hs2, pow_mul', ]
    unfold err at ea eb
    linarith
  · intro x
    have h1 : {ω | A x ω ∉ Γ a} = {ω | A x ω = true} := by
      ext ω
      rw [show Γ a = {false} from ha]
      cases h : A x ω <;> simp [h]
    have h2 : {ω | A x ω ∉ Γ b} = {ω | A x ω = true}ᶜ := by
      ext ω
      rw [show Γ b = {true} from hb]
      cases h : A x ω <;> simp [h]
    show 1 ≤ μ.real _ + μ.real _
    rw [h1, h2, measureReal_add_measureReal_compl (hmeas x true)]
    simp

theorem solution {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) {β : ℝ} (hβ₀ : 0 < β) (hβ : β < 1 / 4) :
    (∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : (Fin n → Z) → Ω → Bool), IsSeedMeasurable A →
        (∀ i ∈ forcedClass Γ false ∪ forcedClass Γ true, err E Γ μ A i ≤ β) →
        (1 - hopSeparation E Γ 1 ^ 2) ^ (2 * n) ≤ 4 * β) ∧
      (∀ ρ : ℝ, ∀ n ∈ validSampleSizes E Γ β ρ, confidenceBound β (hopSeparation E Γ 1) ≤ n) ∧
      (hopSeparation E Γ 1 ^ 2 ≤ 1 / 2 →
        Real.log (1 / (4 * β)) / (4 * hopSeparation E Γ 1 ^ 2) ≤
          confidenceBound β (hopSeparation E Γ 1)) := by
  have hL : 0 < Real.log (1 / (4 * β)) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  refine ⟨fun n Ω _ μ _ A hm hacc => p39_first E Γ hA₀ hA₁ n Ω μ A hm hacc, ?_, ?_⟩
  · rintro ρ n ⟨Ω, mΩ, μ, A, hprob, hmeas, hv⟩
    haveI := hprob
    have h1 := p39_first E Γ hA₀ hA₁ (β := β) n Ω μ A hmeas (fun i _ => (hv i).1)
    obtain ⟨a, ha, b, hb, hs⟩ := p39_attain E Γ hA₀ hA₁
    have hbc := p39_bc_le_one _ _ (E.mem_simplex a) (E.mem_simplex b)
    have hbc0 : 0 ≤ ∑ z, Real.sqrt (E.P a z * E.P b z) :=
      Finset.sum_nonneg fun z _ => Real.sqrt_nonneg _
    have hs2 : 1 - hopSeparation E Γ 1 ^ 2 = ∑ z, Real.sqrt (E.P a z * E.P b z) := by
      rw [hs]
      unfold hellinger hellingerSq FuchsVdGraaf.bhattacharyya
      rw [Real.sq_sqrt (by linarith)]
      ring
    unfold confidenceBound
    split_ifs with h1s
    · exact Nat.cast_nonneg n
    set c := 1 - hopSeparation E Γ 1 ^ 2 with hc
    have hc0 : 0 ≤ c := by rw [hs2]; exact hbc0
    have hc1 : c ≤ 1 := by rw [hs2]; exact hbc
    rcases hc0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have hlogc : Real.log c ≤ 0 := Real.log_nonpos hc0 hc1
    rcases hlogc.eq_or_lt with h0 | hneg
    · rw [h0]; simp
    have h2 : Real.log (c ^ (2 * n)) ≤ Real.log (4 * β) :=
      Real.log_le_log (pow_pos hpos _) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    rw [one_div, Real.log_inv, div_le_iff₀ (by linarith)]
    nlinarith
  · intro hhalf
    set s := hopSeparation E Γ 1 with hsdef
    have hs1 : s ≠ 1 := by
      rintro h; rw [h] at hhalf; norm_num at hhalf
    unfold confidenceBound
    rw [if_neg hs1]
    rcases (sq_nonneg s).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have hlog : -2 * Real.log (1 - s ^ 2) ≤ 4 * s ^ 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1 - s ^ 2 by linarith)
      have h3 : (1 - s ^ 2)⁻¹ ≤ 1 + 2 * s ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      linarith
    have hlogpos : 0 < -2 * Real.log (1 - s ^ 2) := by
      have := Real.log_neg (show (0:ℝ) < 1 - s ^ 2 by linarith) (by linarith)
      linarith
    exact div_le_div_of_nonneg_left hL.le hlogpos hlog
