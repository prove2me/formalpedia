-- Prove2me | solution 1 for SingularityLab.Scalar.budget_no_positive
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:56.739096+00:00
-- url     : https://prove2.me/submissions/cd483778-cca4-4961-be57-4e6a2b767b71

import Mathlib
import Theorems.hex_7d.hex_1d.Thm_SingularityLab_Scalar_antitoneOn_of_within

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Scalar
end SingularityLab.Scalar

section




namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section LocalBudget

variable {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ}

/-- FTC on a subinterval from within-derivatives on `[t₀,t₁]`. -/
private theorem ftc_within {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt f (f' t) (Icc t₀ t₁) t)
    (hf'c : ContinuousOn f' (Icc t₀ t₁)) {u v : ℝ} (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ t₁) :
    ∫ s in u..v, f' s = f v - f u := by
  have hsub : Icc u v ⊆ Icc t₀ t₁ := Icc_subset_Icc hu hv
  have hfc : ContinuousOn f (Icc u v) := fun t ht =>
    ((hf t (hsub ht)).continuousWithinAt).mono hsub
  refine integral_eq_sub_of_hasDeriv_right_of_le huv hfc (fun t ht => ?_)
    ((hf'c.mono hsub).intervalIntegrable_of_Icc huv)
  have ht' : t ∈ Ioo t₀ t₁ := ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩
  exact ((hf t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt



/-- **Interval-local budget comparison.**  Under the budget conditions, `W` cannot stay positive on
the whole closed interval `[t₀,t₁]`. -/
private theorem __p2m_sourceProof_58a692e2d356b34f
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hW' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Icc t₀ t₁) t)
    (hW''c : ContinuousOn W'' (Icc t₀ t₁))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hW0 : W t₀ = 1) (hW'0 : W' t₀ = -κ)
    (hcmp : ∀ t ∈ Icc t₀ t₁, W'' t ≤ a t * W t)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀))
    (hpos : ∀ t ∈ Icc t₀ t₁, 0 < W t) : False := by
  set A := ∫ t in t₀..t₁, a t with hA
  have hT : t₀ < t₁ := by
    by_contra h
    push Not at h
    have : (κ - A) * (t₁ - t₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hW'c : ContinuousOn W' (Icc t₀ t₁) := fun t ht => (hW' t ht).continuousWithinAt
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hT.le⟩
  -- partial budgets (translate SG-01's `integral_le_budget` to `[t₀,t₁]`)
  have hpart : ∀ t ∈ Icc t₀ t₁, ∫ s in t₀..t, a s ≤ A := by
    intro t ht
    have h1 : IntervalIntegrable a volume t₀ t :=
      (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have h2 : IntervalIntegrable a volume t t₁ :=
      (ha_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have h3 : 0 ≤ ∫ s in t..t₁, a s :=
      intervalIntegral.integral_nonneg ht.2 fun u hu => ha_nonneg u ⟨ht.1.trans hu.1, hu.2⟩
    rw [hA, ← integral_add_adjacent_intervals h1 h2]
    linarith
  have hA0 : 0 ≤ A := by
    have := hpart t₀ ht₀
    simpa using this
  -- derivative bound on any `[t₀,τ]` where `W ≤ 1`
  have hbound : ∀ τ ∈ Icc t₀ t₁, (∀ s ∈ Icc t₀ τ, W s ≤ 1) → W' τ ≤ -κ + A := by
    intro τ hτ hle
    have hftc := ftc_within hW' hW''c le_rfl hτ.1 hτ.2
    have hmono : ∫ s in t₀..τ, W'' s ≤ ∫ s in t₀..τ, a s := by
      refine integral_mono_on hτ.1
        ((hW''c.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1)
        ((ha_cont.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1)
        fun s hs => ?_
      have hsT : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans hτ.2⟩
      calc W'' s ≤ a s * W s := hcmp s hsT
        _ ≤ a s * 1 := mul_le_mul_of_nonneg_left (hle s hs) (ha_nonneg s hsT)
        _ = a s := mul_one _
    have := hpart τ hτ
    linarith
  -- bootstrap: `W' < 0` on `[t₀,t₁]`
  have hneg : ∀ t ∈ Icc t₀ t₁, W' t < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hWt⟩ := hcon
    set S : Set ℝ := Icc t₀ t₁ ∩ W' ⁻¹' Ici 0
    have hSc : IsClosed S := hW'c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨t, ht, hWt⟩
    have hSb : BddBelow S := ⟨t₀, fun s hs => hs.1.1⟩
    set τ := sInf S
    have hτS : τ ∈ S := hSc.csInf_mem hSne hSb
    have hbefore : ∀ s ∈ Ico t₀ τ, W' s < 0 := by
      intro s hs
      by_contra h
      push Not at h
      have : τ ≤ s := csInf_le hSb ⟨⟨hs.1, hs.2.le.trans hτS.1.2⟩, h⟩
      linarith [hs.2]
    have hanti := antitoneOn_of_within hτS.1.2 hW fun s hs => (hbefore s ⟨hs.1.le, hs.2⟩).le
    have hle : ∀ s ∈ Icc t₀ τ, W s ≤ 1 := fun s hs => by
      rw [← hW0]; exact hanti ⟨le_rfl, hτS.1.1⟩ hs hs.1
    have := hbound τ hτS.1 hle
    have hτ0 : 0 ≤ W' τ := hτS.2
    linarith
  -- `W` decreasing, hence `≤ 1`, on `[t₀,t₁]`
  have hanti := antitoneOn_of_within le_rfl hW fun s hs => (hneg s (Ioo_subset_Icc_self hs)).le
  have hle1 : ∀ s ∈ Icc t₀ t₁, W s ≤ 1 := fun s hs => by
    rw [← hW0]; exact hanti ht₀ hs hs.1
  have hd : ∀ s ∈ Icc t₀ t₁, W' s ≤ -(κ - A) := fun s hs => by
    have := hbound s hs fun r hr => hle1 r ⟨hr.1, hr.2.trans hs.2⟩
    linarith
  have hftc := ftc_within hW hW'c le_rfl hT.le le_rfl
  have hmono : ∫ s in t₀..t₁, W' s ≤ ∫ _ in t₀..t₁, -(κ - A) :=
    integral_mono_on hT.le (hW'c.intervalIntegrable_of_Icc hT.le) intervalIntegrable_const hd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hWT := hpos t₁ ⟨hT.le, le_rfl⟩
  nlinarith



end LocalBudget

end SingularityLab.Scalar

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Scalar.__p2m_sourceProof_58a692e2d356b34f) := @SingularityLab.Scalar.__p2m_sourceProof_58a692e2d356b34f
