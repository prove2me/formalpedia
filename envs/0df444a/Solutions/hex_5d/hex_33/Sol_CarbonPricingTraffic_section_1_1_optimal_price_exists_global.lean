-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_1_optimal_price_exists_global
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:23.014506+00:00
-- url     : https://prove2.me/submissions/5cf05dc8-6e32-499f-84d7-85ed99c8e088

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1
import Theorems.hex_fe.hex_a8.Thm_CarbonPricingTraffic_section_6_2_emission_curve_continuous

namespace CarbonPricingTraffic.AuxOP

lemma vi_wardrop (N : Inst) (c : N.Flow) (x : N.Flow) (hx : x ∈ N.feasible)
    (hmin : ∀ z ∈ N.feasible, ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip)
    (i : N.I) (p q : N.P i) (hp : 0 < x ⟨i, p⟩) : c ⟨i, p⟩ ≤ c ⟨i, q⟩ := by
  classical
  by_cases hpq : p = q
  · subst hpq; exact le_refl _
  set t := x ⟨i, p⟩
  let δ : N.Flow := Pi.single (⟨i, q⟩ : N.Path) 1 - Pi.single (⟨i, p⟩ : N.Path) 1
  let z : N.Flow := x + t • δ
  have hne : (⟨i, q⟩ : N.Path) ≠ ⟨i, p⟩ := fun h => hpq (sigma_mk_injective h).symm
  have hzF : z ∈ N.feasible := by
    refine ⟨fun k => ?_, fun i' => ?_⟩
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk1 : k = ⟨i, q⟩
      · subst hk1; simp [Pi.single_apply, hne]; linarith [hx.1 ⟨i, q⟩]
      · by_cases hk2 : k = ⟨i, p⟩
        · subst hk2; simp [hne.symm, t]
        · simp [Pi.single_apply, hk1, hk2]; exact hx.1 k
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2 i']
      have h : ∀ r : N.P i, ∑ p' : N.P i', t * ((Pi.single (⟨i, r⟩ : N.Path) (1 : ℝ) : N.Flow) ⟨i', p'⟩) =
          if i' = i then t else 0 := by
        intro r
        by_cases hi : i' = i
        · subst hi; simp [Pi.single_apply, sigma_mk_injective.eq_iff]
        · simp [Pi.single_apply, hi]
      rw [h q, h p]; ring
  have := hmin z hzF
  have hcz : ∑ ip, c ip * z ip = ∑ ip, c ip * x ip + t * (c ⟨i, q⟩ - c ⟨i, p⟩) := by
    simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_comm]
  rw [hcz] at this
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hp (sub_neg.2 hc)
  linarith

end CarbonPricingTraffic.AuxOP

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ)
    (hge : ∀ e, 0 ≤ ge e) (F : ℝ → ℝ → ℝ) (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ l, t₀ ≤ l → ∀ x ∈ N.WE1 τ g0 t₀, x ∈ N.WE1 τ g0 l) ∧
    ∃ l₀ : ℝ, 0 ≤ l₀ ∧ (N.WE1 τ g0 l₀).Nonempty ∧
      ∀ x₀ ∈ N.WE1 τ g0 l₀, ∀ l : ℝ, 0 ≤ l → ∀ x ∈ N.WE1 τ g0 l,
        F (T x₀) (N.G1 g0 x₀) ≤ F (T x) (N.G1 g0 x) := by
  intro load τ g0 T
  have hg0 : ∀ ip, 0 ≤ g0 ip := fun ip => Finset.sum_nonneg fun e _ => hge e
  have hτc : ContinuousOn τ N.feasible := by
    refine Continuous.continuousOn (continuous_pi fun ip => ?_)
    exact continuous_finset_sum _ fun e _ => (hcont e).comp
      (continuous_finset_sum _ fun ip' _ => continuous_apply ip')
  obtain ⟨-, hcor⟩ := CarbonPricingTraffic.corollary_3_1 N τ hτc g0 hg0
  set t₀ : ℝ := ∑ i, |Inst.cor31Term τ g0 i| + 1 with ht₀def
  have ht₀ : 0 ≤ t₀ := by positivity
  have hterm : ∀ i, Inst.cor31Term τ g0 i < t₀ := by
    intro i
    have h1 := le_abs_self (Inst.cor31Term τ g0 i)
    have h2 : |Inst.cor31Term τ g0 i| ≤ ∑ j, |Inst.cor31Term τ g0 j| :=
      Finset.single_le_sum (f := fun j => |Inst.cor31Term τ g0 j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hpc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = τ x ip + l * g0 ip := by
    intro l x ip
    show τ x ip + ∑ _j : Unit, l * g0 ip = _
    rw [Fintype.sum_unique]
  have htail : ∀ l, t₀ ≤ l → ∀ x ∈ N.WE1 τ g0 t₀, x ∈ N.WE1 τ g0 l := by
    intro l hl x hx
    have hmin := hcor t₀ ht₀ hterm x hx
    have hpath : ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → g0 ⟨i, p⟩ ≤ g0 ⟨i, q⟩ :=
      fun i p q hp => CarbonPricingTraffic.AuxOP.vi_wardrop N g0 x hx.1 hmin i p q hp
    refine ⟨hx.1, fun i p q hp => ?_⟩
    have h0 := hx.2 i p q hp
    change Inst.pricedCost τ (N.single g0) (fun _ => t₀) x ⟨i, p⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => t₀) x ⟨i, q⟩ at h0
    change Inst.pricedCost τ (N.single g0) (fun _ => l) x ⟨i, p⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ⟨i, q⟩
    rw [hpc, hpc] at h0 ⊢
    have hg := hpath i p q hp
    nlinarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.2 hl)]
  refine ⟨⟨t₀, ht₀, htail⟩, ?_⟩
  obtain ⟨Γ, Θ, hΓ, hΘ, -, hcurve⟩ :=
    CarbonPricingTraffic.section_6_2_emission_curve_continuous N uses t hcont hmono ge
  have hh : Continuous fun l : ℝ => F (Θ l) (Γ l) := hF.comp (hΘ.prodMk hΓ)
  obtain ⟨l₀, hl₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_isMinOn
    (Set.nonempty_Icc.2 ht₀) hh.continuousOn
  -- every price is no better than some price in `[0, t₀]`
  have hval : ∀ l, 0 ≤ l → F (Θ l₀) (Γ l₀) ≤ F (Θ l) (Γ l) := by
    intro l hl
    rcases le_total l t₀ with h | h
    · exact hmin ⟨hl, h⟩
    · obtain ⟨x₁, hx₁⟩ := (hcurve t₀).1
      have hx₁l := htail l h x₁ hx₁
      obtain ⟨a1, a2⟩ := (hcurve t₀).2 x₁ hx₁
      obtain ⟨b1, b2⟩ := (hcurve l).2 x₁ hx₁l
      have e1 : Γ l = Γ t₀ := by rw [← b1, a1]
      have e2 : Θ l = Θ t₀ := by rw [← b2, a2]
      rw [e1, e2]
      exact hmin ⟨ht₀, le_rfl⟩
  refine ⟨l₀, hl₀.1, (hcurve l₀).1, fun x₀ hx₀ l hl x hx => ?_⟩
  obtain ⟨a1, a2⟩ := (hcurve l₀).2 x₀ hx₀
  obtain ⟨b1, b2⟩ := (hcurve l).2 x hx
  have h1 : T x₀ = Θ l₀ := a2
  have h2 : T x = Θ l := b2
  rw [h1, h2, a1, b1]
  exact hval l hl
