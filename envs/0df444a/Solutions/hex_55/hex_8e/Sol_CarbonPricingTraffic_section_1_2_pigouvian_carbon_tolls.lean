-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_pigouvian_carbon_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:36:14.853975+00:00
-- url     : https://prove2.me/submissions/0ee1697e-7d36-4a14-9b2d-91be7898b494

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (g0 : N.Path → ℝ) (σ : ℝ) (xs : N.Flow)
    (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + σ * N.G1 g0 xs ≤
      ∑ ip, τ y ip * y ip + σ * N.G1 g0 y) →
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e + σ * g0 ip) xs := by
  classical
  intro load τ θ hopt
  refine ⟨hxs, fun i p q hp => ?_⟩
  -- total travel time in edge form
  have hswap : ∀ y : N.Flow, ∑ ip, τ y ip * y ip = ∑ e, load y e * t e (load y e) := by
    intro y
    simp only [τ, load, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> ring
  set m : E → ℝ := fun e => t e (load xs e) + θ e with hm
  have hMC : ∀ r : N.P i, τ xs ⟨i, r⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, r⟩), θ e =
      ∑ e, (if uses ⟨i, r⟩ e then (1:ℝ) else 0) * m e := by
    intro r
    simp only [τ, ← Finset.sum_add_distrib, Finset.sum_filter, hm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  show τ xs ⟨i, p⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, p⟩), θ e + σ * g0 ⟨i, p⟩ ≤
    τ xs ⟨i, q⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, q⟩), θ e + σ * g0 ⟨i, q⟩
  rw [hMC, hMC]
  by_contra hlt
  push Not at hlt
  by_cases hpq : p = q
  · subst hpq; exact lt_irrefl _ hlt
  have hne : (⟨i, q⟩ : N.Path) ≠ ⟨i, p⟩ := fun h => hpq (sigma_mk_injective h).symm
  set D : E → ℝ := fun e => (if uses ⟨i, q⟩ e then (1:ℝ) else 0) - (if uses ⟨i, p⟩ e then 1 else 0)
    with hD
  let δ : N.Flow := Pi.single (⟨i, q⟩ : N.Path) 1 - Pi.single (⟨i, p⟩ : N.Path) 1
  -- the perturbed flows
  have hfeas : ∀ s, 0 ≤ s → s ≤ xs ⟨i, p⟩ → xs + s • δ ∈ N.feasible := by
    intro s hs0 hs1
    refine ⟨fun k => ?_, fun i' => ?_⟩
    · simp only [δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk1 : k = ⟨i, q⟩
      · subst hk1; simp [Pi.single_apply, hne]; linarith [hxs.1 ⟨i, q⟩]
      · by_cases hk2 : k = ⟨i, p⟩
        · subst hk2; simp [hne.symm]; linarith
        · simp [Pi.single_apply, hk1, hk2]; exact hxs.1 k
    · simp only [δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hxs.2 i']
      have h : ∀ r : N.P i, ∑ p' : N.P i', s * ((Pi.single (⟨i, r⟩ : N.Path) (1 : ℝ) : N.Flow) ⟨i', p'⟩) =
          if i' = i then s else 0 := by
        intro r
        by_cases hi : i' = i
        · subst hi; simp [Pi.single_apply, sigma_mk_injective.eq_iff]
        · simp [Pi.single_apply, hi]
      rw [h q, h p]; ring
  have hsingle : ∀ (a : N.Path) (e : E),
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), (Pi.single a (1:ℝ) : N.Flow) ip =
        if uses a e then 1 else 0 := by
    intro a e
    rw [Finset.sum_filter, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have hloadpert : ∀ s e, load (xs + s • δ) e = load xs e + s * D e := by
    intro s e
    simp only [load, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsingle, hsingle, hD]
    ring
  have hGpert : ∀ s, N.G1 g0 (xs + s • δ) = N.G1 g0 xs + s * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩) := by
    intro s
    have hs1 : ∑ ip, g0 ip * (Pi.single (⟨i, q⟩ : N.Path) (1:ℝ) : N.Flow) ip = g0 ⟨i, q⟩ := by
      simp [Pi.single_apply]
    have hs2 : ∑ ip, g0 ip * (Pi.single (⟨i, p⟩ : N.Path) (1:ℝ) : N.Flow) ip = g0 ⟨i, p⟩ := by
      simp [Pi.single_apply]
    simp only [Inst.G1, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ ip, g0 ip * (s * (Pi.single (⟨i, q⟩ : N.Path) (1:ℝ) : N.Flow) ip) =
        s * g0 ⟨i, q⟩ := by
      rw [← hs1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ ip, g0 ip * (s * (Pi.single (⟨i, p⟩ : N.Path) (1:ℝ) : N.Flow) ip) =
        s * g0 ⟨i, p⟩ := by
      rw [← hs2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
  let ψ : ℝ → ℝ := fun s => ∑ e, (load xs e + s * D e) * t e (load xs e + s * D e) +
    σ * (N.G1 g0 xs + s * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩))
  have hψ : ∀ s, ∑ ip, τ (xs + s • δ) ip * (xs + s • δ) ip + σ * N.G1 g0 (xs + s • δ) = ψ s := by
    intro s
    rw [hswap, hGpert]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [hloadpert]
  have hder0 : HasDerivAt (fun s => ∑ e, (load xs e + s * D e) * t e (load xs e + s * D e))
      (∑ e, D e * m e) 0 := by
    have : ∀ e ∈ (Finset.univ : Finset E), HasDerivAt
        (fun s => (load xs e + s * D e) * t e (load xs e + s * D e)) (D e * m e) 0 := by
      intro e _
      have h1 : HasDerivAt (fun s => load xs e + s * D e) (D e) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (D e)).const_add (load xs e)
      have h2 := (ht e (load xs e + 0 * D e)).comp (0:ℝ) h1
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      simp only [hm, θ, zero_mul, add_zero, Function.comp]
      ring
    exact HasDerivAt.fun_sum this
  have hder : HasDerivAt ψ (∑ e, D e * m e + σ * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => σ * (N.G1 g0 xs + s * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩)))
        (σ * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩)) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).mul_const (g0 ⟨i, q⟩ - g0 ⟨i, p⟩)).const_add
        (N.G1 g0 xs)).const_mul σ
      simpa using this
    exact hder0.add hlin
  have hneg : ∑ e, D e * m e + σ * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩) < 0 := by
    have e1 : ∑ e, D e * m e = ∑ e, (if uses ⟨i, q⟩ e then (1:ℝ) else 0) * m e -
        ∑ e, (if uses ⟨i, p⟩ e then (1:ℝ) else 0) * m e := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by simp only [hD]; ring
    rw [e1]; nlinarith
  have hslope := hder.tendsto_slope_zero_right
  have hev : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s⁻¹ • (ψ (0 + s) - ψ 0) < 0 :=
    hslope.eventually (eventually_lt_nhds hneg)
  have hev2 : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s ∈ Set.Ioo 0 (xs ⟨i, p⟩) :=
    Ioo_mem_nhdsGT hp
  obtain ⟨s, hs1, hs2⟩ := (hev.and hev2).exists
  have hmin := hopt _ (hfeas s hs2.1.le hs2.2.le)
  rw [hψ] at hmin
  have h0 : ∑ ip, τ xs ip * xs ip + σ * N.G1 g0 xs = ψ 0 := by
    have := hψ 0
    simp only [zero_smul, add_zero] at this
    exact this
  rw [h0] at hmin
  rw [zero_add, smul_eq_mul] at hs1
  have : ψ s - ψ 0 < 0 := by
    have hspos : 0 < s := hs2.1
    by_contra hc
    push Not at hc
    have := mul_nonneg (inv_nonneg.2 hspos.le) hc
    linarith
  linarith
