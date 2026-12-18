-- Prove2me | solution 1 for CarbonPricingTraffic.example_3_2_market_prices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:42.596285+00:00
-- url     : https://prove2.me/submissions/21af4f97-f151-46cc-b246-290218a36583

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ _ => 0
    let g : Fin 2 → N.Flow → N.Flow :=
      Inst.constExt (fun j (ip : N.Path) => if (ip.2 : Fin 2) = j then 1 else 0)
    {price : Fin 2 → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ g price,
        N.Respects g (fun _ => 1 / 2) x ∧ ∀ j, price j * (Inst.totalExt g j x - 1 / 2) = 0} =
      {price : Fin 2 → ℝ | 0 ≤ price 0 ∧ price 0 = price 1} ∧
    ¬ Bornology.IsBounded {price : Fin 2 → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ g price,
        N.Respects g (fun _ => 1 / 2) x ∧ ∀ j, price j * (Inst.totalExt g j x - 1 / 2) = 0} := by
  intro N τ g
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔
      0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_two] at this
      exact this
    · rintro ⟨h0, h1, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hG : ∀ (x : N.Flow) (j : Fin 2), Inst.totalExt g j x = x ⟨(), j⟩ := by
    intro x j
    simp only [Inst.totalExt, g, Inst.constExt]
    rw [hsum]
    fin_cases j <;> simp
  have hc : ∀ (price : Fin 2 → ℝ) (x : N.Flow) (r : Fin 2),
      Inst.pricedCost τ g price x ⟨(), r⟩ = price r := by
    intro price x r
    simp only [Inst.pricedCost, τ, g, Inst.constExt, zero_add]
    rw [Fin.sum_univ_two]
    fin_cases r <;> simp
  have hresp : ∀ x ∈ N.feasible, N.Respects g (fun _ => 1 / 2) x → ∀ ip, x ip = 1 / 2 := by
    intro x hx hR ip
    obtain ⟨-, -, hs⟩ := (hfeas x).1 hx
    have h0 := hR 0
    have h1 := hR 1
    rw [hG] at h0 h1
    rcases hall ip with rfl | rfl
    · simp only at h0 h1 ⊢; linarith
    · simp only at h0 h1 ⊢; linarith
  have hstar : (fun _ => (1 : ℝ) / 2 : N.Flow) ∈ N.feasible :=
    (hfeas _).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hprice : ∀ price : Fin 2 → ℝ, (fun _ => 1 / 2) ∈ N.WE τ g price → price 0 = price 1 := by
    intro price hW
    have h01 := hW.2 () 0 1 (by norm_num)
    have h10 := hW.2 () 1 0 (by norm_num)
    rw [hc, hc] at h01 h10
    linarith
  have hset : {price : Fin 2 → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ g price,
        N.Respects g (fun _ => 1 / 2) x ∧ ∀ j, price j * (Inst.totalExt g j x - 1 / 2) = 0} =
      {price : Fin 2 → ℝ | 0 ≤ price 0 ∧ price 0 = price 1} := by
    ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp, x, hxW, hxB, -⟩
      have hx : x = fun _ => 1 / 2 := funext (hresp x hxW.1 hxB)
      subst hx
      exact ⟨hp 0, hprice p hxW⟩
    · rintro ⟨hp0, hp01⟩
      have hp : ∀ j, 0 ≤ p j := fun j => by fin_cases j <;> simp [← hp01, hp0]
      refine ⟨hp, fun _ => 1 / 2, ⟨hstar, fun i q r _ => ?_⟩, fun j => by rw [hG], fun j => by
        rw [hG]; ring⟩
      have hi : i = () := rfl
      subst hi
      rw [hc, hc]
      fin_cases q <;> fin_cases r <;> simp [hp01]
  refine ⟨hset, ?_⟩
  rw [hset]
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  have hmem : (fun _ => |R| + 1 : Fin 2 → ℝ) ∈ {price : Fin 2 → ℝ | 0 ≤ price 0 ∧ price 0 = price 1} :=
    ⟨by positivity, rfl⟩
  have h1 := hR _ hmem
  have h2 := norm_le_pi_norm (fun _ => |R| + 1 : Fin 2 → ℝ) 0
  simp only [Real.norm_eq_abs] at h2
  rw [abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at h2
  linarith [le_abs_self R]
