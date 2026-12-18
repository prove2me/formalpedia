-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_equilibrium_exists_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:53.371271+00:00
-- url     : https://prove2.me/submissions/a75535ba-bb77-4742-a215-ab5803d93151

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

namespace CarbonPricingTraffic.Aux2

open Inst

/-- Lemma 3.1 (one direction): a minimizer of `⟨c, ·⟩` over `F` uses only cheapest paths. -/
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

end CarbonPricingTraffic.Aux2

namespace CarbonPricingTraffic.MEx

open Inst

/-- path sets of the augmented instance: a price commodity with paths `Bool` -/
def P' (N : Inst) : Option N.I → Type
  | none => Bool
  | some i => N.P i

instance instFP (N : Inst) : ∀ o : Option N.I, Fintype (P' N o)
  | none => (inferInstance : Fintype Bool)
  | some i => (inferInstance : Fintype (N.P i))

instance instNP (N : Inst) : ∀ o : Option N.I, Nonempty (P' N o)
  | none => (inferInstance : Nonempty Bool)
  | some i => (inferInstance : Nonempty (N.P i))

/-- augmented instance with a price commodity of demand `Λ` -/
def aug (N : Inst) (Λ : ℝ) (hΛ : 0 < Λ) : Inst where
  I := Option N.I
  P := P' N
  instFintypeP := instFP N
  instNonemptyP := instNP N
  d := fun o => Option.elim o Λ N.d
  d_pos := by rintro (_ | i) <;> simp [hΛ, N.d_pos]

variable {N : Inst} {Λ : ℝ} {hΛ : 0 < Λ}

def tp : (aug N Λ hΛ).Path := ⟨none, (true : Bool)⟩
def fp : (aug N Λ hΛ).Path := ⟨none, (false : Bool)⟩

def res (z : (aug N Λ hΛ).Flow) : N.Flow := fun ip => z ⟨some ip.1, ip.2⟩

def emb (x : N.Flow) (μ : ℝ) : (aug N Λ hΛ).Flow
  | ⟨none, b⟩ => bif (b : Bool) then μ else Λ - μ
  | ⟨some i, p⟩ => x ⟨i, p⟩

lemma hsum (f : (aug N Λ hΛ).Path → ℝ) :
    ∑ ip, f ip = f tp + f fp + ∑ ip : N.Path, f ⟨some ip.1, ip.2⟩ := by
  rw [Fintype.sum_sigma]
  change ∑ o : Option N.I, ∑ p : P' N o, f ⟨o, p⟩ = _
  rw [Fintype.sum_option, Fintype.sum_sigma]
  change (∑ b : Bool, f ⟨none, b⟩) + _ = _
  rw [Fintype.sum_bool]
  rfl

lemma res_feas {z : (aug N Λ hΛ).Flow} (hz : z ∈ (aug N Λ hΛ).feasible) : res z ∈ N.feasible :=
  ⟨fun ip => hz.1 _, fun i => hz.2 (some i)⟩

lemma emb_feas {x : N.Flow} (hx : x ∈ N.feasible) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ Λ) :
    emb (hΛ := hΛ) x μ ∈ (aug N Λ hΛ).feasible := by
  refine ⟨?_, ?_⟩
  · rintro ⟨(_ | i), p⟩
    · change 0 ≤ bif (p : Bool) then μ else Λ - μ
      cases (p : Bool) <;> simp <;> linarith
    · exact hx.1 _
  · rintro (_ | i)
    · change (∑ b : Bool, bif b then μ else Λ - μ) = Λ
      rw [Fintype.sum_bool]; simp
    · exact hx.2 i

lemma res_emb (x : N.Flow) (μ : ℝ) : res (emb (hΛ := hΛ) x μ) = x := by
  funext ip; rfl

end CarbonPricingTraffic.MEx

namespace CarbonPricingTraffic.MEx

open Inst

variable {N : Inst} {Λ : ℝ} {hΛ : 0 < Λ}

/-- cost of the augmented game: the price player's paths cost `B - G(x)` and `0` -/
noncomputable def cost (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (B : ℝ) :
    (aug N Λ hΛ).Flow → (aug N Λ hΛ).Flow := fun z ip => match ip with
  | ⟨none, b⟩ => bif (b : Bool) then B - N.G1 g0 (res z) else 0
  | ⟨some i, p⟩ => τ (res z) ⟨i, p⟩ + z tp * g0 ⟨i, p⟩

lemma res_cont : Continuous (res (N := N) (Λ := Λ) (hΛ := hΛ)) :=
  continuous_pi fun ip => continuous_apply _

lemma cost_cont (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ)
    (B : ℝ) : ContinuousOn (cost (hΛ := hΛ) τ g0 B) (aug N Λ hΛ).feasible := by
  have hτr : ContinuousOn (fun z => τ (res (hΛ := hΛ) z)) (aug N Λ hΛ).feasible :=
    hτ.comp res_cont.continuousOn fun z hz => res_feas hz
  have hG : Continuous (fun z : (aug N Λ hΛ).Flow => N.G1 g0 (res z)) := by
    unfold Inst.G1
    exact continuous_finsetSum _ fun ip _ => continuous_const.mul ((continuous_apply ip).comp res_cont)
  refine continuousOn_pi.2 ?_
  rintro ⟨(_ | i), p⟩
  · change ContinuousOn (fun z => bif (p : Bool) then B - N.G1 g0 (res z) else 0) _
    cases (p : Bool)
    · exact continuousOn_const
    · exact (continuous_const.sub hG).continuousOn
  · change ContinuousOn (fun z => τ (res z) ⟨i, p⟩ + z tp * g0 ⟨i, p⟩) _
    exact ((continuous_apply _).comp_continuousOn hτr).add
      ((continuous_apply _).mul continuous_const).continuousOn

end CarbonPricingTraffic.MEx

open CarbonPricingTraffic CarbonPricingTraffic.Inst CarbonPricingTraffic.MEx in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ)
    (hB : ∃ y ∈ N.feasible, N.G1 g0 y ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B ∧ t * (N.G1 g0 x - B) = 0 := by
  classical
  set Λ : ℝ := 1 + ∑ i, |Inst.cor31Term τ g0 i| with hΛdef
  have hsum0 : 0 ≤ ∑ i, |Inst.cor31Term τ g0 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hΛ : 0 < Λ := by linarith
  have hbig : ∀ i, Inst.cor31Term τ g0 i < Λ := fun i => by
    have h1 := le_abs_self (Inst.cor31Term τ g0 i)
    have h2 : |Inst.cor31Term τ g0 i| ≤ ∑ i, |Inst.cor31Term τ g0 i| :=
      Finset.single_le_sum (f := fun i => |Inst.cor31Term τ g0 i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  obtain ⟨z, hzF, hVI, -⟩ := lemma_3_1_wardrop_existence (aug N Λ hΛ)
    (cost (hΛ := hΛ) τ g0 B) (cost_cont τ hτ g0 B)
  set x := res z with hxdef
  set t := z tp with htdef
  have hxF : x ∈ N.feasible := res_feas hzF
  have ht0 : 0 ≤ t := hzF.1 tp
  have hdem : z tp + z fp = Λ := by
    have h := hzF.2 none
    change (∑ b : Bool, z ⟨none, b⟩) = Λ at h
    rw [Fintype.sum_bool] at h
    exact h
  have htΛ : t ≤ Λ := by linarith [hzF.1 fp]
  -- value of the VI objective at an embedded flow
  have hval : ∀ (y : N.Flow) (μ : ℝ), ∑ ip, cost (hΛ := hΛ) τ g0 B z ip * emb (hΛ := hΛ) y μ ip =
      (B - N.G1 g0 x) * μ + ∑ ip, pricedCost τ (N.single g0) (fun _ => t) x ip * y ip := by
    intro y μ
    rw [hsum]
    simp [cost, emb, tp, fp, pricedCost, Inst.single, x, t]
  have hz : z = emb (hΛ := hΛ) x t := by
    funext ip
    rcases ip with ⟨(_ | i), p⟩
    · change z ⟨none, p⟩ = bif (p : Bool) then t else Λ - t
      cases hp : (p : Bool)
      · have : p = false := hp
        subst this; simp; change z fp = Λ - z tp; linarith
      · have : p = true := hp
        subst this; rfl
    · rfl
  have hVI' : ∀ y ∈ N.feasible, ∀ μ, 0 ≤ μ → μ ≤ Λ →
      (B - N.G1 g0 x) * t + ∑ ip, pricedCost τ (N.single g0) (fun _ => t) x ip * x ip ≤
      (B - N.G1 g0 x) * μ + ∑ ip, pricedCost τ (N.single g0) (fun _ => t) x ip * y ip := by
    intro y hy μ h0 h1
    have h := hVI _ (emb_feas hy h0 h1)
    rw [hval] at h
    have h' := hval x t
    rw [← hz] at h'
    linarith
  have hWE : x ∈ N.WE1 τ g0 t := by
    refine ⟨hxF, fun i p q hp => ?_⟩
    refine CarbonPricingTraffic.Aux2.vi_wardrop N _ x hxF (fun y hy => ?_) i p q hp
    have := hVI' y hy t ht0 htΛ
    linarith
  have hprice : ∀ μ, 0 ≤ μ → μ ≤ Λ → (B - N.G1 g0 x) * t ≤ (B - N.G1 g0 x) * μ := by
    intro μ h0 h1
    have := hVI' x hxF μ h0 h1
    linarith
  refine ⟨t, ht0, x, hWE, ?_⟩
  obtain ⟨y, hy, hyB⟩ := hB
  have hGx : N.G1 g0 x ≤ B := by
    by_contra hc
    push Not at hc
    have h := hprice Λ hΛ.le le_rfl
    have htΛ' : t = Λ := by nlinarith
    have hmin := (corollary_3_1 N τ hτ g0 hg0).2 t ht0 (fun i => htΛ' ▸ hbig i) x hWE y hy
    linarith
  refine ⟨hGx, ?_⟩
  rcases hGx.lt_or_eq with h | h
  · have h0 := hprice 0 le_rfl hΛ.le
    have : t = 0 := by nlinarith
    rw [this, zero_mul]
  · rw [h, sub_self, mul_zero]
