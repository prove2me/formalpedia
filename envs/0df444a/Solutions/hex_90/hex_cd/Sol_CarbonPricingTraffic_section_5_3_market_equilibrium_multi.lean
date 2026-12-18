-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_equilibrium_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:48.594105+00:00
-- url     : https://prove2.me/submissions/1e99942b-bc02-469e-bd37-fa582332ad4e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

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

namespace CarbonPricingTraffic.MEJ

open Inst

/-- path sets of the augmented instance: one price commodity with paths `Bool` per class -/
def P' (N : Inst) (J : Type) : N.I ⊕ J → Type
  | .inl i => N.P i
  | .inr _ => Bool

instance instFP (N : Inst) (J : Type) : ∀ o : N.I ⊕ J, Fintype (P' N J o)
  | .inl i => (inferInstance : Fintype (N.P i))
  | .inr _ => (inferInstance : Fintype Bool)

instance instNP (N : Inst) (J : Type) : ∀ o : N.I ⊕ J, Nonempty (P' N J o)
  | .inl i => (inferInstance : Nonempty (N.P i))
  | .inr _ => (inferInstance : Nonempty Bool)

/-- augmented instance with one price commodity of demand `Λ` per class -/
def aug (N : Inst) (J : Type) [Fintype J] (Λ : ℝ) (hΛ : 0 < Λ) : Inst where
  I := N.I ⊕ J
  P := P' N J
  instFintypeP := instFP N J
  instNonemptyP := instNP N J
  d := fun o => Sum.elim N.d (fun _ => Λ) o
  d_pos := by rintro (i | j) <;> simp [hΛ, N.d_pos]

variable {N : Inst} {J : Type} [Fintype J] {Λ : ℝ} {hΛ : 0 < Λ}

def tp (j : J) : (aug N J Λ hΛ).Path := ⟨.inr j, (true : Bool)⟩
def fp (j : J) : (aug N J Λ hΛ).Path := ⟨.inr j, (false : Bool)⟩

def res (z : (aug N J Λ hΛ).Flow) : N.Flow := fun ip => z ⟨.inl ip.1, ip.2⟩

def emb (x : N.Flow) (μ : J → ℝ) : (aug N J Λ hΛ).Flow
  | ⟨.inl i, p⟩ => x ⟨i, p⟩
  | ⟨.inr j, b⟩ => bif (b : Bool) then μ j else Λ - μ j

lemma hsum (f : (aug N J Λ hΛ).Path → ℝ) :
    ∑ ip, f ip = ∑ ip : N.Path, f ⟨.inl ip.1, ip.2⟩ + ∑ j, (f (tp j) + f (fp j)) := by
  rw [Fintype.sum_sigma]
  change ∑ o : N.I ⊕ J, ∑ p : P' N J o, f ⟨o, p⟩ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ b : Bool, f ⟨.inr j, b⟩) = _
  rw [Fintype.sum_bool]
  rfl

lemma res_feas {z : (aug N J Λ hΛ).Flow} (hz : z ∈ (aug N J Λ hΛ).feasible) :
    res z ∈ N.feasible :=
  ⟨fun ip => hz.1 _, fun i => hz.2 (.inl i)⟩

lemma emb_feas {x : N.Flow} (hx : x ∈ N.feasible) {μ : J → ℝ} (h0 : ∀ j, 0 ≤ μ j)
    (h1 : ∀ j, μ j ≤ Λ) : emb (hΛ := hΛ) x μ ∈ (aug N J Λ hΛ).feasible := by
  refine ⟨?_, ?_⟩
  · rintro ⟨(i | j), p⟩
    · exact hx.1 _
    · change 0 ≤ bif (p : Bool) then μ j else Λ - μ j
      cases (p : Bool) <;> simp <;> linarith [h0 j, h1 j]
  · rintro (i | j)
    · exact hx.2 i
    · change (∑ b : Bool, bif b then μ j else Λ - μ j) = Λ
      rw [Fintype.sum_bool]; simp

lemma res_cont : Continuous (res (N := N) (J := J) (Λ := Λ) (hΛ := hΛ)) :=
  continuous_pi fun ip => continuous_apply _

/-- costs of the augmented game -/
noncomputable def cost (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (B : J → ℝ) :
    (aug N J Λ hΛ).Flow → (aug N J Λ hΛ).Flow := fun z ip => match ip with
  | ⟨.inl i, p⟩ => τ (res z) ⟨i, p⟩ + ∑ j, z (tp j) * g0 j ⟨i, p⟩
  | ⟨.inr j, b⟩ => bif (b : Bool) then B j - totalExt (constExt g0) j (res z) else 0

lemma cost_cont (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ)
    (B : J → ℝ) : ContinuousOn (cost (hΛ := hΛ) τ g0 B) (aug N J Λ hΛ).feasible := by
  have hτr : ContinuousOn (fun z => τ (res (hΛ := hΛ) z)) (aug N J Λ hΛ).feasible :=
    hτ.comp res_cont.continuousOn fun z hz => res_feas hz
  have hG : ∀ j, Continuous (fun z : (aug N J Λ hΛ).Flow => totalExt (constExt g0) j (res z)) := by
    intro j
    unfold Inst.totalExt Inst.constExt
    exact continuous_finsetSum _ fun ip _ => continuous_const.mul ((continuous_apply ip).comp res_cont)
  refine continuousOn_pi.2 ?_
  rintro ⟨(i | j), p⟩
  · have e : ∀ z, cost (hΛ := hΛ) τ g0 B z ⟨.inl i, p⟩ =
        τ (res z) ⟨i, p⟩ + ∑ j, z (tp j) * g0 j ⟨i, p⟩ := fun z => rfl
    simp only [e]
    have h2 : Continuous fun z : (aug N J Λ hΛ).Flow => ∑ j, z (tp j) * g0 j ⟨i, p⟩ :=
      continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply (tp (hΛ := hΛ) j)).mul (continuous_const (y := g0 j ⟨i, p⟩))
    exact ((continuous_apply (⟨i, p⟩ : N.Path)).comp_continuousOn hτr).add h2.continuousOn
  · have e : ∀ z, cost (hΛ := hΛ) τ g0 B z ⟨.inr j, p⟩ =
        bif (p : Bool) then B j - totalExt (constExt g0) j (res z) else 0 := fun z => rfl
    simp only [e]
    cases (p : Bool)
    · exact continuousOn_const
    · exact (continuous_const.sub (hG j)).continuousOn

end CarbonPricingTraffic.MEJ

open CarbonPricingTraffic CarbonPricingTraffic.Inst CarbonPricingTraffic.MEJ in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
      N.Respects (Inst.constExt g0) B x ∧
      ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0 := by
  classical
  obtain ⟨y, hyF, hyB⟩ := hB
  set G : J → N.Flow → ℝ := fun j w => Inst.totalExt (Inst.constExt g0) j w with hGdef
  set δ : J → ℝ := fun j => B j - G j y with hδdef
  have hδ : ∀ j, 0 < δ j := fun j => sub_pos.2 (hyB j)
  have hgap_cont : ContinuousOn (fun x => ∑ ip, τ x ip * (y ip - x ip)) N.feasible :=
    continuousOn_finsetSum _ fun ip _ =>
      ((continuous_apply ip).comp_continuousOn hτ).mul
        (continuousOn_const.sub (continuous_apply ip).continuousOn)
  set D := sSup ((fun x => ∑ ip, τ x ip * (y ip - x ip)) '' N.feasible) with hDdef
  have hD : ∀ x ∈ N.feasible, ∑ ip, τ x ip * (y ip - x ip) ≤ D := fun x hx =>
    le_csSup ((CarbonPricingTraffic.Aux.feasible_compact N).image_of_continuousOn
      hgap_cont).bddAbove ⟨x, hx, rfl⟩
  set Λ : ℝ := 1 + |D| * ∑ j, 1 / δ j with hΛdef
  have hS0 : 0 ≤ ∑ j, 1 / δ j := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hδ j)).le
  have hΛ : 0 < Λ := by have := mul_nonneg (abs_nonneg D) hS0; linarith
  have hbig : ∀ j, D < Λ * δ j := by
    intro j
    have h1 : 1 / δ j ≤ ∑ k, 1 / δ k :=
      Finset.single_le_sum (f := fun k => 1 / δ k) (fun k _ => (one_div_pos.2 (hδ k)).le)
        (Finset.mem_univ j)
    have h2 : |D| * (1 / δ j) * δ j ≤ |D| * (∑ k, 1 / δ k) * δ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg D)) (hδ j).le
    have h3 : |D| * (1 / δ j) * δ j = |D| := by field_simp [(hδ j).ne']
    have h4 : Λ * δ j = δ j + |D| * (∑ k, 1 / δ k) * δ j := by rw [hΛdef]; ring
    have := le_abs_self D
    linarith [hδ j]
  obtain ⟨z, hzF, hVI, -⟩ := lemma_3_1_wardrop_existence (aug N J Λ hΛ)
    (cost (hΛ := hΛ) τ g0 B) (cost_cont τ hτ g0 B)
  set x := res z with hxdef
  set lam : J → ℝ := fun j => z (tp j) with hlamdef
  have hxF : x ∈ N.feasible := res_feas hzF
  have hl0 : ∀ j, 0 ≤ lam j := fun j => hzF.1 (tp j)
  have hdem : ∀ j, z (tp j) + z (fp j) = Λ := by
    intro j
    have h := hzF.2 (.inr j)
    change (∑ b : Bool, z ⟨.inr j, b⟩) = Λ at h
    rw [Fintype.sum_bool] at h
    exact h
  have hlΛ : ∀ j, lam j ≤ Λ := fun j => by linarith [hzF.1 (fp j), hdem j]
  have hsplit : ∀ w : N.Flow, ∑ ip, pricedCost τ (constExt g0) lam x ip * w ip =
      ∑ ip, τ x ip * w ip + ∑ j, lam j * G j w := by
    intro w
    simp only [pricedCost, constExt, hGdef, totalExt, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
  have hval : ∀ (w : N.Flow) (μ : J → ℝ),
      ∑ ip, cost (hΛ := hΛ) τ g0 B z ip * emb (hΛ := hΛ) w μ ip =
      ∑ j, (B j - G j x) * μ j + ∑ ip, pricedCost τ (constExt g0) lam x ip * w ip := by
    intro w μ
    rw [hsum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [cost, emb, tp, fp, hGdef, x]
  have hz : z = emb (hΛ := hΛ) x lam := by
    funext ip
    rcases ip with ⟨(i | j), p⟩
    · rfl
    · change z ⟨.inr j, p⟩ = bif (p : Bool) then lam j else Λ - lam j
      cases hp : (p : Bool)
      · have : p = false := hp
        subst this; simp; change z (fp j) = Λ - z (tp j); linarith [hdem j]
      · have : p = true := hp
        subst this; rfl
  have hVI' : ∀ w ∈ N.feasible, ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j) → (∀ j, μ j ≤ Λ) →
      ∑ j, (B j - G j x) * lam j + ∑ ip, pricedCost τ (constExt g0) lam x ip * x ip ≤
      ∑ j, (B j - G j x) * μ j + ∑ ip, pricedCost τ (constExt g0) lam x ip * w ip := by
    intro w hw μ h0 h1
    have h := hVI _ (emb_feas hw h0 h1)
    rw [hval] at h
    have h' := hval x lam
    rw [← hz] at h'
    linarith
  have hWE : x ∈ N.WE τ (constExt g0) lam := by
    refine ⟨hxF, fun i p q hp => ?_⟩
    refine CarbonPricingTraffic.Aux2.vi_wardrop N _ x hxF (fun w hw => ?_) i p q hp
    have := hVI' w hw lam hl0 hlΛ
    linarith
  have hprice : ∀ j, ∀ m, 0 ≤ m → m ≤ Λ → (B j - G j x) * lam j ≤ (B j - G j x) * m := by
    intro j m h0 h1
    have h := hVI' x hxF (Function.update lam j m)
      (fun k => by by_cases hk : k = j <;> simp [Function.update, hk, h0, hl0 k])
      (fun k => by by_cases hk : k = j <;> simp [Function.update, hk, h1, hlΛ k])
    have e : ∑ k, (B k - G k x) * Function.update lam j m k =
        ∑ k, (B k - G k x) * lam k + (B j - G j x) * (m - lam j) := by
      have : ∀ k, (B k - G k x) * Function.update lam j m k =
          (B k - G k x) * lam k + if k = j then (B j - G j x) * (m - lam j) else 0 := by
        intro k
        by_cases hk : k = j
        · subst hk; simp; ring
        · simp [Function.update, hk]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e] at h
    nlinarith
  have hviol : ∀ j, B j < G j x → lam j = Λ := by
    intro j hj
    have h := hprice j Λ hΛ.le le_rfl
    have h2 : (B j - G j x) * (lam j - Λ) ≤ 0 := by nlinarith
    have : 0 ≤ lam j - Λ := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith [hlΛ j]
  have hslack : ∀ j, G j x < B j → lam j = 0 := by
    intro j hj
    have h := hprice j 0 le_rfl hΛ.le
    have : lam j ≤ 0 := by nlinarith
    linarith [hl0 j]
  have hresp : ∀ j, G j x ≤ B j := by
    by_contra hc
    push Not at hc
    obtain ⟨j0, hj0⟩ := hc
    have hVy := hVI' y hyF lam hl0 hlΛ
    rw [hsplit, hsplit] at hVy
    have hgap := hD x hxF
    have hterm : ∀ k, lam k * (G k y - G k x) ≤ 0 := by
      intro k
      rcases lt_trichotomy (G k x) (B k) with h | h | h
      · rw [hslack k h, zero_mul]
      · have : G k y - G k x < 0 := by have := hyB k; simp only [hGdef] at h ⊢; linarith
        nlinarith [hl0 k]
      · rw [hviol k h]
        have : G k y - G k x < 0 := by have := hyB k; simp only [hGdef] at h ⊢; linarith
        nlinarith
    have hj0' : lam j0 * (G j0 y - G j0 x) < -D := by
      rw [hviol j0 hj0]
      have := hbig j0
      have : G j0 y - G j0 x < -δ j0 := by simp only [hδdef]; linarith
      nlinarith
    have hsum_le : ∑ k, lam k * (G k y - G k x) ≤ lam j0 * (G j0 y - G j0 x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have : ∑ k ∈ Finset.univ.erase j0, lam k * (G k y - G k x) ≤ 0 :=
        Finset.sum_nonpos fun k _ => hterm k
      linarith
    have hexp : ∑ k, lam k * (G k y - G k x) = ∑ k, lam k * G k y - ∑ k, lam k * G k x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have hgap' : ∑ ip, τ x ip * (y ip - x ip) = ∑ ip, τ x ip * y ip - ∑ ip, τ x ip * x ip := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ip _ => by ring
    have hc0 : ∑ j, (B j - G j x) * lam j = ∑ j, (B j - G j x) * lam j := rfl
    linarith
  refine ⟨lam, hl0, x, hWE, fun j => hresp j, fun j => ?_⟩
  rcases (hresp j).lt_or_eq with h | h
  · rw [hslack j h, zero_mul]
  · change lam j * (G j x - B j) = 0
    rw [h, sub_self, mul_zero]
