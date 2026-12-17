-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:22:48.291681+00:00
-- url     : https://prove2.me/submissions/62a5fb44-62ae-4f5d-aac8-365ab4348ee1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point

namespace KakPi

/-- Kakutani's fixed point theorem on a finite product `ι → ℝ`, with a sequentially closed graph. -/
theorem kakutani_pi {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (hS : IsCompact S)
    (hSc : Convex ℝ S) (hSne : S.Nonempty) (Φ : (ι → ℝ) → Set (ι → ℝ))
    (hΦS : ∀ x ∈ S, Φ x ⊆ S) (hΦne : ∀ x ∈ S, (Φ x).Nonempty)
    (hΦconv : ∀ x ∈ S, Convex ℝ (Φ x))
    (hgraph : ∀ (x y : ℕ → ι → ℝ) (x₀ y₀ : ι → ℝ), (∀ n, x n ∈ S) → x₀ ∈ S →
      Filter.Tendsto x Filter.atTop (nhds x₀) → (∀ n, y n ∈ Φ (x n)) →
      Filter.Tendsto y Filter.atTop (nhds y₀) → y₀ ∈ Φ x₀) :
    ∃ x ∈ S, x ∈ Φ x := by
  have hrank : Module.finrank ℝ (ι → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card ι))) := by simp
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    ContinuousLinearEquiv.ofFinrankEq hrank
  let S' := e '' S
  let Φ' : EuclideanSpace ℝ (Fin (Fintype.card ι)) → Set (EuclideanSpace ℝ (Fin (Fintype.card ι))) :=
    fun y => e '' Φ (e.symm y)
  have hS'c : IsCompact S' := hS.image e.continuous
  have hmem : ∀ y ∈ S', e.symm y ∈ S := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have H1 : ∀ x ∈ S', Kakutani1941.FixedPoint.IsClosedConvexSubset S' (Φ' x) := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hΦS _ (hmem y hy) hz, rfl⟩
    · -- closed: the image of a sequentially closed set
      have hcl : IsClosed (Φ (e.symm y)) := by
        refine isClosed_of_closure_subset fun z hz => ?_
        obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 hz
        exact hgraph (fun _ => e.symm y) w (e.symm y) z (fun _ => hmem y hy) (hmem y hy)
          tendsto_const_nhds hw hwt
      have : Φ' y = e.symm ⁻¹' Φ (e.symm y) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨e.symm z, hz, by simp⟩
      rw [this]; exact hcl.preimage e.symm.continuous
    · exact (hΦconv _ (hmem y hy)).linear_image e.toLinearEquiv.toLinearMap
  have H2 : ∀ x ∈ S', (Φ' x).Nonempty := by
    intro y hy; exact (hΦne _ (hmem y hy)).image _
  have H3 : Kakutani1941.FixedPoint.IsUpperSemicontinuous S' Φ' := by
    intro x y x₀ y₀ hx hx₀ hxt hy hyt
    have h := hgraph (fun n => e.symm (x n)) (fun n => e.symm (y n)) (e.symm x₀) (e.symm y₀)
      (fun n => hmem _ (hx n)) (hmem _ hx₀) ((e.symm.continuous.tendsto _).comp hxt) ?_
      ((e.symm.continuous.tendsto _).comp hyt)
    · exact ⟨e.symm y₀, h, by simp⟩
    · intro n
      obtain ⟨w, hw, hwy⟩ := hy n
      have : w = e.symm (y n) := by rw [← hwy]; simp
      rw [← this]; exact hw

  obtain ⟨y, hyS, hyΦ⟩ := Kakutani1941.FixedPoint.kakutani_fixed_point (S := S')
    hS'c.isBounded hS'c.isClosed (hSc.linear_image e.toLinearEquiv.toLinearMap)
    (hSne.image _) Φ' H1 H2 H3
  refine ⟨e.symm y, hmem y hyS, ?_⟩
  obtain ⟨z, hz, hzy⟩ := hyΦ
  have : z = e.symm y := by rw [← hzy]; simp
  rw [this] at hz; exact hz

end KakPi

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

namespace CarbonPricingTraffic.Aux3

lemma lin_comb {κ : Type} [Fintype κ] (c u v : κ → ℝ) (a b : ℝ) :
    ∑ k, c k * (a * u k + b * v k) = a * ∑ k, c k * u k + b * ∑ k, c k * v k := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_update_mul {κ : Type} [Fintype κ] [DecidableEq κ] (f a : κ → ℝ) (j : κ) (v : ℝ) :
    ∑ k, Function.update f j v k * a k = ∑ k, f k * a k + (v - f j) * a j := by
  have : ∀ k, Function.update f j v k * a k = f k * a k + (if k = j then (v - f j) * a j else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pricedCost_pair {N : Inst} {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (price : J → ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ g price x ip * z ip =
      ∑ ip, τ x ip * z ip + ∑ j, price j * ∑ ip, g j x ip * z ip := by
  simp only [Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.Aux3

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2
  CarbonPricingTraffic.Aux3 in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (α β : J → ℝ)
    (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j)) :
    (∀ B : J → ℝ, N.StrictlyFeasible g B →
        N.BudgetImplementable τ g (fun j => α j / (1 - β j) * B j)) ∧
    ∀ (B : J → ℝ) (y : N.Flow), (∀ j, 0 ≤ B j) → y ∈ N.feasible → N.StrictlyRespects g B y →
      ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
        (∃ x ∈ N.WE τ g price, N.Respects g (fun j => α j / (1 - β j) * B j) x) ∧
        ∀ j, price j ≤ maxGap N τ y / (α j * (B j - Inst.totalExt g j y)) := by
  classical
  have part2 : ∀ (B : J → ℝ) (y : N.Flow), (∀ j, 0 ≤ B j) → y ∈ N.feasible →
      N.StrictlyRespects g B y →
      ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
        (∃ x ∈ N.WE τ g price, N.Respects g (fun j => α j / (1 - β j) * B j) x) ∧
        ∀ j, price j ≤ maxGap N τ y / (α j * (B j - Inst.totalExt g j y)) := by
    intro B y hB0 hy hyB
    set D := maxGap N τ y with hDdef
    have hgap_cont : ContinuousOn (fun x => ∑ ip, τ x ip * (y ip - x ip)) N.feasible :=
      continuousOn_finsetSum _ fun ip _ =>
        ((continuous_apply ip).comp_continuousOn hτ).mul
          (continuousOn_const.sub (continuous_apply ip).continuousOn)
    have hD : ∀ x ∈ N.feasible, ∑ ip, τ x ip * (y ip - x ip) ≤ D := fun x hx =>
      le_csSup ((feasible_compact N).image_of_continuousOn hgap_cont).bddAbove ⟨x, hx, rfl⟩
    set B' : J → ℝ := fun j => α j / (1 - β j) * B j with hB'def
    set δ : J → ℝ := fun j => B j - Inst.totalExt g j y with hδdef
    have hδ : ∀ j, 0 < δ j := fun j => sub_pos.2 (hyB j)
    have hα : ∀ j, 0 < α j := fun j => (hsmooth j).1
    have hβ : ∀ j, 0 < 1 - β j := fun j => sub_pos.2 (hsmooth j).2.2.1
    set M : J → ℝ := fun j => max (D / (α j * δ j)) 0 + 1 with hMdef
    have hM : ∀ j, 0 ≤ M j := fun j => by
      have := le_max_right (D / (α j * δ j)) 0; simp only [hMdef]; linarith
    -- the product space `F × Λ` inside `ℝ^{P ⊕ J}`
    let xp : (N.Path ⊕ J → ℝ) → N.Flow := fun w ip => w (Sum.inl ip)
    let lp : (N.Path ⊕ J → ℝ) → (J → ℝ) := fun w j => w (Sum.inr j)
    have hxp : Continuous xp := continuous_pi fun ip => continuous_apply _
    have hlp : Continuous lp := continuous_pi fun j => continuous_apply _
    let S : Set (N.Path ⊕ J → ℝ) := {w | xp w ∈ N.feasible ∧ ∀ j, 0 ≤ lp w j ∧ lp w j ≤ M j}
    let cost : (N.Path ⊕ J → ℝ) → N.Flow := fun w => Inst.pricedCost τ g (lp w) (xp w)
    let ex : (N.Path ⊕ J → ℝ) → J → ℝ := fun w j => Inst.totalExt g j (xp w) - B' j
    let Φ : (N.Path ⊕ J → ℝ) → Set (N.Path ⊕ J → ℝ) := fun w => {w' | w' ∈ S ∧
      (∀ z ∈ N.feasible, ∑ ip, cost w ip * xp w' ip ≤ ∑ ip, cost w ip * z ip) ∧
      (∀ μ : J → ℝ, (∀ j, 0 ≤ μ j ∧ μ j ≤ M j) → ∑ j, μ j * ex w j ≤ ∑ j, lp w' j * ex w j)}
    have hScl : IsClosed S := by
      have h2 : IsClosed {w : N.Path ⊕ J → ℝ | ∀ j, 0 ≤ lp w j ∧ lp w j ≤ M j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j => IsClosed.inter
          (isClosed_le continuous_const ((continuous_apply j).comp hlp))
          (isClosed_le ((continuous_apply j).comp hlp) continuous_const)
      exact IsClosed.inter ((feasible_closed N).preimage hxp) h2
    have hScomp : IsCompact S := by
      refine (isCompact_Icc (a := (0 : N.Path ⊕ J → ℝ))
        (b := Sum.elim (fun ip => N.d ip.1) M)).of_isClosed_subset hScl fun w hw => ⟨?_, ?_⟩
      · rintro (ip | j)
        · exact hw.1.1 ip
        · exact (hw.2 j).1
      · rintro (ip | j)
        · exact feasible_le N hw.1 ip
        · exact (hw.2 j).2
    have hSne : S.Nonempty := ⟨Sum.elim y (fun _ => 0), hy, fun j => ⟨le_refl _, hM j⟩⟩
    have hSconv : Convex ℝ S := by
      intro w1 hw1 w2 hw2 a b ha hb hab
      refine ⟨feasible_convex N hw1.1 hw2.1 ha hb hab, fun j => ⟨?_, ?_⟩⟩
      · show 0 ≤ a * w1 (Sum.inr j) + b * w2 (Sum.inr j)
        exact add_nonneg (mul_nonneg ha (hw1.2 j).1) (mul_nonneg hb (hw2.2 j).1)
      · show a * w1 (Sum.inr j) + b * w2 (Sum.inr j) ≤ M j
        have h1 := mul_le_mul_of_nonneg_left (hw1.2 j).2 ha
        have h2 := mul_le_mul_of_nonneg_left (hw2.2 j).2 hb
        have : a * M j + b * M j = M j := by rw [← add_mul, hab, one_mul]
        linarith
    have hcost_t : ∀ (w : ℕ → N.Path ⊕ J → ℝ) (w₀ : N.Path ⊕ J → ℝ), (∀ n, w n ∈ S) → w₀ ∈ S →
        Filter.Tendsto w Filter.atTop (nhds w₀) →
        Filter.Tendsto (fun n => cost (w n)) Filter.atTop (nhds (cost w₀)) ∧
        ∀ j, Filter.Tendsto (fun n => ex (w n) j) Filter.atTop (nhds (ex w₀ j)) := by
      intro w w₀ hw hw₀ ht
      have hxt : Filter.Tendsto (fun n => xp (w n)) Filter.atTop (nhds (xp w₀)) :=
        (hxp.tendsto _).comp ht
      have hlt : Filter.Tendsto (fun n => lp (w n)) Filter.atTop (nhds (lp w₀)) :=
        (hlp.tendsto _).comp ht
      have hτt := tendsto_on hτ (fun n => (hw n).1) hw₀.1 hxt
      have hgt := fun j => tendsto_on (hg j) (fun n => (hw n).1) hw₀.1 hxt
      refine ⟨tendsto_pi_nhds.2 fun ip => ?_, fun j => ?_⟩
      · simp only [cost, Inst.pricedCost]
        refine (((continuous_apply ip).tendsto _).comp hτt).add
          (tendsto_finsetSum _ fun j _ => ?_)
        exact (((continuous_apply j).tendsto _).comp hlt).mul
          (((continuous_apply ip).tendsto _).comp (hgt j))
      · simp only [ex, Inst.totalExt]
        exact (tendsto_pair (hgt j) hxt).sub tendsto_const_nhds
    obtain ⟨w, hwS, hwΦ⟩ := KakPi.kakutani_pi S hScomp hSconv hSne Φ
      (fun w _ w' hw' => hw'.1)
      (fun w hw => by
        obtain ⟨x', hx', hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N)
          (continuous_lin (cost w)).continuousOn
        let l' : J → ℝ := fun j => if 0 ≤ ex w j then M j else 0
        refine ⟨Sum.elim x' l', ⟨hx', fun j => ?_⟩, fun z hz => hmin hz, fun μ hμ => ?_⟩
        · show 0 ≤ l' j ∧ l' j ≤ M j
          simp only [l']; split_ifs
          · exact ⟨hM j, le_refl _⟩
          · exact ⟨le_refl _, hM j⟩
        · refine Finset.sum_le_sum fun j _ => ?_
          show μ j * ex w j ≤ l' j * ex w j
          simp only [l']; split_ifs with h
          · exact mul_le_mul_of_nonneg_right (hμ j).2 h
          · push Not at h; simp only [zero_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (hμ j).1 h.le)
      (fun w hw => by
        intro w1 hw1 w2 hw2 a b ha hb hab
        refine ⟨hSconv hw1.1 hw2.1 ha hb hab, fun z hz => ?_, fun μ hμ => ?_⟩
        · show ∑ ip, cost w ip * (a * w1 (Sum.inl ip) + b * w2 (Sum.inl ip)) ≤ _
          rw [lin_comb]
          have h1 := mul_le_mul_of_nonneg_left (hw1.2.1 z hz) ha
          have h2 := mul_le_mul_of_nonneg_left (hw2.2.1 z hz) hb
          have : a * ∑ ip, cost w ip * z ip + b * ∑ ip, cost w ip * z ip =
              ∑ ip, cost w ip * z ip := by rw [← add_mul, hab, one_mul]
          simp only [xp] at h1 h2
          linarith
        · show _ ≤ ∑ j, (a * w1 (Sum.inr j) + b * w2 (Sum.inr j)) * ex w j
          have e : ∑ j, (a * w1 (Sum.inr j) + b * w2 (Sum.inr j)) * ex w j =
              a * ∑ j, lp w1 j * ex w j + b * ∑ j, lp w2 j * ex w j := by
            simp only [lp, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
          rw [e]
          have h1 := mul_le_mul_of_nonneg_left (hw1.2.2 μ hμ) ha
          have h2 := mul_le_mul_of_nonneg_left (hw2.2.2 μ hμ) hb
          have : a * ∑ j, μ j * ex w j + b * ∑ j, μ j * ex w j = ∑ j, μ j * ex w j := by
            rw [← add_mul, hab, one_mul]
          linarith)
      (by
        intro w w' w₀ w'₀ hw hw₀ hwt hw' hw't
        obtain ⟨hct, hext⟩ := hcost_t w w₀ hw hw₀ hwt
        have hx't : Filter.Tendsto (fun n => xp (w' n)) Filter.atTop (nhds (xp w'₀)) :=
          (hxp.tendsto _).comp hw't
        have hl't : Filter.Tendsto (fun n => lp (w' n)) Filter.atTop (nhds (lp w'₀)) :=
          (hlp.tendsto _).comp hw't
        refine ⟨hScl.mem_of_tendsto hw't (Filter.Eventually.of_forall fun n => (hw' n).1),
          fun z hz => ?_, fun μ hμ => ?_⟩
        · exact le_of_tendsto_of_tendsto' (tendsto_pair hct hx't)
            (tendsto_pair hct tendsto_const_nhds) fun n => (hw' n).2.1 z hz
        · have hext' : Filter.Tendsto (fun n => ex (w n)) Filter.atTop (nhds (ex w₀)) :=
            tendsto_pi_nhds.2 hext
          exact le_of_tendsto_of_tendsto' (tendsto_pair tendsto_const_nhds hext')
            (tendsto_pair hl't hext') fun n => (hw' n).2.2 μ hμ)
    -- the fixed point
    set xs := xp w with hxsdef
    set ls := lp w with hlsdef
    have hxsF : xs ∈ N.feasible := hwS.1
    have hls0 : ∀ j, 0 ≤ ls j := fun j => (hwS.2 j).1
    have hlsM : ∀ j, ls j ≤ M j := fun j => (hwS.2 j).2
    have hVI : ∀ z ∈ N.feasible, ∑ ip, cost w ip * xs ip ≤ ∑ ip, cost w ip * z ip := hwΦ.2.1
    have hmax := hwΦ.2.2
    -- complementary slackness of the price component
    have hcs1 : ∀ j, 0 ≤ ls j * ex w j := by
      intro j
      have := hmax (Function.update ls j 0) (fun k => by
        by_cases hk : k = j
        · subst hk; simp [hM k]
        · simp [hk, hls0 k, hlsM k])
      rw [sum_update_mul] at this
      linarith
    have hcs2 : ∀ j, 0 < ex w j → M j ≤ ls j := by
      intro j hj
      have := hmax (Function.update ls j (M j)) (fun k => by
        by_cases hk : k = j
        · subst hk; simp [hM k]
        · simp [hk, hls0 k, hlsM k])
      rw [sum_update_mul] at this
      by_contra h; push Not at h
      have := mul_pos (sub_pos.2 h) hj
      linarith
    -- the key inequality
    have hkey : ∀ j, ls j * (α j * δ j) ≤
        ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) := by
      intro j
      have hsm := (hsmooth j).2.2.2.2 xs hxsF y hy
      have hB' : (1 - β j) * B' j = α j * B j := by
        simp only [hB'def]; field_simp [(hβ j).ne']
      have hexj : ex w j = Inst.totalExt g j xs - B' j := rfl
      have h1 : (1 - β j) * (ls j * ex w j) ≥ 0 := mul_nonneg (hβ j).le (hcs1 j)
      have h2 : ls j * (α j * δ j) + (1 - β j) * (ls j * ex w j) ≤
          ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) := by
        have : α j * δ j + (1 - β j) * ex w j ≤
            Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip := by
          simp only [hδdef, Inst.totalExt] at hexj hsm ⊢
          rw [hexj]
          nlinarith [hB']
        nlinarith [mul_le_mul_of_nonneg_left this (hls0 j)]
      linarith
    have hsumkey : ∑ j, ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) ≤ D := by
      have hv := hVI y hy
      simp only [cost] at hv
      rw [pricedCost_pair, pricedCost_pair] at hv
      have hDx := hD xs hxsF
      have e1 : ∑ ip, τ xs ip * (y ip - xs ip) = ∑ ip, τ xs ip * y ip - ∑ ip, τ xs ip * xs ip := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      have e2 : ∑ j, ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) =
          ∑ j, ls j * ∑ ip, g j xs ip * xs ip - ∑ j, ls j * ∑ ip, g j xs ip * y ip := by
        simp only [Inst.totalExt, mul_sub, Finset.sum_sub_distrib]
      rw [e2]; rw [e1] at hDx
      linarith
    have hbound : ∀ j, ls j ≤ D / (α j * δ j) := by
      intro j
      rw [le_div_iff₀ (mul_pos (hα j) (hδ j))]
      calc ls j * (α j * δ j) ≤ ∑ k, ls k * (α k * δ k) :=
            Finset.single_le_sum (f := fun k => ls k * (α k * δ k))
              (fun k _ => mul_nonneg (hls0 k) (mul_pos (hα k) (hδ k)).le) (Finset.mem_univ j)
        _ ≤ ∑ k, ls k * (Inst.totalExt g k xs - ∑ ip, g k xs ip * y ip) :=
            Finset.sum_le_sum fun k _ => hkey k
        _ ≤ D := hsumkey
    refine ⟨ls, hls0, ⟨xs, ⟨hxsF, fun i p q hp => vi_wardrop N (cost w) xs hxsF hVI i p q hp⟩,
      fun j => ?_⟩, hbound⟩
    by_contra hcon
    push Not at hcon
    have := hcs2 j (by simp only [ex]; linarith)
    have : D / (α j * δ j) < M j := by
      simp only [hMdef]; linarith [le_max_left (D / (α j * δ j)) 0]
    linarith [hbound j]
  refine ⟨fun B ⟨hB0, y, hy, hyB⟩ => ?_, part2⟩
  obtain ⟨price, hprice, ⟨x, hxWE, hxB⟩, -⟩ := part2 B y hB0 hy hyB
  refine ⟨fun j => ?_, x, ⟨price, hprice, hxWE⟩, hxB⟩
  exact mul_nonneg (div_nonneg (hsmooth j).1.le (sub_pos.2 (hsmooth j).2.2.1).le) (hB0 j)
