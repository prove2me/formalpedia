-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_equilibrium_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:15:00.454674+00:00
-- url     : https://prove2.me/submissions/5473002a-0a8c-4507-9837-b71a3b6b195f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point
import Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1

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
lemma tendsto_pair {N : Inst} {c x : ℕ → N.Flow} {c₀ x₀ : N.Flow}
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

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
      N.Respects (Inst.constExt g0) B x ∧
      ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0 := by
  -- `F*`: feasible flows respecting `B`
  set S : Set N.Flow := {x | x ∈ N.feasible ∧ ∀ j, ∑ ip, g0 j ip * x ip ≤ B j} with hSdef
  have hScl : IsClosed S := by
    have : IsClosed {x : N.Flow | ∀ j, ∑ ip, g0 j ip * x ip ≤ B j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (continuous_lin (g0 j)) continuous_const
    exact (feasible_closed N).inter this
  have hScomp : IsCompact S := (feasible_compact N).of_isClosed_subset hScl fun x hx => hx.1
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hr⟩ := hB
    exact ⟨x, hx, hr⟩
  have hlin : ∀ (c : N.Flow) (x y : N.Flow) (a b : ℝ),
      ∑ ip, c ip * (a • x + b • y) ip = a * ∑ ip, c ip * x ip + b * ∑ ip, c ip * y ip := by
    intro c x y a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨feasible_convex N hx.1 hy.1 ha hb hab, fun j => ?_⟩
    rw [hlin]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 j) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 j) hb
    have : a * B j + b * B j = B j := by rw [← add_mul, hab, one_mul]
    linarith
  let Φ : N.Flow → Set N.Flow :=
    fun u => {x | x ∈ S ∧ ∀ z ∈ S, ∑ ip, τ u ip * x ip ≤ ∑ ip, τ u ip * z ip}
  obtain ⟨u, huS, hfix⟩ := KakPi.kakutani_pi S hScomp hSconv hSne Φ
    (fun u _ x hx => hx.1)
    (fun u _ => by
      obtain ⟨x, hx, hmin⟩ := hScomp.exists_isMinOn hSne (continuous_lin (τ u)).continuousOn
      exact ⟨x, hx, fun z hz => hmin hz⟩)
    (fun u _ => by
      intro x hx y hy a b ha hb hab
      refine ⟨hSconv hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
      rw [hlin]
      have := hx.2 z hz; have := hy.2 z hz
      have : a * ∑ ip, τ u ip * x ip + b * ∑ ip, τ u ip * y ip ≤
          a * ∑ ip, τ u ip * z ip + b * ∑ ip, τ u ip * z ip := by gcongr
      rw [← add_mul, hab, one_mul] at this; exact this)
    (by
      intro x y x₀ y₀ hx hx₀ hxt hy hyt
      refine ⟨hScl.mem_of_tendsto hyt (Filter.Eventually.of_forall fun n => (hy n).1),
        fun z hz => ?_⟩
      have hτt := tendsto_on hτ (fun n => (hx n).1) hx₀.1 hxt
      exact le_of_tendsto_of_tendsto' (tendsto_pair hτt hyt) (tendsto_pair hτt tendsto_const_nhds)
        fun n => (hy n).2 z hz)

  classical
  -- the tight classes
  set G : J → N.Flow → ℝ := fun j w => ∑ ip, g0 j ip * w ip with hGdef
  let J' := {j : J // G j u = B j}
  let g' : J' → N.Flow → N.Flow := Inst.constExt (fun j : J' => g0 j.1)
  have hLP : N.SolvesLP1 τ g' u := by
    refine ⟨huS.1, fun x hx hxj => ?_⟩
    by_contra hlt
    push Not at hlt
    -- move a little from `u` towards `x`
    have hev : ∀ j, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        G j u + ε * (G j x - G j u) ≤ B j := by
      intro j
      by_cases hj : G j u = B j
      · have hx' : G j x ≤ B j := by
          have := hxj ⟨j, hj⟩
          change G j x ≤ G j u at this
          rw [hj] at this; exact this
        filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
        have : ε * (G j x - G j u) ≤ (1 - ε) * 0 + ε * (B j - G j u) := by
          rw [hj, sub_self]; nlinarith [hε.1]
        rw [hj] at this ⊢; nlinarith [hε.1]
      · have hlt' : G j u < B j := lt_of_le_of_ne (huS.2 j) hj
        have hcont : Continuous (fun ε : ℝ => G j u + ε * (G j x - G j u)) :=
          continuous_const.add (continuous_id.mul continuous_const)
        have hc : Filter.Tendsto (fun ε : ℝ => G j u + ε * (G j x - G j u)) (nhds 0)
            (nhds (G j u)) := hcont.tendsto' 0 (G j u) (by simp)
        have h1 : ∀ᶠ ε in nhds (0 : ℝ), G j u + ε * (G j x - G j u) < B j :=
          hc.eventually (eventually_lt_nhds hlt')
        exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds h1).mono fun _ h => h.le
    have hall := (Filter.eventually_all.2 hev).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))
    obtain ⟨ε, hεB, hε⟩ := hall.exists
    set w : N.Flow := u + ε • (x - u) with hw
    have hwF : w ∈ N.feasible := by
      have := feasible_convex N huS.1 hx (sub_nonneg.2 hε.2) hε.1.le (by ring : 1 - ε + ε = 1)
      convert this using 1
      funext ip; simp [hw]; ring
    have hGw : ∀ j, G j w = G j u + ε * (G j x - G j u) := by
      intro j
      simp only [hGdef, hw, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ip _ => by ring
    have hwS : w ∈ S := ⟨hwF, fun j => by have := hGw j; simp only [hGdef] at this; rw [this]; exact hεB j⟩
    have hτw : ∑ ip, τ u ip * w ip = ∑ ip, τ u ip * u ip +
        ε * (∑ ip, τ u ip * x ip - ∑ ip, τ u ip * u ip) := by
      simp only [hw, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ip _ => by ring
    have := hfix.2 w hwS
    rw [hτw] at this
    nlinarith [hε.1]
  obtain ⟨p', hp'0, hp'W⟩ := (theorem_3_1 N τ g' u huS.1).2 hLP
  let price : J → ℝ := fun j => if h : G j u = B j then p' ⟨j, h⟩ else 0
  have hsum : ∀ a : J → ℝ, ∑ j, price j * a j = ∑ j' : J', p' j' * a j'.1 := by
    intro a
    calc ∑ j, price j * a j
        = ∑ j ∈ Finset.univ.filter (fun j => G j u = B j), price j * a j :=
          (Finset.sum_filter_of_ne fun j _ hne => by
            by_contra h; exact hne (by simp [price, h])).symm
      _ = ∑ j' : J', price j'.1 * a j'.1 :=
          Finset.sum_subtype _ (fun j => by simp) (fun j => price j * a j)
      _ = ∑ j' : J', p' j' * a j'.1 := Finset.sum_congr rfl fun j' _ => by simp [price, j'.2]
  have hc : Inst.pricedCost τ (Inst.constExt g0) price u = Inst.pricedCost τ g' p' u := by
    funext ip
    simp only [Inst.pricedCost, g', Inst.constExt]
    rw [hsum (fun j => g0 j ip)]
  refine ⟨price, fun j => ?_, u, ?_, fun j => huS.2 j, fun j => ?_⟩
  · by_cases h : G j u = B j
    · simp [price, h, hp'0]
    · simp [price, h]
  · refine ⟨huS.1, fun i p q hp => ?_⟩
    have := hp'W.2 i p q hp
    change Inst.pricedCost τ (Inst.constExt g0) price u ⟨i, p⟩ ≤
      Inst.pricedCost τ (Inst.constExt g0) price u ⟨i, q⟩
    rw [hc]; exact this
  · by_cases h : G j u = B j
    · change price j * (G j u - B j) = 0
      rw [h, sub_self, mul_zero]
    · simp [price, h]
