-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:14:44.691397+00:00
-- url     : https://prove2.me/submissions/403b2510-5a1e-4319-8232-fac9109feb44

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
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

namespace CarbonPricingTraffic.WEx

open CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2

/-- Existence of Wardrop equilibria for costs continuous on `F` (Kakutani). -/
lemma wardrop_exists (N : Inst) (c : N.Flow → N.Flow) (hc : ContinuousOn c N.feasible) :
    ∃ x, N.IsWardrop c x := by
  set S := N.feasible
  have hlin : ∀ (c : N.Flow) (x y : N.Flow) (a b : ℝ),
      ∑ ip, c ip * (a • x + b • y) ip = a * ∑ ip, c ip * x ip + b * ∑ ip, c ip * y ip := by
    intro c x y a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  let Φ : N.Flow → Set N.Flow :=
    fun u => {x | x ∈ S ∧ ∀ z ∈ S, ∑ ip, c u ip * x ip ≤ ∑ ip, c u ip * z ip}
  obtain ⟨u, huS, hfix⟩ := KakPi.kakutani_pi S (feasible_compact N) (feasible_convex N)
    (feasible_nonempty N) Φ
    (fun u _ x hx => hx.1)
    (fun u _ => by
      obtain ⟨x, hx, hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N)
        (continuous_lin (c u)).continuousOn
      exact ⟨x, hx, fun z hz => hmin hz⟩)
    (fun u _ => by
      intro x hx y hy a b ha hb hab
      refine ⟨feasible_convex N hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
      rw [hlin]
      have := hx.2 z hz; have := hy.2 z hz
      have : a * ∑ ip, c u ip * x ip + b * ∑ ip, c u ip * y ip ≤
          a * ∑ ip, c u ip * z ip + b * ∑ ip, c u ip * z ip := by gcongr
      rw [← add_mul, hab, one_mul] at this; exact this)
    (by
      intro x y x₀ y₀ hx hx₀ hxt hy hyt
      refine ⟨(feasible_closed N).mem_of_tendsto hyt (Filter.Eventually.of_forall fun n => (hy n).1),
        fun z hz => ?_⟩
      have hct := tendsto_on hc (fun n => hx n) hx₀ hxt
      exact le_of_tendsto_of_tendsto' (tendsto_pair hct hyt) (tendsto_pair hct tendsto_const_nhds)
        fun n => (hy n).2 z hz)
  exact ⟨u, huS, fun i p q hp => vi_wardrop N (c u) u huS hfix.2 i p q hp⟩

end CarbonPricingTraffic.WEx
namespace CarbonPricingTraffic.C31

open CarbonPricingTraffic.Aux CarbonPricingTraffic.WEx Inst

variable {N : Inst}

lemma gStar_spec (g0 : N.Path → ℝ) (i : N.I) :
    (∃ q : N.P i, g0 ⟨i, q⟩ = gStar g0 i) ∧ ∀ p : N.P i, gStar g0 i ≤ g0 ⟨i, p⟩ := by
  have hset : {r | ∃ p : N.P i, r = g0 ⟨i, p⟩} = Set.range fun p : N.P i => g0 ⟨i, p⟩ := by
    ext r; simp [eq_comm]
  have hfin := Set.finite_range fun p : N.P i => g0 ⟨i, p⟩
  have hne := Set.range_nonempty fun p : N.P i => g0 ⟨i, p⟩
  unfold gStar; rw [hset]
  refine ⟨?_, fun p => csInf_le hfin.bddBelow ⟨p, rfl⟩⟩
  obtain ⟨q, hq⟩ := hne.csInf_mem hfin
  exact ⟨q, hq⟩

lemma gCirc_spec (g0 : N.Path → ℝ) (i : N.I) (h : ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩) :
    gStar g0 i < gCirc g0 i ∧ ∀ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ → gCirc g0 i ≤ g0 ⟨i, p⟩ := by
  set T := {r | ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ ∧ r = g0 ⟨i, p⟩}
  have hfin : T.Finite := (Set.finite_range fun p : N.P i => g0 ⟨i, p⟩).subset
    (by rintro r ⟨p, -, rfl⟩; exact ⟨p, rfl⟩)
  have hne : T.Nonempty := by obtain ⟨p, hp⟩ := h; exact ⟨_, p, hp, rfl⟩
  refine ⟨?_, fun p hp => csInf_le hfin.bddBelow ⟨p, hp, rfl⟩⟩
  obtain ⟨p, hp, hpe⟩ := hne.csInf_mem hfin
  unfold gCirc; rw [hpe]; exact hp

lemma tau_bounds {τ : N.Flow → N.Flow} (hτ : ContinuousOn τ N.feasible) (i : N.I)
    (x : N.Flow) (hx : x ∈ N.feasible) (p : N.P i) :
    tauInf τ i ≤ τ x ⟨i, p⟩ ∧ τ x ⟨i, p⟩ ≤ tauSup τ i := by
  obtain ⟨C, hC⟩ := (feasible_compact N).exists_bound_of_continuousOn hτ
  have hb : ∀ y ∈ N.feasible, ∀ q : N.P i, |τ y ⟨i, q⟩| ≤ C := fun y hy q =>
    (norm_le_pi_norm (τ y) ⟨i, q⟩).trans (hC y hy)
  refine ⟨csInf_le ⟨-C, ?_⟩ ⟨x, hx, p, rfl⟩, le_csSup ⟨C, ?_⟩ ⟨x, hx, p, rfl⟩⟩
  · rintro r ⟨y, hy, q, rfl⟩; exact (abs_le.1 (hb y hy q)).1
  · rintro r ⟨y, hy, q, rfl⟩; exact (abs_le.1 (hb y hy q)).2

lemma pc_apply (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (t : ℝ) (x : N.Flow) (ip : N.Path) :
    pricedCost τ (N.single g0) (fun _ => t) x ip = τ x ip + t * g0 ip := by
  simp [pricedCost, Inst.single]

/-- Above the threshold only paths of minimal externality carry flow. -/
lemma only_cheapest {τ : N.Flow → N.Flow} (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (hterm : ∀ i, cor31Term τ g0 i < t) (x : N.Flow)
    (hx : x ∈ N.WE1 τ g0 t) (i : N.I) (p : N.P i) (hp : 0 < x ⟨i, p⟩) :
    g0 ⟨i, p⟩ = gStar g0 i := by
  obtain ⟨⟨q, hq⟩, hle⟩ := gStar_spec g0 i
  by_contra hne
  have hlt : gStar g0 i < g0 ⟨i, p⟩ := lt_of_le_of_ne (hle p) (Ne.symm hne)
  have hex : ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ := ⟨p, hlt⟩
  obtain ⟨hgc, hgcle⟩ := gCirc_spec g0 i hex
  have hw := hx.2 i p q hp
  rw [pc_apply, pc_apply] at hw
  have hT := hterm i
  unfold cor31Term at hT
  rw [if_pos hex, div_lt_iff₀ (by linarith)] at hT
  obtain ⟨hp1, hp2⟩ := tau_bounds hτ i x hx.1 p
  obtain ⟨hq1, hq2⟩ := tau_bounds hτ i x hx.1 q
  have h1 : t * (gCirc g0 i - gStar g0 i) ≤ t * (g0 ⟨i, p⟩ - g0 ⟨i, q⟩) := by
    rw [hq]; exact mul_le_mul_of_nonneg_left (by linarith [hgcle p hlt]) ht0
  nlinarith

lemma G1_eq_min {τ : N.Flow → N.Flow} (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (hterm : ∀ i, cor31Term τ g0 i < t) (x : N.Flow)
    (hx : x ∈ N.WE1 τ g0 t) (y : N.Flow) (hy : y ∈ N.feasible) : N.G1 g0 x ≤ N.G1 g0 y := by
  have hxs : ∀ ip : N.Path, g0 ip * x ip = gStar g0 ip.1 * x ip := by
    rintro ⟨i, p⟩
    rcases (hx.1.1 ⟨i, p⟩).lt_or_eq with h | h
    · rw [only_cheapest hτ g0 t ht0 hterm x hx i p h]
    · rw [← h]; ring
  have hys : ∀ ip : N.Path, gStar g0 ip.1 * y ip ≤ g0 ip * y ip := by
    rintro ⟨i, p⟩; exact mul_le_mul_of_nonneg_right ((gStar_spec g0 i).2 p) (hy.1 _)
  have hsum : ∀ z ∈ N.feasible, ∑ ip : N.Path, gStar g0 ip.1 * z ip = ∑ i, gStar g0 i * N.d i := by
    intro z hz
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [← Finset.mul_sum, hz.2 i]
  calc N.G1 g0 x = ∑ ip : N.Path, gStar g0 ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hxs ip
    _ = ∑ ip : N.Path, gStar g0 ip.1 * y ip := by rw [hsum x hx.1, hsum y hy]
    _ ≤ N.G1 g0 y := Finset.sum_le_sum fun ip _ => hys ip

end CarbonPricingTraffic.C31

namespace CarbonPricingTraffic.T33

open Set Pointwise CarbonPricingTraffic.Aux

variable (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ)

/-- The budget vector `G(x)`. -/
def Gv (x : N.Flow) : J → ℝ := fun j => ∑ ip, g0 j ip * x ip

/-- `G` as a linear map. -/
noncomputable def GLin : N.Flow →ₗ[ℝ] (J → ℝ) where
  toFun := Gv N g0
  map_add' x y := by
    funext j; simp only [Gv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j; simp only [Gv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

open Classical in
/-- The pure flow routing every commodity `i` on the path `σ i`. -/
noncomputable def pure (σ : (i : N.I) → N.P i) : N.Flow :=
  fun ip => if ip.2 = σ ip.1 then N.d ip.1 else 0

variable {N}

lemma pure_feas (σ : (i : N.I) → N.P i) : pure N σ ∈ N.feasible := by
  classical
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [pure]; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp [pure]

/-- Every feasible flow is a convex combination of pure flows. -/
lemma feas_hull {x : N.Flow} (hx : x ∈ N.feasible) :
    x ∈ convexHull ℝ (range (pure N)) := by
  classical
  set w : (σ : (i : N.I) → N.P i) → ℝ := fun σ => ∏ i, x ⟨i, σ i⟩ / N.d i with hw
  have hw0 : ∀ σ ∈ (Finset.univ : Finset ((i : N.I) → N.P i)), 0 ≤ w σ := fun σ _ =>
    Finset.prod_nonneg fun i _ => div_nonneg (hx.1 _) (N.d_pos i).le
  have hprod : ∀ f : (i : N.I) → N.P i → ℝ,
      ∑ σ : ((i : N.I) → N.P i), ∏ i, f i (σ i) = ∏ i, ∑ p, f i p := by
    intro f
    rw [Finset.prod_univ_sum]; simp
  have hsum1 : ∑ σ, w σ = 1 := by
    rw [hw, hprod (fun i p => x ⟨i, p⟩ / N.d i)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Finset.sum_div, hx.2 i, div_self (N.d_pos i).ne']
  have hmem := Finset.centerMass_mem_convexHull (Finset.univ : Finset ((i : N.I) → N.P i))
    hw0 (by rw [hsum1]; exact one_pos) (z := pure N) fun σ _ => mem_range_self σ
  convert hmem using 1
  rw [Finset.centerMass, hsum1, inv_one, one_smul]
  funext ip
  obtain ⟨i, p⟩ := ip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pure]
  -- marginal of the product weights
  set f : (k : N.I) → N.P k → ℝ := fun k q =>
    x ⟨k, q⟩ / N.d k * (if k = i then (if (⟨k, q⟩ : N.Path) = ⟨i, p⟩ then 1 else 0) else 1) with hf
  have hL : ∀ σ : ((k : N.I) → N.P k), (w σ * if p = σ i then N.d i else 0) =
      N.d i * ∏ k, f k (σ k) := by
    intro σ
    rw [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, if_true, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [hw]
    by_cases h : p = σ i
    · subst h; simp only [if_true, mul_one]
      ring
    · have h' : ¬ σ i = p := fun e => h e.symm
      simp only [h, h', if_false, mul_zero]
  rw [Finset.sum_congr rfl fun σ _ => hL σ, ← Finset.mul_sum, hprod f, hf]
  rw [Finset.prod_eq_single i]
  · simp only [if_true, Sigma.mk.inj_iff, heq_eq_eq, true_and, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    field_simp [(N.d_pos i).ne']
  · intro k _ hk
    simp only [hk, if_false, mul_one]
    rw [← Finset.sum_div, hx.2 k, div_self (N.d_pos k).ne']
  · simp

/-- The budget vectors of feasible flows lie in the hull of the pure budget vectors. -/
lemma G_hull {x : N.Flow} (hx : x ∈ N.feasible) :
    Gv N g0 x ∈ convexHull ℝ (range fun σ => Gv N g0 (pure N σ)) := by
  have h := mem_image_of_mem (GLin N g0) (feas_hull hx)
  rw [LinearMap.image_convexHull, ← range_comp] at h
  exact h

/-- The hull of the pure budget vectors consists of budget vectors of feasible flows. -/
lemma hull_G {c : J → ℝ} (hc : c ∈ convexHull ℝ (range fun σ => Gv N g0 (pure N σ))) :
    ∃ x ∈ N.feasible, Gv N g0 x = c := by
  have hconv : Convex ℝ ((GLin N g0) '' N.feasible) := (feasible_convex N).linear_image _
  have hsub : range (fun σ => Gv N g0 (pure N σ)) ⊆ (GLin N g0) '' N.feasible := by
    rintro _ ⟨σ, rfl⟩; exact ⟨pure N σ, pure_feas σ, rfl⟩
  obtain ⟨x, hx, hxc⟩ := convexHull_min hsub hconv hc
  exact ⟨x, hx, hxc⟩

end CarbonPricingTraffic.T33

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.WEx CarbonPricingTraffic.C31
  CarbonPricingTraffic.T33 Set Pointwise in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (B : J → ℝ) (hB : N.Extremal (Inst.constExt g0) B) :
    N.StrictlyImplementable τ (Inst.constExt g0) B := by
  classical
  obtain ⟨⟨hB0, y, hy, hyB⟩, hExt⟩ := hB
  have htot : ∀ j x, Inst.totalExt (Inst.constExt g0) j x = Gv N g0 x j := fun j x => rfl
  have hGnn : ∀ x ∈ N.feasible, ∀ j, 0 ≤ Gv N g0 x j := fun x hx j =>
    Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 j ip) (hx.1 ip)
  -- budget vectors of feasible flows are feasible budgets
  have hfeasG : ∀ c, c ∈ convexHull ℝ (range fun σ => Gv N g0 (pure N σ)) →
      N.BudgetFeasible (Inst.constExt g0) c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := hull_G g0 hc
    exact ⟨hGnn x hx, x, hx, fun j => le_refl _⟩
  -- an extremal budget is an extreme point of every hull of feasible budgets containing it
  have hext_pt : ∀ x₁ x₂ : J → ℝ, N.BudgetFeasible (Inst.constExt g0) x₁ →
      N.BudgetFeasible (Inst.constExt g0) x₂ → B ∈ openSegment ℝ x₁ x₂ → x₁ = B ∧ x₂ = B := by
    intro x₁ x₂ h1 h2 hseg
    obtain ⟨a, b, ha, hb, hab, hB'⟩ := hseg
    by_cases h12 : x₁ = x₂
    · subst h12; rw [← add_smul, hab, one_smul] at hB'; exact ⟨hB', hB'⟩
    · exact absurd (by rw [← hB', show b = 1 - a by linarith])
        (hExt x₁ x₂ a h1 h2 h12 ha (by linarith))
  set V := range fun σ => Gv N g0 (pure N σ) with hVdef
  set W := V \ {B} with hWdef
  have hcont : ∀ price : J → ℝ, ContinuousOn (Inst.pricedCost τ (Inst.constExt g0) price)
      N.feasible := fun price =>
    continuousOn_pi.2 fun ip => ((continuous_apply ip).comp_continuousOn hτ).add
      (continuousOn_const : ContinuousOn (fun _ : N.Flow => ∑ j, price j * g0 j ip) _)
  rcases W.eq_empty_or_nonempty with hW | hW
  · -- every feasible flow has budget vector `B`
    have hall : ∀ x ∈ N.feasible, Gv N g0 x = B := by
      intro x hx
      have hsub : V ⊆ {B} := by
        intro v hv; by_contra hne; exact (hW ▸ (show v ∈ W from ⟨hv, hne⟩) : v ∈ (∅ : Set _))
      have := convexHull_mono hsub (G_hull g0 hx)
      rwa [convexHull_singleton, mem_singleton_iff] at this
    obtain ⟨x, hx⟩ := wardrop_exists N _ (hcont fun _ => 0)
    refine ⟨hB0, fun _ => 0, fun _ => le_refl _, ⟨x, hx, fun j => ?_⟩, fun x hx j => ?_⟩
    · rw [htot, hall x hx.1]
    · rw [htot, hall x hx.1]
  -- separate `B` from `conv W + ℝ^J_{≥0}`
  set C := convexHull ℝ W + Ici (0 : J → ℝ) with hCdef
  have hWfin : W.Finite := (finite_range _).diff
  have hCconv : Convex ℝ C := (convex_convexHull ℝ W).add (convex_Ici (0 : J → ℝ))
  have hCcl : IsClosed C := IsClosed.add_left_of_isCompact isClosed_Ici (hWfin.isCompact_convexHull (𝕜 := ℝ))
  have hWV : convexHull ℝ W ⊆ convexHull ℝ V := convexHull_mono diff_subset
  have hBC : B ∉ C := by
    rintro ⟨c, hc, r, hr, hcr⟩
    replace hcr : c + r = B := hcr
    have hcf := hfeasG c (hWV hc)
    have hr0 : (0 : J → ℝ) ≤ r := hr
    by_cases hrz : r = 0
    · subst hrz
      rw [add_zero] at hcr; subst hcr
      have hext : c ∈ (convexHull ℝ W).extremePoints ℝ := by
        rw [mem_extremePoints]
        exact ⟨hc, fun x₁ h1 x₂ h2 hseg => hext_pt x₁ x₂ (hfeasG _ (hWV h1)) (hfeasG _ (hWV h2)) hseg⟩
      exact (extremePoints_convexHull_subset hext).2 rfl
    · have h2f : N.BudgetFeasible (Inst.constExt g0) (B + r) := by
        obtain ⟨x, hx, hxr⟩ := hcf.2
        refine ⟨fun j => add_nonneg (hB0 j) (hr0 j), x, hx, fun j => ?_⟩
        have h1 := hxr j; have e := congrFun hcr j
        have hrj : 0 ≤ r j := hr0 j
        simp only [Pi.add_apply] at e ⊢; linarith
      have hne : c ≠ B + r := by
        intro h; apply hrz; funext j
        have := congrFun h j; have := congrFun hcr j
        simp only [Pi.add_apply, Pi.zero_apply] at *; linarith
      refine hExt c (B + r) (1 / 2) hcf h2f hne (by norm_num) (by norm_num) ?_
      funext j; have := congrFun hcr j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *; linarith
  obtain ⟨f, u, hfB, hfC⟩ := geometric_hahn_banach_point_closed hCconv hCcl hBC
  set lam : J → ℝ := fun j => f (Pi.single j 1) with hlamdef
  have hf_apply : ∀ z : J → ℝ, f z = ∑ j, lam j * z j := by
    intro z
    have hz : z = ∑ j, z j • (Pi.single j (1 : ℝ) : J → ℝ) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]; simp only [map_smul, smul_eq_mul, hlamdef]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨w0, hw0⟩ := hW
  have hc0 : w0 ∈ convexHull ℝ W := subset_convexHull ℝ W hw0
  have hlam : ∀ j, 0 ≤ lam j := by
    intro j; by_contra hneg; push Not at hneg
    have hu : u < f w0 := by simpa using hfC (w0 + 0) (add_mem_add hc0 (mem_Ici.2 le_rfl))
    set s := (f w0 - u) / (-lam j)
    have hs : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hmem : w0 + s • (Pi.single j 1 : J → ℝ) ∈ C := add_mem_add hc0 (fun k => by
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply]
      split_ifs <;> simp [hs])
    have := hfC _ hmem
    rw [map_add, map_smul, smul_eq_mul] at this
    have e : s * lam j = -(f w0 - u) := by
      have hl : lam j ≠ 0 := hneg.ne
      simp only [s]; field_simp
    rw [show f (Pi.single j 1) = lam j from rfl, e] at this
    linarith
  -- the only point of `conv V` where `f` is at most `f B` is `B`
  have hkey : ∀ z ∈ convexHull ℝ V, f z ≤ f B → z = B := by
    intro z hz hzB
    have hVsub : V ⊆ insert B W := fun v hv => by
      by_cases h : v = B
      · exact Or.inl h
      · exact Or.inr ⟨hv, h⟩
    have hz' := convexHull_mono hVsub hz
    rw [convexHull_insert ⟨w0, hw0⟩, mem_convexJoin] at hz'
    obtain ⟨a, ha, c, hc, hzseg⟩ := hz'
    rw [mem_singleton_iff] at ha; rw [ha] at hzseg
    obtain ⟨θ1, θ2, h1, h2, h12, rfl⟩ := hzseg
    have hfc : f B < f c := by
      have := hfC (c + 0) (add_mem_add hc (mem_Ici.2 le_rfl)); rw [add_zero] at this; linarith
    rcases h2.lt_or_eq with h2p | h2z
    · exfalso
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzB
      rw [show θ1 = 1 - θ2 by linarith] at hzB; nlinarith [mul_pos h2p (sub_pos.2 hfc)]
    · subst h2z; rw [zero_smul, add_zero, show θ1 = 1 by linarith, one_smul]
  -- threshold prices `t λ`
  set h : N.Path → ℝ := fun ip => ∑ j, lam j * g0 j ip with hhdef
  set t : ℝ := ∑ i, |Inst.cor31Term τ h i| + 1 with htdef
  have ht0 : 0 ≤ t := by positivity
  have hterm : ∀ i, Inst.cor31Term τ h i < t := fun i =>
    lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Inst.cor31Term τ h i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (lt_add_one _)
  have hWEeq : N.WE τ (Inst.constExt g0) (fun j => t * lam j) = N.WE1 τ h t := by
    have : Inst.pricedCost τ (Inst.constExt g0) (fun j => t * lam j) =
        Inst.pricedCost τ (N.single h) (fun _ => t) := by
      funext x ip
      simp only [Inst.pricedCost, Inst.constExt, Inst.single, hhdef, Finset.univ_unique,
        Finset.sum_singleton, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Inst.WE, Inst.WE1, this]
  have hG1 : ∀ z, N.G1 h z = f (Gv N g0 z) := by
    intro z
    rw [hf_apply]
    simp only [Inst.G1, hhdef, Gv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hresp : ∀ x ∈ N.WE τ (Inst.constExt g0) (fun j => t * lam j),
      N.Respects (Inst.constExt g0) B x := by
    intro x hx j
    rw [hWEeq] at hx
    have hle := G1_eq_min hτ h t ht0 hterm x hx y hy
    rw [hG1, hG1] at hle
    have hyf : f (Gv N g0 y) ≤ f B := by
      rw [hf_apply, hf_apply]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hyB k) (hlam k)
    have := hkey _ (G_hull g0 hx.1) (hle.trans hyf)
    rw [htot, this]
  obtain ⟨x, hx⟩ := wardrop_exists N _ (hcont fun j => t * lam j)
  exact ⟨hB0, fun j => t * lam j, fun j => mul_nonneg ht0 (hlam j), ⟨x, hx, hresp x hx⟩, hresp⟩
