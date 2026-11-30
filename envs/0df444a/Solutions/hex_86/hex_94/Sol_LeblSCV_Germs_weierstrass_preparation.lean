-- Prove2me | solution 1 for LeblSCV.Germs.weierstrass_preparation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:09:17.289815+00:00
-- url     : https://prove2.me/submissions/0df76977-c976-4c44-9255-6e965c7c5e0d

import Mathlib
import Definitions.hex_d9.hex_e8.Def_LeblSCV_Germs_orderOfVanishing
import Definitions.hex_f8.hex_46.Def_LeblSCV_Germs_weierstrassPolynomial
import Definitions.hex_9d.hex_7e.Def_LeblSCV_Shared_polydisc
import Theorems.hex_64.hex_02.Thm_LeblSCV_Shared_circleIntegral_differentiableOn_of_param
import Theorems.hex_d3.hex_9d.Thm_LeblSCV_Shared_deriv_snd_differentiableOn
import Theorems.hex_b0.hex_83.Thm_LeblSCV_Shared_exists_factor_zeros_disc
import Theorems.hex_c0.hex_47.Thm_LeblSCV_Shared_circleIntegral_mul_deriv_div_factored
import Theorems.hex_bb.hex_2d.Thm_LeblSCV_Shared_poly_eq_zero_of_eq_mul_of_roots_mem

open Polynomial Metric Filter Topology Set Real

namespace PrepSolAux
open LeblSCV.Germs
/-- equality at a point from equality on a punctured neighborhood, for continuous functions. -/
lemma eq_of_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (h : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)




lemma wpoly_ne_zero_of_le {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∑ l, ‖a l‖ * ρ ^ (l : ℕ) < ρ ^ k) {ζ : ℂ} (hζ : ρ ≤ ‖ζ‖) :
    ζ ^ k + ∑ l, a l * ζ ^ (l : ℕ) ≠ 0 := by
  intro h
  have h1 : ζ ^ k = -∑ l, a l * ζ ^ (l : ℕ) := by linear_combination h
  set t := ‖ζ‖ / ρ with ht_def
  have ht : 1 ≤ t := (one_le_div hρ).2 hζ
  have ht0 : 0 < t := by linarith
  have hζt : ‖ζ‖ = t * ρ := by rw [ht_def]; field_simp
  have h2 : ‖ζ‖ ^ k ≤ ∑ l, ‖a l‖ * ‖ζ‖ ^ (l : ℕ) := by
    rw [← norm_pow, h1, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => by
      rw [norm_mul, norm_pow]))
  have h3 : ∑ l, ‖a l‖ * ‖ζ‖ ^ (l : ℕ) ≤ t ^ (k - 1) * ∑ l, ‖a l‖ * ρ ^ (l : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [hζt, mul_pow]
    have : t ^ (l : ℕ) ≤ t ^ (k - 1) := pow_le_pow_right₀ ht (by omega)
    calc ‖a l‖ * (t ^ (l:ℕ) * ρ ^ (l:ℕ)) ≤ ‖a l‖ * (t ^ (k-1) * ρ ^ (l:ℕ)) := by gcongr
      _ = _ := by ring
  have h4 : t ^ (k - 1) * ∑ l, ‖a l‖ * ρ ^ (l : ℕ) < t ^ (k-1) * ρ ^ k :=
    mul_lt_mul_of_pos_left hS (pow_pos ht0 _)
  have h5 : t ^ (k-1) * ρ ^ k ≤ ‖ζ‖ ^ k := by
    rw [hζt, mul_pow]
    have : t ^ (k-1) ≤ t ^ k := pow_le_pow_right₀ ht (by omega)
    gcongr
  linarith

/-- the polynomial `X^k + ∑ a_l X^l`. -/
noncomputable def wpolyPoly {k : ℕ} (a : Fin k → ℂ) : ℂ[X] :=
  X ^ k + ∑ l : Fin k, C (a l) * X ^ (l : ℕ)

lemma wpolyPoly_monic {k : ℕ} (a : Fin k → ℂ) : (wpolyPoly a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

lemma wpolyPoly_natDegree {k : ℕ} (a : Fin k → ℂ) : (wpolyPoly a).natDegree = k := by
  unfold wpolyPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt a

lemma wpolyPoly_eval {k : ℕ} (a : Fin k → ℂ) (w : ℂ) :
    (wpolyPoly a).eval w = w ^ k + ∑ l, a l * w ^ (l : ℕ) := by
  simp [wpolyPoly, eval_finset_sum]

lemma poly_eventually_ne (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) : ∀ᶠ v in 𝓝[≠] a, p.eval v ≠ 0 := by
  have hfin : {v | p.eval v = 0}.Finite :=
    (p.roots.toFinset.finite_toSet).subset (fun v hv => by
      simp only [mem_setOf_eq] at hv
      simp [mem_roots hp, IsRoot.def, hv])
  have hcl : IsClosed ({v | p.eval v = 0} \ {a}) := (hfin.diff).isClosed
  have hmem : ({v | p.eval v = 0} \ {a})ᶜ ∈ 𝓝 a :=
    hcl.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with v hv hva
  intro h
  exact hv ⟨h, hva⟩

lemma wpolyFun_differentiableOn {d k : ℕ} {U' : Set (Fin d → ℂ)} (c : Fin k → (Fin d → ℂ) → ℂ)
    (hc : ∀ l, DifferentiableOn ℂ (c l) U') :
    DifferentiableOn ℂ (weierstrassPolyFun c) (U' ×ˢ univ) := by
  unfold weierstrassPolyFun
  apply DifferentiableOn.add (by fun_prop)
  apply DifferentiableOn.fun_sum
  intro l _
  exact ((hc l).comp differentiableOn_fst (fun p hp => hp.1)).mul (by fun_prop)

lemma norm_prod_lt {d : ℕ} {x : Fin d → ℂ} {w : ℂ} {r : ℝ} (hx : ‖x‖ < r) (hw : ‖w‖ < r) :
    ‖(x, w)‖ < r := by
  rw [Prod.norm_def]; exact max_lt hx hw

lemma DOn_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} {c d : E → ℂ}
    (hc : DifferentiableOn ℂ c s) (hd : DifferentiableOn ℂ d s) (hx : ∀ x ∈ s, d x ≠ 0) :
    DifferentiableOn ℂ (fun x => c x / d x) s := by
  simp_rw [div_eq_mul_inv]
  exact hc.fun_mul (hd.fun_inv hx)

lemma prodLin_differentiable (t : Multiset ℂ) :
    Differentiable ℂ (fun w : ℂ => (t.map (fun α => w - α)).prod) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_id.sub_const α).mul ih

lemma prodLin_ne_zero {t : Multiset ℂ} {ρ : ℝ} (ht : ∀ α ∈ t, α ∈ ball (0 : ℂ) ρ) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) ρ) : (t.map (fun α => w - α)).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 h
  have := ht α hα
  rw [sub_eq_zero] at e
  subst e
  simp at hw this
  linarith




lemma multiset_exists_fin (s : Multiset ℂ) :
    ∃ (n : ℕ) (v : Fin n → ℂ), s = Finset.univ.val.map v := by
  refine ⟨s.toList.length, s.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- Newton's identities for a multiset of complex numbers. -/
lemma newton_multiset (s : Multiset ℂ) (m : ℕ) :
    (m : ℂ) * s.esymm m = (-1) ^ (m + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 < m,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (fun α => α ^ a.2)).sum := by
  obtain ⟨n, v, rfl⟩ := multiset_exists_fin s
  have h := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ m)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [MvPolynomial.psum, Function.comp_def, List.sum_ofFn]

lemma esymm_replicate_zero (k m : ℕ) (hm : 1 ≤ m) :
    (Multiset.replicate k (0 : ℂ)).esymm m = 0 := by
  unfold Multiset.esymm
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  have hcard := (Multiset.mem_powersetCard.1 ht).2
  have hle := (Multiset.mem_powersetCard.1 ht).1
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card t)
  have : a = 0 := Multiset.eq_of_mem_replicate (Multiset.mem_of_le hle ha)
  exact Multiset.prod_eq_zero (this ▸ ha)

/-- From the order of vanishing (iterated derivatives) to the analytic order. -/
lemma analyticOrderAt_of_orderOfVanishing {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {k : ℕ}
    (h : orderOfVanishing g 0 = k) : analyticOrderAt g 0 = k := by
  unfold orderOfVanishing at h
  have hlt : ∀ i < k, iteratedFDeriv ℂ i g 0 = 0 := by
    intro i hi
    by_contra hne
    have : (⨅ (j : ℕ) (_ : iteratedFDeriv ℂ j g 0 ≠ 0), (j : ℕ∞)) ≤ i :=
      iInf₂_le i hne
    rw [h] at this
    exact absurd (Nat.cast_le.1 this) (by omega)
  have hk : iteratedFDeriv ℂ k g 0 ≠ 0 := by
    intro hz
    have : (k + 1 : ℕ∞) ≤ ⨅ (j : ℕ) (_ : iteratedFDeriv ℂ j g 0 ≠ 0), (j : ℕ∞) := by
      refine le_iInf₂ fun j hj => ?_
      have hjk : k < j := by
        rcases lt_trichotomy j k with h1 | h1 | h1
        · exact absurd (hlt j h1) hj
        · subst h1; exact absurd hz hj
        · exact h1
      exact_mod_cast hjk
    rw [h] at this
    exact absurd this (by
      have : (k : ℕ∞) < k + 1 := by exact_mod_cast Nat.lt_succ_self k
      exact not_le.2 this)
  have h1 : (k : ℕ∞) ≤ analyticOrderAt g 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
    intro i hi
    rw [iteratedDeriv_eq_iteratedFDeriv, hlt i hi]
    rfl
  have h2 : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
    intro hall
    have := hall k (Nat.lt_succ_self k)
    apply hk
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, this, norm_zero]
  have hnt : analyticOrderAt g 0 ≠ ⊤ := fun e => h2 (by rw [e]; exact le_top)
  obtain ⟨o, ho⟩ := ENat.ne_top_iff_exists.1 hnt
  rw [← ho] at h1 h2 ⊢
  have e1 : k ≤ o := by exact_mod_cast h1
  have e2 : ¬ k + 1 ≤ o := by exact_mod_cast h2
  have : o = k := by omega
  rw [this]

lemma polydisc_const_eq_ball {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    LeblSCV.Shared.polydisc (0 : Fin d → ℂ) (fun _ => ε) = ball 0 ε := by
  ext z
  simp only [LeblSCV.Shared.polydisc, Pi.zero_apply, sub_zero, mem_setOf_eq,
    mem_ball_zero_iff]
  constructor
  · intro h
    exact (pi_norm_lt_iff hε).2 h
  · intro h k
    exact (pi_norm_lt_iff hε).1 h k




lemma coeff_sum_fin {k : ℕ} (β : Fin k → ℂ) (l : Fin k) :
    (∑ j : Fin k, C (β j) * X ^ (j : ℕ)).coeff l = β l := by
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; exact hj (Fin.ext h.symm)
  · simp

lemma wpolyPoly_sub {k : ℕ} (a b : Fin k → ℂ) :
    wpolyPoly a - wpolyPoly b = ∑ j : Fin k, C (a j - b j) * X ^ (j : ℕ) := by
  unfold wpolyPoly
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [C_sub, sub_mul]

lemma esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

lemma prodLin_eval (s : Multiset ℂ) (w : ℂ) :
    ((s.map (fun α => X - C α)).prod).eval w = (s.map (fun α => w - α)).prod := by
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  simp

theorem weierstrass_preparation {d : ℕ} (U : Set ((Fin d → ℂ) × ℂ)) (hU : IsOpen U)
    (h0U : (0 : (Fin d → ℂ) × ℂ) ∈ U) (f : (Fin d → ℂ) × ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0) (k : ℕ) (hk : 1 ≤ k)
    (hord : orderOfVanishing (fun w : ℂ => f (0, w)) 0 = (k : ℕ∞)) :
    ∃ (a' : Fin d → ℂ) (ρ' : Fin d → ℝ) (a : ℂ) (ρ : ℝ),
      (∀ j, 0 < ρ' j) ∧ 0 < ρ ∧
      (0 : (Fin d → ℂ) × ℂ) ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ ∧
      LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ ⊆ U ∧
      ∃ (u : (Fin d → ℂ) × ℂ → ℂ) (c : Fin k → (Fin d → ℂ) → ℂ),
        DifferentiableOn ℂ u (LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ) ∧
        (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, u z ≠ 0) ∧
        IsWeierstrassPolynomial (LeblSCV.Shared.polydisc a' ρ') c ∧
        (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, f z = u z * weierstrassPolyFun c z) ∧
        (∀ z' ∈ LeblSCV.Shared.polydisc a' ρ', ∀ w : ℂ, weierstrassPolyFun c (z', w) = 0 →
          w ∈ Metric.ball a ρ) ∧
        ∀ (u₂ : (Fin d → ℂ) × ℂ → ℂ) (c₂ : Fin k → (Fin d → ℂ) → ℂ),
          DifferentiableOn ℂ u₂ (LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ) →
          (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, u₂ z ≠ 0) →
          IsWeierstrassPolynomial (LeblSCV.Shared.polydisc a' ρ') c₂ →
          (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, f z = u₂ z * weierstrassPolyFun c₂ z) →
          (∀ z' ∈ LeblSCV.Shared.polydisc a' ρ', ∀ w : ℂ, weierstrassPolyFun c₂ (z', w) = 0 →
            w ∈ Metric.ball a ρ) →
          Set.EqOn u₂ u (LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ) ∧
            ∀ ℓ : Fin k, Set.EqOn (c₂ ℓ) (c ℓ) (LeblSCV.Shared.polydisc a' ρ') := by
  ------------------------------------------------------------------ Step 1
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hslice : ∀ x : Fin d → ℂ, ‖x‖ < δ →
      DifferentiableOn ℂ (fun w => f (x, w)) (ball 0 δ) := fun x hx =>
    hf.comp (f := fun w => (x, w)) (by fun_prop)
      (fun w hw => hδU (mem_ball_zero_iff.2 (norm_prod_lt hx (mem_ball_zero_iff.1 hw))))
  set g0 : ℂ → ℂ := fun w => f (0, w) with hg0_def
  have hg0 : AnalyticOnNhd ℂ g0 (ball 0 δ) :=
    (hslice 0 (by simpa using hδ)).analyticOnNhd isOpen_ball
  have hg0a : AnalyticAt ℂ g0 0 := hg0 0 (mem_ball_self hδ)
  have hordA : analyticOrderAt g0 0 = k := analyticOrderAt_of_orderOfVanishing hg0a hord
  have hiso : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g0 w ≠ 0 := by
    rcases hg0a.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := analyticOrderAt_eq_top.2 h
      rw [hordA] at this
      exact ENat.coe_ne_top _ this
    · exact h
  obtain ⟨ρ0, hρ0, hρ0'⟩ : ∃ ρ0 > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ < ρ0 → g0 w ≠ 0 := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hiso
    exact ⟨r, hr, fun w hw hwr => hsub ⟨mem_ball_zero_iff.2 hwr, hw⟩⟩
  set ρ : ℝ := min (ρ0 / 2) (δ / 2) with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρδ : ρ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hρρ0 : ρ < ρ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hg0ne : ∀ w ∈ closedBall (0 : ℂ) ρ, w ≠ 0 → g0 w ≠ 0 := fun w hw hw0 =>
    hρ0' w hw0 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) hρρ0)
  ------------------------------------------------------------------ Step 2
  have hev : ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), ∀ ζ ∈ sphere (0 : ℂ) ρ, f (x, ζ) ≠ 0 := by
    apply (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually
    intro ζ hζ
    have hζn : ‖ζ‖ = ρ := by simpa using hζ
    have hζU : ((0 : Fin d → ℂ), ζ) ∈ U :=
      hδU (mem_ball_zero_iff.2 (norm_prod_lt (by simpa using hδ) (by rw [hζn]; exact hρδ)))
    have hc : ContinuousAt f (0, ζ) := (hf.differentiableAt (hU.mem_nhds hζU)).continuousAt
    have hne : f (0, ζ) ≠ 0 := hg0ne ζ (sphere_subset_closedBall hζ)
      (fun h => by rw [h, norm_zero] at hζn; linarith)
    exact hc.eventually_ne hne
  obtain ⟨ε0, hε0, hε0'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ε1 : ℝ := min ε0 δ with hε1_def
  have hε1 : 0 < ε1 := lt_min hε0 hδ
  have hε1δ : ∀ x ∈ ball (0 : Fin d → ℂ) ε1, ‖x‖ < δ := fun x hx =>
    lt_of_lt_of_le (mem_ball_zero_iff.1 hx) (min_le_right _ _)
  have hε1ne : ∀ x ∈ ball (0 : Fin d → ℂ) ε1, ∀ ζ ∈ sphere (0 : ℂ) ρ, f (x, ζ) ≠ 0 :=
    fun x hx => hε0' x (ball_subset_ball (min_le_left _ _) hx)
  have hinU : ∀ x ∈ ball (0 : Fin d → ℂ) ε1, ∀ w : ℂ, ‖w‖ < δ → (x, w) ∈ U := fun x hx w hw =>
    hδU (mem_ball_zero_iff.2 (norm_prod_lt (hε1δ x hx) hw))
  ------------------------------------------------------------------ Step 3: factorization
  have hfac : ∀ x ∈ ball (0 : Fin d → ℂ) ε1, ∃ (s : Multiset ℂ) (g : ℂ → ℂ),
      (∀ α ∈ s, α ∈ ball (0 : ℂ) ρ) ∧ DifferentiableOn ℂ g (ball 0 δ) ∧
      (∀ w ∈ closedBall (0 : ℂ) ρ, g w ≠ 0) ∧
      ∀ w ∈ ball (0 : ℂ) δ, f (x, w) = (s.map (fun α => w - α)).prod * g w :=
    fun x hx => LeblSCV.Shared.exists_factor_zeros_disc hρ hρδ (hslice x (hε1δ x hx)) (hε1ne x hx)
  choose! S G hS hG hGK hSG using hfac
  ------------------------------------------------------------------ Step 4: power sums
  set D : (Fin d → ℂ) × ℂ → ℂ := fun p => deriv (fun w => f (p.1, w)) p.2 with hD_def
  have hD : DifferentiableOn ℂ D U := LeblSCV.Shared.deriv_snd_differentiableOn hU hf
  have habsρ : |ρ| = ρ := abs_of_pos hρ
  set Ps : ℕ → (Fin d → ℂ) → ℂ := fun j x =>
    (2 * π * Complex.I)⁻¹ * ∮ ζ in C(0, ρ), ζ ^ j * D (x, ζ) / f (x, ζ) with hPs_def
  have hsphU : ∀ p ∈ ball (0 : Fin d → ℂ) ε1 ×ˢ sphere (0 : ℂ) ρ, p ∈ U := by
    rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
    exact hinU x hx ζ (by rw [show ‖ζ‖ = ρ by simpa using hζ]; exact hρδ)
  have hPsjoint : ∀ j : ℕ, DifferentiableOn ℂ (fun p : (Fin d → ℂ) × ℂ => p.2 ^ j * D p / f p)
      (ball (0 : Fin d → ℂ) ε1 ×ˢ sphere (0 : ℂ) ρ) := by
    intro j
    refine DOn_div ((by fun_prop : DifferentiableOn ℂ (fun p : (Fin d → ℂ) × ℂ => p.2 ^ j) _).mul
      (hD.mono hsphU)) (hf.mono hsphU) ?_
    rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
    exact hε1ne x hx ζ hζ
  have hPsd : ∀ j, DifferentiableOn ℂ (Ps j) (ball 0 ε1) := by
    intro j
    refine DifferentiableOn.const_mul ?_ _
    refine LeblSCV.Shared.circleIntegral_differentiableOn_of_param isOpen_ball
      (F := fun x ζ => ζ ^ j * D (x, ζ) / f (x, ζ)) ?_ fun ζ hζ => ?_
    · rw [habsρ]; exact (hPsjoint j).continuousOn
    · rw [habsρ] at hζ
      exact (hPsjoint j).comp (f := fun x => (x, ζ)) (by fun_prop) (fun x hx => ⟨hx, hζ⟩)
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hPsS : ∀ j, ∀ x ∈ ball (0 : Fin d → ℂ) ε1, Ps j x = ((S x).map (fun α => α ^ j)).sum := by
    intro j x hx
    have hAP := LeblSCV.Shared.circleIntegral_mul_deriv_div_factored hρ hρδ (hG x hx) (hGK x hx)
      (by fun_prop : DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ j) (ball 0 δ)) (S x) (hS x hx)
    have heqOn : EqOn (fun ζ => ζ ^ j * D (x, ζ) / f (x, ζ))
        (fun ζ => ζ ^ j * deriv (fun w => ((S x).map (fun α => w - α)).prod * G x w) ζ /
          (((S x).map (fun α => ζ - α)).prod * G x ζ)) (sphere (0 : ℂ) ρ) := by
      intro ζ hζ
      have hζB : ζ ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, show ‖ζ‖ = ρ by simpa using hζ]; exact hρδ
      have hloc : (fun w => f (x, w)) =ᶠ[𝓝 ζ]
          (fun w => ((S x).map (fun α => w - α)).prod * G x w) := by
        filter_upwards [isOpen_ball.mem_nhds hζB] with w hw
        exact hSG x hx w hw
      simp only [hD_def]
      rw [hloc.deriv_eq, hSG x hx ζ hζB]
    simp only [hPs_def]
    rw [circleIntegral.integral_congr hρ.le heqOn, hAP]
    field_simp
  ------------------------------------------------------------------ Step 5: the count
  have h0ε1 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ε1 := mem_ball_self hε1
  have hS0zero : ∀ α ∈ S 0, α = 0 := by
    intro α hα
    by_contra hne
    have hαb := hS 0 h0ε1 α hα
    have hαB : α ∈ ball (0 : ℂ) δ := ball_subset_ball hρδ.le hαb
    have : g0 α = 0 := by
      simp only [hg0_def]
      rw [hSG 0 h0ε1 α hαB]
      have : ((S 0).map (fun β => α - β)).prod = 0 :=
        Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, sub_self α⟩)
      rw [this, zero_mul]
    exact hg0ne α (ball_subset_closedBall hαb) hne this
  have hS0rep : S 0 = Multiset.replicate (Multiset.card (S 0)) 0 :=
    Multiset.eq_replicate.2 ⟨rfl, hS0zero⟩
  have hcard0 : Multiset.card (S 0) = k := by
    have hord2 : analyticOrderAt g0 0 = (Multiset.card (S 0) : ℕ∞) := by
      rw [hg0a.analyticOrderAt_eq_natCast]
      refine ⟨G 0, ((hG 0 h0ε1).analyticOnNhd isOpen_ball) 0 (mem_ball_self hδ),
        hGK 0 h0ε1 0 (mem_closedBall_self hρ.le), ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
      simp only [hg0_def]
      rw [hSG 0 h0ε1 w hw, hS0rep]
      simp [smul_eq_mul]
    rw [hordA] at hord2
    exact_mod_cast hord2.symm
  have hPs00 : Ps 0 0 = k := by
    rw [hPsS 0 0 h0ε1]; simp [hcard0]
  have hev2 : ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), ‖Ps 0 x - k‖ < 1 / 2 := by
    have hc : ContinuousAt (Ps 0) 0 :=
      (hPsd 0).continuousOn.continuousAt (isOpen_ball.mem_nhds h0ε1)
    have := hc.eventually (Metric.ball_mem_nhds (Ps 0 0) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with x hx
    have hx' : dist (Ps 0 x) (Ps 0 0) < 1 / 2 := hx
    rw [dist_eq_norm, hPs00] at hx'
    exact hx'
  obtain ⟨ε2, hε2, hε2'⟩ := Metric.eventually_nhds_iff_ball.1 hev2
  set ε : ℝ := min ε2 ε1 with hε_def
  have hε : 0 < ε := lt_min hε2 hε1
  have hεε1 : ∀ x ∈ ball (0 : Fin d → ℂ) ε, x ∈ ball (0 : Fin d → ℂ) ε1 := fun x hx =>
    ball_subset_ball (min_le_right _ _) hx
  have hcard : ∀ x ∈ ball (0 : Fin d → ℂ) ε, Multiset.card (S x) = k := by
    intro x hx
    have h1 := hε2' x (ball_subset_ball (min_le_left _ _) hx)
    rw [hPsS 0 x (hεε1 x hx)] at h1
    simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one] at h1
    have h2 : ‖((Multiset.card (S x) : ℝ) - k : ℝ)‖ < 1 / 2 := by
      have : ((Multiset.card (S x) : ℂ) - k) = (((Multiset.card (S x) : ℝ) - k : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_lt] at h2
    rcases lt_trichotomy (Multiset.card (S x)) k with h3 | h3 | h3
    · have : (Multiset.card (S x) : ℝ) + 1 ≤ k := by exact_mod_cast h3
      linarith
    · exact h3
    · have : (k : ℝ) + 1 ≤ Multiset.card (S x) := by exact_mod_cast h3
      linarith
  ------------------------------------------------------------------ Step 6: esymm holomorphic
  have hesymm : ∀ m, DifferentiableOn ℂ (fun x => (S x).esymm m) (ball 0 ε) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [esymm_zero']; exact differentiableOn_const _
      · have hrepr : ∀ x ∈ ball (0 : Fin d → ℂ) ε, (S x).esymm m = (m : ℂ)⁻¹ * ((-1) ^ (m + 1) *
            ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 < m,
              (-1) ^ a.1 * (S x).esymm a.1 * Ps a.2 x) := by
          intro x hx
          have hN := newton_multiset (S x) m
          have hsum : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 < m,
              (-1) ^ a.1 * (S x).esymm a.1 * Ps a.2 x =
              ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 < m,
              (-1) ^ a.1 * (S x).esymm a.1 * ((S x).map (fun α => α ^ a.2)).sum :=
            Finset.sum_congr rfl fun a _ => by rw [hPsS a.2 x (hεε1 x hx)]
          rw [hsum, ← hN]
          have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
          field_simp
        refine DifferentiableOn.congr ?_ hrepr
        refine DifferentiableOn.const_mul (DifferentiableOn.const_mul ?_ _) _
        apply DifferentiableOn.fun_sum
        intro a ha
        have ha1 : a.1 < m := (Finset.mem_filter.1 ha).2
        exact ((ih a.1 ha1).const_mul _).mul ((hPsd a.2).mono fun x hx => hεε1 x hx)
  ------------------------------------------------------------------ Step 7: coefficients
  set pol : (Fin d → ℂ) → ℂ[X] := fun x => ((S x).map (fun α => X - C α)).prod with hpol_def
  set c : Fin k → (Fin d → ℂ) → ℂ := fun l x => (pol x).coeff l with hc_def
  have hcoeff : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ∀ l : Fin k,
      c l x = (-1) ^ (k - l) * (S x).esymm (k - l) := by
    intro x hx l
    have := Multiset.prod_X_sub_C_coeff (S x) (k := l) (by rw [hcard x hx]; omega)
    rw [hcard x hx] at this
    exact this
  have hcd : ∀ l, DifferentiableOn ℂ (c l) (ball 0 ε) := fun l =>
    ((hesymm (k - l)).const_mul _).congr fun x hx => hcoeff x hx l
  have h0ε : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ε := mem_ball_self hε
  have hc0 : ∀ l : Fin k, c l 0 = 0 := by
    intro l
    rw [hcoeff 0 h0ε l, hS0rep, hcard0, esymm_replicate_zero k (k - l) (by omega), mul_zero]
  have hpolm : ∀ x, (pol x).Monic := fun x =>
    monic_multiset_prod_of_monic _ _ fun α _ => monic_X_sub_C α
  have hpoldeg : ∀ x ∈ ball (0 : Fin d → ℂ) ε, (pol x).natDegree = k := fun x hx => by
    rw [hpol_def]; simp only
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hcard x hx]
  have hPeval : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ∀ w,
      weierstrassPolyFun c (x, w) = ((S x).map (fun α => w - α)).prod := by
    intro x hx w
    rw [← prodLin_eval]
    have hm := (hpolm x).as_sum
    rw [hpoldeg x hx] at hm
    have e : (pol x).eval w = ((S x).map (fun α => X - C α)).prod.eval w := rfl
    rw [← e]
    conv_rhs => rw [hm]
    simp only [weierstrassPolyFun, eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul,
      eval_C]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => (pol x).coeff i * w ^ i) k]
  ------------------------------------------------------------------ Step 8: the unit
  set V := ball (0 : Fin d → ℂ) ε ×ˢ ball (0 : ℂ) ρ with hV_def
  have hVo : IsOpen V := isOpen_ball.prod isOpen_ball
  have hPne : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ∀ ζ ∈ sphere (0 : ℂ) ρ,
      weierstrassPolyFun c (x, ζ) ≠ 0 := by
    intro x hx ζ hζ
    rw [hPeval x hx]
    exact prodLin_ne_zero (hS x (hεε1 x hx)) hζ
  have hPdiff : DifferentiableOn ℂ (weierstrassPolyFun c) (ball 0 ε ×ˢ univ) :=
    wpolyFun_differentiableOn c hcd
  set F₁ : (Fin d → ℂ) × ℂ → ℂ → ℂ :=
    fun z ζ => f (z.1, ζ) / weierstrassPolyFun c (z.1, ζ) / (ζ - z.2) with hF₁
  have hF₁joint : DifferentiableOn ℂ (fun pz : ((Fin d → ℂ) × ℂ) × ℂ => F₁ pz.1 pz.2)
      (V ×ˢ sphere (0 : ℂ) ρ) := by
    rw [hV_def]
    have hmapU : ∀ pz ∈ (ball (0 : Fin d → ℂ) ε ×ˢ ball (0 : ℂ) ρ) ×ˢ sphere (0 : ℂ) ρ,
        (pz.1.1, pz.2) ∈ U := fun pz hpz =>
      hinU _ (hεε1 _ hpz.1.1) _ (by rw [show ‖pz.2‖ = ρ by simpa using hpz.2]; exact hρδ)
    have h1 : DifferentiableOn ℂ (fun pz : ((Fin d → ℂ) × ℂ) × ℂ => f (pz.1.1, pz.2))
        ((ball (0 : Fin d → ℂ) ε ×ˢ ball (0 : ℂ) ρ) ×ˢ sphere (0 : ℂ) ρ) :=
      hf.comp (f := fun pz : ((Fin d → ℂ) × ℂ) × ℂ => (pz.1.1, pz.2)) (by fun_prop) hmapU
    have h2 : DifferentiableOn ℂ
        (fun pz : ((Fin d → ℂ) × ℂ) × ℂ => weierstrassPolyFun c (pz.1.1, pz.2))
        ((ball (0 : Fin d → ℂ) ε ×ˢ ball (0 : ℂ) ρ) ×ˢ sphere (0 : ℂ) ρ) :=
      hPdiff.comp (f := fun pz : ((Fin d → ℂ) × ℂ) × ℂ => (pz.1.1, pz.2)) (by fun_prop)
        (fun pz hpz => ⟨hpz.1.1, trivial⟩)
    have h3 : DifferentiableOn ℂ (fun pz : ((Fin d → ℂ) × ℂ) × ℂ => pz.2 - pz.1.2)
        ((ball (0 : Fin d → ℂ) ε ×ˢ ball (0 : ℂ) ρ) ×ˢ sphere (0 : ℂ) ρ) := by fun_prop
    refine DOn_div (DOn_div h1 h2 fun pz hpz => hPne _ hpz.1.1 _ hpz.2) h3 fun pz hpz => ?_
    have e1 : ‖pz.1.2‖ < ρ := mem_ball_zero_iff.1 hpz.1.2
    have e2 : ‖pz.2‖ = ρ := by simpa using hpz.2
    intro h; rw [sub_eq_zero] at h; rw [h] at e2; linarith
  set u : (Fin d → ℂ) × ℂ → ℂ := fun z => (2 * π * Complex.I)⁻¹ * ∮ ζ in C(0, ρ), F₁ z ζ
    with hu_def
  have hud : DifferentiableOn ℂ u V := by
    refine DifferentiableOn.const_mul ?_ _
    refine LeblSCV.Shared.circleIntegral_differentiableOn_of_param hVo ?_ fun ζ hζ => ?_
    · rw [habsρ]; exact hF₁joint.continuousOn
    · rw [habsρ] at hζ
      exact hF₁joint.comp (f := fun z => (z, ζ)) (by fun_prop) (fun z hz => ⟨hz, hζ⟩)
  have hueq : ∀ z ∈ V, u z = G z.1 z.2 := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    have hx1 := hεε1 x hx
    have hGd : DifferentiableOn ℂ (G x) (closedBall 0 ρ) :=
      (hG x hx1).mono (closedBall_subset_ball hρδ)
    have hcauchy := hGd.circleIntegral_sub_inv_smul hw
    have heqOn : EqOn (fun ζ => F₁ (x, w) ζ) (fun ζ => (ζ - w)⁻¹ • G x ζ) (sphere (0 : ℂ) ρ) := by
      intro ζ hζ
      have hζB : ζ ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, show ‖ζ‖ = ρ by simpa using hζ]; exact hρδ
      simp only [hF₁, smul_eq_mul]
      rw [hSG x hx1 ζ hζB, hPeval x hx ζ]
      have hA : ((S x).map (fun α => ζ - α)).prod ≠ 0 := prodLin_ne_zero (hS x hx1) hζ
      field_simp
    simp only [hu_def]
    rw [circleIntegral.integral_congr hρ.le heqOn, hcauchy, smul_eq_mul]
    field_simp
  have hune : ∀ z ∈ V, u z ≠ 0 := by
    rintro ⟨x, w⟩ hz
    rw [hueq _ hz]
    have hx := hz.1
    exact hGK x (hεε1 x hx) w (ball_subset_closedBall hz.2)
  have hfu : ∀ z ∈ V, f z = u z * weierstrassPolyFun c z := by
    rintro ⟨x, w⟩ hz
    rw [hueq _ hz]
    have hx := hz.1
    rw [hPeval x hx, hSG x (hεε1 x hx) w (ball_subset_ball hρδ.le hz.2)]
    ring
  have hzeros : ∀ z' ∈ ball (0 : Fin d → ℂ) ε, ∀ w : ℂ, weierstrassPolyFun c (z', w) = 0 →
      w ∈ ball (0 : ℂ) ρ := by
    intro x hx w hw
    rw [hPeval x hx, Multiset.prod_eq_zero_iff] at hw
    obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 hw
    rw [sub_eq_zero] at e
    rw [e]; exact hS x (hεε1 x hx) α hα
  ------------------------------------------------------------------ assemble
  refine ⟨0, fun _ => ε, 0, ρ, ?_⟩
  rw [polydisc_const_eq_ball hε]
  refine ⟨fun _ => hε, hρ, ?_, ?_, u, c, hud, hune, ?_, hfu, hzeros, ?_⟩
  · exact ⟨h0ε, mem_ball_self hρ⟩
  · rintro ⟨x, w⟩ ⟨hx, hw⟩
    exact hinU x (hεε1 x hx) w (lt_trans (mem_ball_zero_iff.1 hw) hρδ)
  · exact ⟨isOpen_ball, h0ε, fun l => ⟨hcd l, hc0 l⟩⟩
  · -- uniqueness
    intro u₂ c₂ hu₂ hu₂ne _ hfu₂ _
    have key : ∀ x ∈ ball (0 : Fin d → ℂ) ε, (∀ l, c₂ l x = c l x) ∧
        ∀ w ∈ ball (0 : ℂ) ρ, u₂ (x, w) = u (x, w) := by
      intro x hx
      set Pp := wpolyPoly (fun l => c l x)
      set R : ℂ[X] := wpolyPoly (fun l => c₂ l x) - Pp
      set Q : ℂ → ℂ := fun w => u (x, w) / u₂ (x, w) - 1
      have hQc : ContinuousOn Q (ball 0 ρ) := by
        have hmaps : MapsTo (fun w : ℂ => (x, w)) (ball (0 : ℂ) ρ) V := fun w hw => ⟨hx, hw⟩
        refine ContinuousOn.sub ?_ continuousOn_const
        refine ContinuousOn.div (hud.continuousOn.comp (by fun_prop) hmaps)
          (hu₂.continuousOn.comp (by fun_prop) hmaps) fun w hw => hu₂ne _ (hmaps hw)
      have hPpe : ∀ w, Pp.eval w = weierstrassPolyFun c (x, w) := fun w => by
        rw [wpolyPoly_eval]; rfl
      have hRe : ∀ w ∈ ball (0 : ℂ) ρ, R.eval w = Q w * Pp.eval w := by
        intro w hw
        have e1 := hfu (x, w) ⟨hx, hw⟩
        have e2 := hfu₂ (x, w) ⟨hx, hw⟩
        have hu2 := hu₂ne (x, w) ⟨hx, hw⟩
        simp only [R, Q, eval_sub, hPpe, wpolyPoly_eval]
        have e3 : weierstrassPolyFun c₂ (x, w) = w ^ k + ∑ l, c₂ l x * w ^ (l : ℕ) := rfl
        rw [← e3]
        have : weierstrassPolyFun c₂ (x, w) = u (x, w) * weierstrassPolyFun c (x, w) / u₂ (x, w) := by
          field_simp; rw [← e1, e2]; ring
        rw [this]; field_simp
      have hroots : ∀ α, Pp.IsRoot α → α ∈ ball (0 : ℂ) ρ := by
        intro α hα
        rw [IsRoot.def, hPpe] at hα
        exact hzeros x hx α hα
      have hR0 : R = 0 := by
        refine LeblSCV.Shared.poly_eq_zero_of_eq_mul_of_roots_mem Pp R Q 0 ρ (wpolyPoly_monic _)
          hroots ?_ hQc hRe
        have e : R = ∑ j : Fin k, C (c₂ j x - c j x) * X ^ (j : ℕ) := wpolyPoly_sub _ _
        rw [e, degree_eq_natDegree (wpolyPoly_monic _).ne_zero, wpolyPoly_natDegree]
        exact degree_sum_fin_lt _
      have hcc : ∀ l, c₂ l x = c l x := by
        intro l
        have e : R = ∑ j : Fin k, C (c₂ j x - c j x) * X ^ (j : ℕ) := wpolyPoly_sub _ _
        have := congrArg (fun p => p.coeff l) (e.symm.trans hR0)
        simp only [coeff_sum_fin, coeff_zero] at this
        exact sub_eq_zero.1 this
      refine ⟨hcc, fun w hw => ?_⟩
      have hPP : ∀ v ∈ ball (0 : ℂ) ρ, (u₂ (x, v) - u (x, v)) * Pp.eval v = 0 := by
        intro v hv
        have e1 := hfu (x, v) ⟨hx, hv⟩
        have e2 := hfu₂ (x, v) ⟨hx, hv⟩
        have e3 : weierstrassPolyFun c₂ (x, v) = weierstrassPolyFun c (x, v) := by
          simp only [weierstrassPolyFun, hcc]
        rw [e3] at e2
        rw [hPpe]; linear_combination e1 - e2
      have hU0 : ball (0 : ℂ) ρ ∈ 𝓝 w := isOpen_ball.mem_nhds hw
      have hdc : ContinuousOn (fun v => u₂ (x, v) - u (x, v)) (ball 0 ρ) := by
        have hmaps : MapsTo (fun w : ℂ => (x, w)) (ball (0 : ℂ) ρ) V := fun w hw => ⟨hx, hw⟩
        exact (hu₂.continuousOn.comp (by fun_prop) hmaps).sub
          (hud.continuousOn.comp (by fun_prop) hmaps)
      have hz : u₂ (x, w) - u (x, w) = 0 := by
        by_cases hPw : Pp.eval w = 0
        · exact eq_of_eventuallyEq_nhdsNE (f := fun v => u₂ (x, v) - u (x, v)) (g := fun _ => 0)
            (hdc.continuousAt hU0) continuousAt_const (by
              filter_upwards [poly_eventually_ne Pp (wpolyPoly_monic _).ne_zero w,
                nhdsWithin_le_nhds hU0] with v hv hvU
              exact (mul_eq_zero.1 (hPP v hvU)).resolve_right hv)
        · exact (mul_eq_zero.1 (hPP w hw)).resolve_right hPw
      exact sub_eq_zero.1 hz
    constructor
    · rintro ⟨x, w⟩ ⟨hx, hw⟩; exact (key x hx).2 w hw
    · intro l x hx; exact (key x hx).1 l


end PrepSolAux

open LeblSCV.Germs in
theorem solution {d : ℕ} (U : Set ((Fin d → ℂ) × ℂ)) (hU : IsOpen U)
    (h0U : (0 : (Fin d → ℂ) × ℂ) ∈ U) (f : (Fin d → ℂ) × ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (hf0 : f 0 = 0) (k : ℕ) (hk : 1 ≤ k)
    (hord : orderOfVanishing (fun w : ℂ => f (0, w)) 0 = (k : ℕ∞)) :
    ∃ (a' : Fin d → ℂ) (ρ' : Fin d → ℝ) (a : ℂ) (ρ : ℝ),
      (∀ j, 0 < ρ' j) ∧ 0 < ρ ∧
      (0 : (Fin d → ℂ) × ℂ) ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ ∧
      LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ ⊆ U ∧
      ∃ (u : (Fin d → ℂ) × ℂ → ℂ) (c : Fin k → (Fin d → ℂ) → ℂ),
        DifferentiableOn ℂ u (LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ) ∧
        (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, u z ≠ 0) ∧
        IsWeierstrassPolynomial (LeblSCV.Shared.polydisc a' ρ') c ∧
        (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, f z = u z * weierstrassPolyFun c z) ∧
        (∀ z' ∈ LeblSCV.Shared.polydisc a' ρ', ∀ w : ℂ, weierstrassPolyFun c (z', w) = 0 →
          w ∈ Metric.ball a ρ) ∧
        ∀ (u₂ : (Fin d → ℂ) × ℂ → ℂ) (c₂ : Fin k → (Fin d → ℂ) → ℂ),
          DifferentiableOn ℂ u₂ (LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ) →
          (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, u₂ z ≠ 0) →
          IsWeierstrassPolynomial (LeblSCV.Shared.polydisc a' ρ') c₂ →
          (∀ z ∈ LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ, f z = u₂ z * weierstrassPolyFun c₂ z) →
          (∀ z' ∈ LeblSCV.Shared.polydisc a' ρ', ∀ w : ℂ, weierstrassPolyFun c₂ (z', w) = 0 →
            w ∈ Metric.ball a ρ) →
          Set.EqOn u₂ u (LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ) ∧
            ∀ ℓ : Fin k, Set.EqOn (c₂ ℓ) (c ℓ) (LeblSCV.Shared.polydisc a' ρ') :=
  PrepSolAux.weierstrass_preparation U hU h0U f hf hf0 k hk hord
