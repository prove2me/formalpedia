-- Prove2me | solution 1 for EthierKurtz.brownian_combination_path_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:52:27.870581+00:00
-- url     : https://prove2.me/submissions/03c73655-dc1e-459f-8274-e786dd35aa7e

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace K2ePriv

open ProbabilityTheory.BrownianReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the index set of rationals in `[p, q]` -/
abbrev Iq (p q : ℚ) := {u : ℚ // p ≤ u ∧ u ≤ q}



lemma add_eq_null [IsProbabilityMeasure P] {X Y : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) (ℓ : ℝ) :
    P {w | X w + Y w = ℓ} = 0 := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY).1 hXY
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = ℓ} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have : {w | X w + Y w = ℓ} = (fun w => (X w, Y w)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = ℓ} := rfl
  rw [this, ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY) hS, hmap,
    Measure.prod_apply_symm hS, hX.map_eq]
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h0 : ∀ y : ℝ, gaussianReal 0 v ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = ℓ}) = 0 := by
    intro y
    have : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = ℓ} = {ℓ - y} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      change x + y = ℓ ↔ _
      constructor <;> intro h <;> linarith
    rw [this, measure_singleton]
  rw [lintegral_congr (fun y => h0 y), lintegral_zero]

lemma indep3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P)
    (h1 : IndepFun X V P) (h2 : IndepFun (fun w => (X w, V w)) Z P) :
    IndepFun X (fun w => (V w, Z w)) P := by
  have h3 : IndepFun V Z P := by
    have := h2.comp (φ := Prod.snd) (ψ := id) measurable_snd measurable_id
    exact this
  rw [indepFun_iff_map_prod_eq_prod_map_map hX (hV.prodMk hZ)]
  rw [indepFun_iff_map_prod_eq_prod_map_map hX hV] at h1
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hV) hZ] at h2
  rw [indepFun_iff_map_prod_eq_prod_map_map hV hZ] at h3
  rw [h3, ← Measure.prodAssoc_prod, ← h1, ← h2, AEMeasurable.map_map_of_aemeasurable
    (by fun_prop) ((hX.prodMk hV).prodMk hZ)]
  rfl




lemma map_restr_eq [IsProbabilityMeasure P] {ι : Type*} [Countable ι] (X Y : ℝ≥0 → Ω → ℝ)
    (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P) (τ : ι → ℝ≥0) :
    P.map (fun w i => X (τ i) w) = P.map (fun w i => Y (τ i) w) := by
  classical
  let F : ∀ I : Finset ι, Measure (I → ℝ) := fun I => (projectiveFamily (I.image τ)).map
    (fun (x : (I.image τ) → ℝ) (i : I) => x ⟨τ i, Finset.mem_image_of_mem τ i.2⟩)
  have hF : ∀ I, IsFiniteMeasure (F I) := fun I => by dsimp [F]; infer_instance
  have key : ∀ Z : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Z P →
      IsProjectiveLimit (P.map (fun w i => Z (τ i) w)) F := by
    intro Z hZ I
    have hae : AEMeasurable (fun w i => Z (τ i) w) P :=
      aemeasurable_pi_lambda _ (fun i => hZ.aemeasurable _)
    show _ = Measure.map _ (projectiveFamily (I.image τ))
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hae, ← (hZ.hasLaw (I.image τ)).map_eq,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_pi_lambda _ (fun i => measurable_pi_apply _)).aemeasurable
        (hZ.hasLaw (I.image τ)).aemeasurable]
    rfl
  exact IsProjectiveLimit.unique (key X hX) (key Y hY)

/-- the event "f q → 0 as q → 0+ along positive rationals" -/
def Ev : Set (ℚ → ℝ) :=
  ⋂ m : ℕ, ⋃ n : ℕ, ⋂ q : ℚ, ⋂ (_ : 0 < q ∧ (q : ℝ) ≤ 1 / ((n : ℝ) + 1)),
    {f | |f q| ≤ 1 / ((m : ℝ) + 1)}

lemma measurableSet_Ev : MeasurableSet Ev := by
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const

lemma mem_Ev_of_cont (g : ℝ≥0 → ℝ) (hg : Continuous g) (h0 : g 0 = 0) :
    (fun q : ℚ => g (Real.toNNReal q)) ∈ Ev := by
  simp only [Ev, Set.mem_iInter, Set.mem_iUnion]
  intro m
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε := 1 / ((m : ℝ) + 1))
    (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun q hq => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
  have := hδ' (x := Real.toNNReal q) (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ hq0.le, abs_of_pos hq0]
    linarith [hq.2])
  rw [h0, Real.dist_eq, sub_zero] at this
  exact Set.mem_ofPred.2 this.le

lemma tendsto_of_mem_Ev (g : ℝ≥0 → ℝ) (hg : Continuous g)
    (hE : (fun q : ℚ => ((Real.toNNReal q : ℝ≥0) : ℝ) * g (1 / Real.toNNReal q)) ∈ Ev) :
    Tendsto (fun t : ℝ≥0 => g t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  simp only [Ev, Set.mem_iInter, Set.mem_iUnion] at hE
  obtain ⟨n, hn⟩ := hE m
  refine ⟨((n : ℝ≥0) + 1), fun t ht => ?_⟩
  have htpos : (0 : ℝ) < t := by
    have : (0 : ℝ≥0) < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have ht' : ((n : ℝ) + 1) ≤ t := by exact_mod_cast ht
  set s : ℝ := 1 / (t : ℝ) with hs
  have hspos : 0 < s := by positivity
  have hsle : s ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) ht'
  set h : ℝ → ℝ := fun x => x * g (Real.toNNReal (1 / x)) with hh
  have hcont : ContinuousAt h s := by
    have : ContinuousAt (fun x : ℝ => Real.toNNReal (1 / x)) s :=
      continuous_real_toNNReal.continuousAt.comp (continuousAt_const.div continuousAt_id
        hspos.ne')
    exact continuousAt_id.mul (hg.continuousAt.comp this)
  have hq : ∀ q : ℚ, 0 < q → (q : ℝ) ≤ 1 / ((n : ℝ) + 1) → |h q| ≤ 1 / ((m : ℝ) + 1) := by
    intro q hq0 hq1
    have := hn q ⟨hq0, hq1⟩
    have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
    simp only [Set.mem_ofPred] at this
    simp only [hh]
    have e : Real.toNNReal (1 / (q : ℝ)) = 1 / Real.toNNReal q := by
      rw [one_div, one_div, Real.toNNReal_inv]
    rw [e]
    rwa [Real.coe_toNNReal _ hq0'.le] at this
  have hsb : |h s| ≤ 1 / ((m : ℝ) + 1) := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ x in 𝓝 s, 1 / ((m : ℝ) + 1) < |h x| :=
      (continuous_abs.continuousAt.comp hcont).eventually (lt_mem_nhds hcon)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self s hη) hspos)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
    have hd : dist (q : ℝ) s < η := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_left (s - η) 0]
    have := hη' hd
    have := hq q (by exact_mod_cast hq0) (by linarith)
    linarith
  have heq : h s = g t / t := by
    simp only [hh, hs, one_div_one_div, Real.toNNReal_coe]
    field_simp
  rw [Real.dist_eq, sub_zero, ← heq]
  linarith

lemma sublinear [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P)
    (hc : ∀ w, Continuous (fun t => B t w)) :
    ∀ᵐ w ∂P, Tendsto (fun t : ℝ≥0 => B t w / t) atTop (𝓝 0) := by
  have hW := hB.inv
  have hBae : AEMeasurable (fun w (q : ℚ) => B (Real.toNNReal q) w) P :=
    aemeasurable_pi_lambda _ (fun i => hB.aemeasurable _)
  have hWae : AEMeasurable (fun w (q : ℚ) => ((Real.toNNReal q : ℝ≥0) : ℝ) *
      B (1 / Real.toNNReal q) w) P :=
    aemeasurable_pi_lambda _ (fun i => hW.aemeasurable _)
  have h1 : ∀ᵐ w ∂P, (fun (q : ℚ) => B (Real.toNNReal q) w) ∈ Ev := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with w hw
    exact mem_Ev_of_cont _ (hc w) hw
  have h2 : ∀ᵐ f ∂(P.map (fun w (q : ℚ) => B (Real.toNNReal q) w)), f ∈ Ev :=
    (ae_map_iff hBae measurableSet_Ev).2 h1
  rw [map_restr_eq B _ hB hW (fun q : ℚ => Real.toNNReal q)] at h2
  have h3 := (ae_map_iff hWae measurableSet_Ev).1 h2
  filter_upwards [h3] with w hw
  exact tendsto_of_mem_Ev _ (hc w) hw





lemma null_pq [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Bp : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (Bp i) P)
    (hind : iIndepFun (fun i w (t : ℝ≥0) => Bp i t w) P)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (lam : ι → ℝ) (i0 : ι) (hlam : lam i0 ≠ 0)
    (p q : ℚ) (hp : 0 < p) (ℓ : ℝ) :
    P {w | lam i0 * Bp i0 (Real.toNNReal (κ i0 * p)) w +
      (⨅ u : Iq p q, (∑ i, lam i * Bp i (Real.toNNReal (κ i * (u : ℚ))) w -
        lam i0 * Bp i0 (Real.toNNReal (κ i0 * p)) w)) = ℓ} = 0 := by
  set s0 : ℝ≥0 := Real.toNNReal (κ i0 * p) with hs0
  set T : Finset ι := Finset.univ.erase i0 with hT
  let R : ι → Ω → (ℚ → ℝ) := fun i w u => Bp i (Real.toNNReal (κ i * u)) w
  have hRind : iIndepFun R P :=
    hind.comp (fun i (f : ℝ≥0 → ℝ) (u : ℚ) => f (Real.toNNReal (κ i * u)))
      (fun i => measurable_pi_lambda _ (fun u => measurable_pi_apply _))
  have hRae : ∀ i, AEMeasurable (R i) P :=
    fun i => aemeasurable_pi_lambda _ (fun u => (hB i).aemeasurable _)
  have h01 := hRind.indepFun_finset₀ {i0} T (by simp [hT]) hRae
  let X : Ω → ℝ := fun w => lam i0 * Bp i0 s0 w
  let V : Ω → (ℚ → ℝ) := fun w u =>
    Bp i0 (Real.toNNReal (κ i0 * ((max u p : ℚ) : ℝ))) w - Bp i0 s0 w
  let Z : Ω → (T → ℚ → ℝ) := fun w j => R j w
  have hXae : AEMeasurable X P := ((hB i0).aemeasurable _).const_mul _
  have hVae : AEMeasurable V P :=
    aemeasurable_pi_lambda _ (fun u => ((hB i0).aemeasurable _).sub ((hB i0).aemeasurable _))
  have hZae : AEMeasurable Z P := aemeasurable_pi_lambda _ (fun j => hRae j)
  -- (X, V) independent of Z
  have h2 : IndepFun (fun w => (X w, V w)) Z P := by
    have hm : Measurable (fun (x : ({i0} : Finset ι) → ℚ → ℝ) =>
        (lam i0 * x ⟨i0, Finset.mem_singleton_self _⟩ p,
         fun u : ℚ => x ⟨i0, Finset.mem_singleton_self _⟩ (max u p) -
           x ⟨i0, Finset.mem_singleton_self _⟩ p)) := by
      fun_prop
    exact h01.comp hm measurable_id
  -- X independent of V
  have h1 : IndepFun X V P := by
    have hsh := ((hB i0).indepFun_shift s0).symm
    have hm1 : Measurable (fun (x : Set.Iic s0 → ℝ) => lam i0 * x ⟨s0, Set.mem_Iic.2 le_rfl⟩) := by
      fun_prop
    have hm2 : Measurable (fun (f : ℝ≥0 → ℝ) (u : ℚ) =>
        f (Real.toNNReal (κ i0 * ((max u p : ℚ) : ℝ)) - s0)) := by
      fun_prop
    have := hsh.comp hm1 hm2
    convert this using 1
    · rfl
    funext w u
    simp only [Function.comp_apply, V]
    rw [add_tsub_cancel_of_le]
    exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right u p)
      (hκ i0).le)
  have h3 := indep3 hXae hVae hZae h1 h2
  let G : (ℚ → ℝ) × (T → ℚ → ℝ) → ℝ := fun vz =>
    ⨅ u : Iq p q, (lam i0 * vz.1 u + ∑ j : T, lam j * vz.2 j u)
  have hG : Measurable G := by
    refine Measurable.iInf fun u => ?_
    fun_prop
  have h4 : IndepFun X (fun w => G (V w, Z w)) P := h3.comp measurable_id hG
  have hlaw := gaussianReal_const_mul ((hB i0).hasLaw_eval s0) (lam i0)
  rw [mul_zero] at hlaw
  have hYae : AEMeasurable (fun w => G (V w, Z w)) P := hG.comp_aemeasurable (hVae.prodMk hZae)
  have hnull := add_eq_null ?_ hlaw hYae h4 ℓ
  swap
  · refine mul_ne_zero ?_ ?_
    · intro h
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
      simp only [NNReal.coe_mk, NNReal.coe_zero] at this
      exact hlam (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    · rw [hs0]
      apply ne_of_gt
      rw [Real.toNNReal_pos]
      exact mul_pos (hκ i0) (by exact_mod_cast hp)
  have hpt : ∀ w, (⨅ u : Iq p q, (∑ i, lam i * Bp i (Real.toNNReal (κ i * (u : ℚ))) w -
        lam i0 * Bp i0 s0 w)) = G (V w, Z w) := by
    intro w
    simp only [G, V, Z, R]
    congr 1
    funext u
    have hu : max (u : ℚ) p = u := max_eq_left u.2.1
    rw [hu, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), ← hT,
      ← Finset.sum_coe_sort T]
    ring
  have hset : {w | lam i0 * Bp i0 s0 w +
      (⨅ u : Iq p q, (∑ i, lam i * Bp i (Real.toNNReal (κ i * (u : ℚ))) w -
        lam i0 * Bp i0 s0 w)) = ℓ} = {w | X w + G (V w, Z w) = ℓ} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [hpt w]
  rw [hset]
  exact hnull




lemma combo_tendsto (g : Fin 2 → Fin 3 → ℝ≥0 → ℝ)
    (hg : ∀ r c, Tendsto (fun t : ℝ≥0 => g r c t / t) atTop (𝓝 0))
    (lam : Fin 2 → Fin 3 → ℝ) (κ : Fin 2 → ℝ) (hκ : ∀ r, 0 < κ r) :
    Tendsto (fun u : ℝ≥0 =>
      (∑ r : Fin 2, ∑ c : Fin 3, lam r c * g r c (Real.toNNReal (κ r * u))) / u) atTop (𝓝 0) := by
  have ht : ∀ r, Tendsto (fun u : ℝ≥0 => Real.toNNReal (κ r * u)) atTop atTop := fun r =>
    tendsto_real_toNNReal_atTop.comp
      (Tendsto.const_mul_atTop (hκ r) (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have hlim : Tendsto (fun u : ℝ≥0 => ∑ r : Fin 2, ∑ c : Fin 3, lam r c *
      (κ r * (g r c (Real.toNNReal (κ r * u)) / (Real.toNNReal (κ r * u) : ℝ)))) atTop
      (𝓝 (∑ r : Fin 2, ∑ c : Fin 3, lam r c * (κ r * 0))) := by
    refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun c _ => ?_
    exact ((hg r c).comp (ht r)).const_mul _ |>.const_mul _
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp : 0 < κ r * u := mul_pos (hκ r) hu'
  rw [Real.coe_toNNReal _ hp.le]
  have := (hκ r).ne'
  field_simp

lemma det2 (f : ℝ → ℝ) (hf : Continuous f) (a : ℚ → ℝ) (x₀ τ : ℝ) (hτ0 : 0 < τ)
    (hτ : x₀ + f τ = 0) (hpos : ∀ u, 0 ≤ u → u < τ → 0 < x₀ + f u) (δ : ℝ) (hδ : 0 < δ)
    (hneg : ∀ u, τ < u → u < τ + δ → 0 ≤ x₀ + f u) :
    ∃ p q : ℚ, 0 < p ∧ a p + ⨅ u : Iq p q, (f (u : ℚ) - a p) = -x₀ := by
  obtain ⟨p, hp0, hpτ⟩ := exists_rat_btwn hτ0
  obtain ⟨q, hτq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right τ hδ)
  have hpq : p ≤ q := by
    have : (p : ℝ) ≤ q := by linarith
    exact_mod_cast this
  refine ⟨p, q, by exact_mod_cast hp0, ?_⟩
  have hge : ∀ u : Iq p q, -x₀ ≤ f (u : ℚ) := by
    intro u
    have hu1 : (p : ℝ) ≤ (u : ℚ) := by exact_mod_cast u.2.1
    have hu2 : ((u : ℚ) : ℝ) ≤ q := by exact_mod_cast u.2.2
    rcases lt_trichotomy ((u : ℚ) : ℝ) τ with h | h | h
    · linarith [hpos _ (by linarith) h]
    · rw [h]; linarith
    · linarith [hneg _ h (by linarith)]
  have : Nonempty (Iq p q) := ⟨⟨p, le_rfl, hpq⟩⟩
  have hbdd : BddBelow (Set.range fun u : Iq p q => f (u : ℚ) - a p) := by
    refine ⟨-x₀ - a p, ?_⟩
    rintro _ ⟨u, rfl⟩
    linarith [hge u]
  have heq : (⨅ u : Iq p q, (f (u : ℚ) - a p)) = -x₀ - a p := by
    refine le_antisymm ?_ (le_ciInf fun u => by linarith [hge u])
    by_contra h
    push Not at h
    have hc : Tendsto (fun x => f x - a p) (𝓝 τ) (𝓝 (f τ - a p)) :=
      ((hf.sub continuous_const).tendsto τ)
    have hev := hc.eventually_lt_const (by linarith : f τ - a p < ⨅ u : Iq p q,
      (f (u : ℚ) - a p))
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (max_lt (sub_lt_self τ hη) hpτ)
    have hpu : p ≤ u := by
      have : (p : ℝ) ≤ u := (le_max_right _ _).trans hu1.le
      exact_mod_cast this
    have huq : u ≤ q := by
      have : (u : ℝ) ≤ q := by linarith
      exact_mod_cast this
    have hd : dist (u : ℝ) τ < η := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_left (τ - η) p]
    have h1 := hη' hd
    have h2 := ciInf_le hbdd (⟨u, hpu, huq⟩ : Iq p q)
    simp only at h2
    linarith
  rw [heq]
  ring


end K2ePriv

namespace EthierKurtz
end EthierKurtz

open EthierKurtz

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hBm : ∀ r c t, Measurable (B r c t))
    (hBc : ∀ r c w, Continuous (fun t => B r c t w))
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P)
    (lam : Fin 2 → Fin 3 → ℝ) (κ : Fin 2 → ℝ) (hκ : ∀ r, 0 < κ r)
    (x₀ : ℝ) (hx₀ : 0 ≤ x₀) :
    ∀ᵐ w ∂P,
      Tendsto (fun u : ℝ≥0 =>
        (∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * u)) w) / u)
        atTop (𝓝 0) ∧
      ∀ τ : ℝ≥0, 0 < τ →
        x₀ + ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * τ)) w = 0 →
        (∀ u < τ, 0 < x₀ + ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * u)) w) →
        ∀ δ : ℝ≥0, 0 < δ → ∃ u, τ < u ∧ u < τ + δ ∧
          x₀ + ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (κ r * u)) w < 0 := by
  classical
  have h1 : ∀ᵐ w ∂P, ∀ r c, Tendsto (fun t : ℝ≥0 => B r c t w / t) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro c
    exact K2ePriv.sublinear (B r c) (hB r c).toIsPreBrownianReal (hBc r c)
  by_cases hall : ∀ r c, lam r c = 0
  · filter_upwards [h1] with w hw
    refine ⟨K2ePriv.combo_tendsto (fun r c t => B r c t w) hw lam κ hκ, ?_⟩
    intro τ hτ0 hτ hpos
    simp only [hall, zero_mul, Finset.sum_const_zero, add_zero] at hτ hpos
    exact absurd (hpos 0 hτ0) (by rw [hτ]; exact lt_irrefl 0)
  push Not at hall
  obtain ⟨r0, c0, hl⟩ := hall
  let Bp : Fin 2 × Fin 3 → ℝ≥0 → Ω → ℝ := fun i => B i.1 i.2
  let κ' : Fin 2 × Fin 3 → ℝ := fun i => κ i.1
  let lam' : Fin 2 × Fin 3 → ℝ := fun i => lam i.1 i.2
  have h2 : ∀ᵐ w ∂P, ∀ p q : ℚ, 0 < p →
      lam' (r0, c0) * Bp (r0, c0) (Real.toNNReal (κ' (r0, c0) * p)) w +
      (⨅ u : K2ePriv.Iq p q, (∑ i, lam' i * Bp i (Real.toNNReal (κ' i * (u : ℚ))) w -
        lam' (r0, c0) * Bp (r0, c0) (Real.toNNReal (κ' (r0, c0) * p)) w)) ≠ -x₀ := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
    by_cases hp : 0 < p
    · have := K2ePriv.null_pq Bp (fun i => (hB i.1 i.2).toIsPreBrownianReal) hind κ'
        (fun i => hκ i.1) lam' (r0, c0) hl p q hp (-x₀)
      rw [ae_iff]
      refine le_antisymm (le_trans (measure_mono ?_) this.le) (by simp)
      intro w hw
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hw ⊢
      obtain ⟨_, hw⟩ := hw
      exact hw
    · exact Filter.Eventually.of_forall (fun w h => absurd h hp)
  filter_upwards [h1, h2] with w hw hw2
  refine ⟨K2ePriv.combo_tendsto (fun r c t => B r c t w) hw lam κ hκ, ?_⟩
  intro τ hτ0 hτ hpos δ hδ
  by_contra hcon
  push Not at hcon
  let f : ℝ → ℝ := fun x => ∑ i, lam' i * Bp i (Real.toNNReal (κ' i * x)) w
  have hfβ : ∀ x : ℝ, f x = ∑ r, ∑ c, lam r c * B r c (Real.toNNReal (κ r * x)) w :=
    fun x => Fintype.sum_prod_type' (fun r c => lam r c * B r c (Real.toNNReal (κ r * x)) w)
  have hfc : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hBc i.1 i.2 w).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  obtain ⟨p, q, hp, hpq⟩ := K2ePriv.det2 f hfc
    (fun p => lam' (r0, c0) * Bp (r0, c0) (Real.toNNReal (κ' (r0, c0) * p)) w) x₀ τ
    (by exact_mod_cast hτ0) (by rw [hfβ]; exact hτ)
    (fun u hu0 huτ => by
      rw [hfβ]
      have := hpos (Real.toNNReal u) ((Real.toNNReal_lt_iff_lt_coe hu0).2 huτ)
      rwa [Real.coe_toNNReal _ hu0] at this)
    δ (by exact_mod_cast hδ)
    (fun u h1 h2 => by
      have hu0 : 0 ≤ u := le_trans τ.2 h1.le
      rw [hfβ]
      have := hcon (Real.toNNReal u) (Real.lt_toNNReal_iff_coe_lt.2 h1)
        ((Real.toNNReal_lt_iff_lt_coe hu0).2 (by exact_mod_cast h2))
      rwa [Real.coe_toNNReal _ hu0] at this)
  exact hw2 p q hp hpq

