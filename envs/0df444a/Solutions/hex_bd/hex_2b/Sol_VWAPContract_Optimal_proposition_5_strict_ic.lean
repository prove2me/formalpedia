-- Prove2me | solution 1 for VWAPContract.Optimal.proposition_5_strict_ic
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:22.667593+00:00
-- url     : https://prove2.me/submissions/e06ebe83-ff4e-4cd4-85df-353dff438efb

import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false

open MeasureTheory

/-- A strictly increasing concave function on ℝ has a nonnegative supergradient at 0. -/
lemma vwap_supergrad {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) (hmono : StrictMono u) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, u x ≤ u 0 + c * x := by
  have hg : ConvexOn ℝ Set.univ (fun x => -u x) := hu.neg
  have hint : (0:ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  set c' := derivWithin (fun x => -u x) (Set.Ioi 0) 0 with hc'
  have hR : ∀ y : ℝ, 0 < y → c' ≤ (-u y - -u 0) / (y - 0) := by
    intro y hy
    have := hg.rightDeriv_le_slope (Set.mem_univ 0) (Set.mem_univ y) hy
      (hg.differentiableWithinAt_Ioi_of_mem_interior hint)
    rwa [slope_def_field] at this
  refine ⟨-c', ?_, ?_⟩
  · have h1 := hR 1 one_pos
    have := hmono (zero_lt_one' ℝ)
    norm_num at h1
    linarith
  · intro x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 := hg.slope_le_leftDeriv (Set.mem_univ x) (Set.mem_univ 0) hx
        (hg.differentiableWithinAt_Iio_of_mem_interior hint)
      have h2 := hg.leftDeriv_le_rightDeriv_of_mem_interior hint
      rw [slope_def_field] at h1
      have h3 : (-u 0 - -u x) / (0 - x) ≤ c' := h1.trans h2
      rw [div_le_iff₀ (by linarith)] at h3
      nlinarith
    · subst hx; simp
    · have h3 := hR x hx
      rw [le_div_iff₀ (by linarith)] at h3
      nlinarith

/-- Weighted Chebyshev sum inequality for oppositely ordered sequences. -/
lemma vwap_cheb {T : ℕ} (y V h : Fin T → ℝ) (hy : ∀ t, 0 ≤ y t) (hs : ∑ t, y t = 1)
    (hpair : ∀ s t, 0 < y s → 0 < y t → (V t - V s) * (h t - h s) ≤ 0) :
    ∑ t, y t * V t * h t ≤ (∑ t, y t * V t) * ∑ t, y t * h t := by
  have e1 : ∑ t, ∑ s, y t * y s * V t * h t = ∑ t, y t * V t * h t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ s, y t * y s * V t * h t = ∑ s, (y t * V t * h t) * y s :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have e2 : ∑ t, ∑ s, y t * y s * V t * h s = (∑ t, y t * V t) * ∑ t, y t * h t := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  have key : ∑ t, y t * V t * h t - (∑ t, y t * V t) * ∑ t, y t * h t
      = ∑ t, ∑ s, y t * y s * V t * (h t - h s) := by
    rw [← e1, ← e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have sym : ∑ t, ∑ s, y t * y s * V t * (h t - h s)
      = ∑ t, ∑ s, y s * y t * V s * (h s - h t) := Finset.sum_comm
  have hneg : ∑ t, ∑ s, (y t * y s * V t * (h t - h s) + y s * y t * V s * (h s - h t)) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ => Finset.sum_nonpos fun s _ => ?_
    have e : y t * y s * V t * (h t - h s) + y s * y t * V s * (h s - h t)
        = y t * y s * ((V t - V s) * (h t - h s)) := by ring
    rw [e]
    rcases (hy t).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rcases (hy s).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hpair s t h1 h0)
  have split : ∑ t, ∑ s, (y t * y s * V t * (h t - h s) + y s * y t * V s * (h s - h t))
      = ∑ t, ∑ s, y t * y s * V t * (h t - h s) + ∑ t, ∑ s, y s * y t * V s * (h s - h t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_add_distrib
  linarith

/-- Pointwise: the VWAP-weighted average impact never exceeds the schedule-weighted one. -/
lemma vwap_impact {T : ℕ} (hfun : ℝ → ℝ) (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hh : StrictMonoOn hfun (Set.Ici 0))
    (hvolpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvolV : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e))
    (hV : StrictAntiOn V (Set.Ioi 0))
    (e y : Fin T → ℝ) (he : ∀ t, 0 < e t) (hy : ∀ t, 0 ≤ y t) (hs : ∑ t, y t = 1) :
    ∑ t, vol (y t) (e t) * hfun (y t / e t)
      ≤ (∑ t, vol (y t) (e t)) * ∑ t, y t * hfun (y t / e t) := by
  set r : Fin T → ℝ := fun t => y t / e t with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t => div_nonneg (hy t) (he t).le
  set H := ∑ t, y t * hfun (r t) with hH
  set z : Fin T → ℝ := fun t => if y t = 0 then vol (y t) (e t) else 0 with hz
  have hvz : ∀ t, vol (y t) (e t) = y t * V (r t) + z t := by
    intro t
    by_cases h0 : y t = 0
    · simp [hz, h0]
    · have hpos : 0 < y t := lt_of_le_of_ne (hy t) (Ne.symm h0)
      simp [hz, h0, hvolV _ _ hpos (he t), hr]
  have hz0 : ∀ t, 0 ≤ z t := by
    intro t; simp only [hz]; split_ifs
    · exact (hvolpos _ _ (hy t) (he t)).le
    · exact le_rfl
  have hh0 : hfun 0 ≤ H := by
    have : ∑ t, y t * hfun 0 ≤ H :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (hh.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hr0 t)) (hr0 t)) (hy t)
    rwa [← Finset.sum_mul, hs, one_mul] at this
  have hcheb := vwap_cheb y (fun t => V (r t)) (fun t => hfun (r t)) hy hs (by
    intro s t hs' ht'
    have hrs : 0 < r s := div_pos hs' (he s)
    have hrt : 0 < r t := div_pos ht' (he t)
    rcases le_total (r s) (r t) with hle | hle
    · have h1 := hV.antitoneOn (Set.mem_Ioi.2 hrs) (Set.mem_Ioi.2 hrt) hle
      have h2 := hh.monotoneOn (Set.mem_Ici.2 hrs.le) (Set.mem_Ici.2 hrt.le) hle
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have h1 := hV.antitoneOn (Set.mem_Ioi.2 hrt) (Set.mem_Ioi.2 hrs) hle
      have h2 := hh.monotoneOn (Set.mem_Ici.2 hrt.le) (Set.mem_Ici.2 hrs.le) hle
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hzH : ∑ t, z t * hfun (r t) ≤ ∑ t, z t * H := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h0 : y t = 0
    · have : r t = 0 := by simp [hr, h0]
      rw [this]; exact mul_le_mul_of_nonneg_left hh0 (hz0 t)
    · simp [hz, h0]
  have lhs : ∑ t, vol (y t) (e t) * hfun (r t)
      = ∑ t, y t * V (r t) * hfun (r t) + ∑ t, z t * hfun (r t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [hvz t]; ring
  have rhs : ∑ t, vol (y t) (e t) = ∑ t, y t * V (r t) + ∑ t, z t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hvz t
  show ∑ t, vol (y t) (e t) * hfun (r t) ≤ (∑ t, vol (y t) (e t)) * H
  have hzH' : ∑ t, z t * H = (∑ t, z t) * H := (Finset.sum_mul _ _ _).symm
  rw [lhs, rhs, add_mul]
  beta_reduce at hcheb
  linarith

open VWAPContract.Optimal in
/-- Conditional mean zero (mean `mu`) of the shocks against any bounded `eta`-measurable weight. -/
lemma vwap_noise {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω) (hM : M.Standing)
    (G : (Fin T → ℝ) → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ ω, |G (M.eta ω)| ≤ C)
    (t : Fin T) :
    Integrable (fun ω => G (M.eta ω)) M.P ∧
    Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P ∧
    ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
  obtain ⟨hP, -, hη, -, -, hεi, hce, -⟩ := hM
  have hle : etaAlg M ≤ ‹MeasurableSpace Ω› := hη.comap_le
  have hGm : StronglyMeasurable[etaAlg M] (fun ω => G (M.eta ω)) :=
    (hG.comp (comap_measurable M.eta)).stronglyMeasurable
  have hGa : AEStronglyMeasurable (fun ω => G (M.eta ω)) M.P :=
    (hG.comp hη).aestronglyMeasurable
  have hGi : Integrable (fun ω => G (M.eta ω)) M.P :=
    Integrable.of_bound hGa C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hprod : Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P :=
    (hεi t).bdd_mul hGa (c := C) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  refine ⟨hGi, hprod, ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := M.P) hGm hprod (hεi t)
  calc ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P
      = ∫ ω, (M.P[(fun ω => G (M.eta ω)) * (fun ω => M.eps ω t) | etaAlg M]) ω ∂M.P := by
        rw [integral_condExp hle]; rfl
    _ = ∫ ω, G (M.eta ω) * M.mu ∂M.P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hce t] with ω h1 h2
        rw [h1, Pi.mul_apply, h2]
    _ = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
        rw [integral_mul_const, mul_comm]

open VWAPContract.Optimal in
lemma vwap_cost_split {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (ω : Ω) :
    cost M X ω = ∑ t, M.h (X (M.eta ω) t / M.eta ω t) * X (M.eta ω) t
      + ∑ t, X (M.eta ω) t * M.eps ω t := by
  unfold cost price
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

open VWAPContract.Optimal in
/-- Finite Jensen: the first-best impact cost is a pointwise lower bound. -/
lemma vwap_fb_lower {T : ℕ} (hfun : ℝ → ℝ)
    (hconv : StrictConvexOn ℝ (Set.Ici 0) (fun y => y * hfun y))
    (e x : Fin T → ℝ) (he : ∀ t, 0 < e t) (hx : ∀ t, 0 ≤ x t) (hs : ∑ t, x t = 1)
    (hS : 0 < ∑ t, e t) :
    hfun (1 / ∑ t, e t) ≤ ∑ t, hfun (x t / e t) * x t := by
  set S := ∑ t, e t with hSdef
  have hw0 : ∀ t ∈ Finset.univ, 0 ≤ e t / S := fun t _ => div_nonneg (he t).le hS.le
  have hw1 : ∑ t, e t / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
  have hmem : ∀ t ∈ Finset.univ, x t / e t ∈ Set.Ici (0:ℝ) :=
    fun t _ => Set.mem_Ici.2 (div_nonneg (hx t) (he t).le)
  have J := hconv.convexOn.map_sum_le hw0 hw1 hmem
  have hpt : ∑ t, (e t / S) • (x t / e t) = 1 / S := by
    simp only [smul_eq_mul]
    rw [show (1:ℝ) / S = (∑ t, x t) / S by rw [hs], Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp [(he t).ne']
  have hval : ∑ t, (e t / S) • ((x t / e t) * hfun (x t / e t))
      = (∑ t, hfun (x t / e t) * x t) / S := by
    simp only [smul_eq_mul]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp [(he t).ne']
  rw [hpt, hval] at J
  have := (le_div_iff₀ hS).1 J
  have e3 : 1 / S * hfun (1 / S) * S = hfun (1 / S) := by field_simp
  linarith

open VWAPContract.Optimal in
lemma r9vwap_facts {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) (hM : M.Standing) :
    IsPolicy (xFB (T := T)) ∧ Integrable (cost M xFB) M.P ∧
    ((∫ ω, cost M xFB ω ∂M.P) = M.mu + ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P) ∧
    (∀ ω, pay M tauVWAP xFB ω = cost M xFB ω) ∧
    (∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → Integrable (cost M X) M.P →
      ∫ ω, cost M xFB ω ∂M.P ≤ ∫ ω, cost M X ω ∂M.P) := by
  have hM' := hM
  obtain ⟨hP, hT, hη, hε, hηpos, hεi, hce, hhm, hhmono, hconv, hvolm, hvolpos, hvolV, hVanti,
    humono, hucon, hhint⟩ := hM'
  haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hSpos : ∀ e : Fin T → ℝ, (∀ t, 0 < e t) → 0 < ∑ t, e t := fun e he =>
    Finset.sum_pos (fun t _ => he t) Finset.univ_nonempty
  -- the first-best policy
  have hpolFB : IsPolicy (xFB (T := T)) := by
    refine ⟨?_, fun e he => ⟨fun t => div_nonneg (he t).le (hSpos e he).le, ?_⟩⟩
    · unfold xFB; fun_prop
    · unfold xFB; rw [← Finset.sum_div, div_self (hSpos e he).ne']
  have hcontract : IsContract (tauVWAP (T := T)) := by
    unfold IsContract
    show Measurable (fun q : (Fin T → ℝ) × (Fin T → ℝ) => (∑ t, q.1 t * q.2 t) / ∑ s, q.2 s)
    fun_prop
  -- schedule facts for any policy along the path
  have hsched : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → ∀ ω,
      (∀ t, 0 ≤ X (M.eta ω) t) ∧ ∑ t, X (M.eta ω) t = 1 := fun X hX ω =>
    hX.2 _ (hηpos ω)
  -- noise term of the cost of any policy has mean mu
  have hnoiseX : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X →
      Integrable (fun ω => ∑ t, X (M.eta ω) t * M.eps ω t) M.P ∧
      ∫ ω, ∑ t, X (M.eta ω) t * M.eps ω t ∂M.P = M.mu := by
    intro X hX
    have hXt : ∀ t, Measurable (fun e => X e t) := fun t =>
      (measurable_pi_apply t).comp hX.1
    have hb : ∀ t ω, |X (M.eta ω) t| ≤ 1 := by
      intro t ω
      obtain ⟨h0, h1⟩ := hsched X hX ω
      rw [abs_of_nonneg (h0 t), ← h1]
      exact Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ t)
    have hN := fun t => vwap_noise M hM (fun e => X e t) (hXt t) 1 (hb t) t
    refine ⟨integrable_finsetSum _ fun t _ => (hN t).2.1, ?_⟩
    rw [integral_finsetSum _ fun t _ => (hN t).2.1]
    simp_rw [fun t => (hN t).2.2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun t _ => (hN t).1]
    simp_rw [fun ω => (hsched X hX ω).2]
    simp
  -- first-best cost
  have hFBimp : ∀ ω, ∑ t, M.h (xFB (M.eta ω) t / M.eta ω t) * xFB (M.eta ω) t
      = M.h (1 / ∑ t, M.eta ω t) := by
    intro ω
    have hS := hSpos _ (hηpos ω)
    have : ∀ t, xFB (M.eta ω) t / M.eta ω t = 1 / ∑ t, M.eta ω t := by
      intro t; unfold xFB; field_simp [(hηpos ω t).ne']
    simp_rw [this]
    rw [← Finset.mul_sum, (hsched _ hpolFB ω).2, mul_one]
  have hcostFB : ∀ ω, cost M xFB ω
      = M.h (1 / ∑ t, M.eta ω t) + ∑ t, xFB (M.eta ω) t * M.eps ω t := by
    intro ω; rw [vwap_cost_split, hFBimp]
  have hcostFBi : Integrable (cost M xFB) M.P := by
    have := hhint.add (hnoiseX _ hpolFB).1
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]; rw [hcostFB]
  -- pay equals cost under VWAP with the first-best schedule
  have hpayFB : ∀ ω, pay M tauVWAP xFB ω = cost M xFB ω := by
    intro ω
    have hS := hSpos _ (hηpos ω)
    have hx : ∀ t, 0 < xFB (M.eta ω) t := fun t => div_pos (hηpos ω t) hS
    have hv : ∀ t, M.vol (xFB (M.eta ω) t) (M.eta ω t)
        = xFB (M.eta ω) t * M.V (1 / ∑ t, M.eta ω t) := by
      intro t
      rw [hvolV _ _ (hx t) (hηpos ω t)]
      congr 2; unfold xFB; field_simp [(hηpos ω t).ne']
    obtain ⟨t0⟩ := (inferInstance : Nonempty (Fin T))
    have hVpos : 0 < M.V (1 / ∑ t, M.eta ω t) := by
      have := hvolpos _ _ (hx t0).le (hηpos ω t0)
      rw [hv t0] at this
      exact pos_of_mul_pos_right this (hx t0).le
    unfold pay tauVWAP mktVol cost
    simp_rw [hv]
    rw [← Finset.sum_mul, (hsched _ hpolFB ω).2, one_mul]
    rw [div_eq_iff hVpos.ne']
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hutilFB : ∀ ω, dealerUtil M tauVWAP xFB ω = M.u 0 := by
    intro ω; unfold dealerUtil; rw [hpayFB, sub_self]
  have hEUFB : dealerEU M tauVWAP xFB = M.u 0 := by
    unfold dealerEU; simp_rw [hutilFB]; simp
  -- integrated cost comparison: first best is cheapest in expectation
  have hcost_le : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → Integrable (cost M X) M.P →
      ∫ ω, cost M xFB ω ∂M.P ≤ ∫ ω, cost M X ω ∂M.P := by
    intro X hX hXi
    obtain ⟨hNi, hNe⟩ := hnoiseX X hX
    obtain ⟨hNFi, hNFe⟩ := hnoiseX _ hpolFB
    have hIi : Integrable (fun ω => cost M X ω - ∑ t, X (M.eta ω) t * M.eps ω t) M.P :=
      hXi.sub hNi
    have h1 : ∫ ω, cost M X ω ∂M.P
        = ∫ ω, (cost M X ω - ∑ t, X (M.eta ω) t * M.eps ω t) ∂M.P + M.mu := by
      rw [integral_sub hXi hNi, hNe]; ring
    have h2 : ∫ ω, cost M xFB ω ∂M.P = ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P + M.mu := by
      simp_rw [hcostFB]
      rw [integral_add hhint hNFi, hNFe]
    rw [h1, h2]
    have : ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P
        ≤ ∫ ω, (cost M X ω - ∑ t, X (M.eta ω) t * M.eps ω t) ∂M.P := by
      refine integral_mono hhint hIi fun ω => ?_
      simp only
      rw [vwap_cost_split, add_sub_cancel_right]
      obtain ⟨h0, h1⟩ := hsched X hX ω
      exact vwap_fb_lower M.h hconv _ _ (hηpos ω) h0 h1 (hSpos _ (hηpos ω))
    linarith
  refine ⟨hpolFB, hcostFBi, ?_, hpayFB, hcost_le⟩
  simp_rw [hcostFB]
  rw [integral_add hhint (hnoiseX _ hpolFB).1, (hnoiseX _ hpolFB).2]
  ring
open VWAPContract.Optimal in
lemma r9vwap_noise_general {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω)
    [IsProbabilityMeasure M.P] (heta : Measurable M.eta)
    (heps : ∀ t, Integrable (fun ω => M.eps ω t) M.P)
    (hcond : ∀ t, M.P[fun ω => M.eps ω t | etaAlg M] =ᵐ[M.P] fun _ => M.mu)
    (G : (Fin T → ℝ) → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ ω, |G (M.eta ω)| ≤ C)
    (t : Fin T) :
    Integrable (fun ω => G (M.eta ω)) M.P ∧
    Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P ∧
    ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
  have hle : etaAlg M ≤ ‹MeasurableSpace Ω› := heta.comap_le
  have hGm : StronglyMeasurable[etaAlg M] (fun ω => G (M.eta ω)) :=
    (hG.comp (comap_measurable M.eta)).stronglyMeasurable
  have hGa : AEStronglyMeasurable (fun ω => G (M.eta ω)) M.P :=
    (hG.comp heta).aestronglyMeasurable
  have hGi : Integrable (fun ω => G (M.eta ω)) M.P :=
    Integrable.of_bound hGa C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hprod : Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P :=
    (heps t).bdd_mul hGa (c := C) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  refine ⟨hGi, hprod, ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := M.P) hGm hprod (heps t)
  calc ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P
      = ∫ ω, (M.P[(fun ω => G (M.eta ω)) * (fun ω => M.eps ω t) | etaAlg M]) ω ∂M.P := by
        rw [integral_condExp hle]; rfl
    _ = ∫ ω, G (M.eta ω) * M.mu ∂M.P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hcond t] with ω h1 h2
        rw [h1, Pi.mul_apply, h2]
    _ = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
        rw [integral_mul_const, mul_comm]

open VWAPContract.Optimal MeasureTheory Set

lemma r9vwap_cov_identity {n : ℕ} (x v H : Fin n → ℝ) :
    (∑ t, ∑ s, (x s * v t - x t * v s) * (H t - H s)) =
    2 * ((∑ s, x s) * (∑ t, H t * v t) - (∑ s, v s) * (∑ t, H t * x t)) := by
  have hs : ∀ a b : Fin n → ℝ, (∑ t, ∑ s, a s * b t) = (∑ s, a s) * ∑ t, b t := by
    intro a b
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  calc
    (∑ t, ∑ s, (x s * v t - x t * v s) * (H t - H s)) =
        ∑ t, ∑ s, (x s * (H t * v t) - (H s * x s) * v t -
          v s * (H t * x t) + (H s * v s) * x t) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hs x (fun t => H t * v t), hs (fun s => H s * x s) v,
        hs v (fun t => H t * x t), hs (fun s => H s * v s) x]
      ring

lemma r9vwap_covariance {n : ℕ} (h : ℝ → ℝ) (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hh : StrictMonoOn h (Ici 0))
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e))
    (hV : StrictAntiOn V (Ioi 0))
    (x e : Fin n → ℝ) (hx : ∀ t, 0 ≤ x t) (he : ∀ t, 0 < e t) :
    ((∑ t, x t) * (∑ t, h (x t / e t) * vol (x t) (e t)) ≤
      (∑ t, vol (x t) (e t)) * (∑ t, h (x t / e t) * x t)) ∧
    (((∑ t, x t) * (∑ t, h (x t / e t) * vol (x t) (e t)) =
      (∑ t, vol (x t) (e t)) * (∑ t, h (x t / e t) * x t)) ↔
      ∀ s t, x s / e s = x t / e t) := by
  classical
  let r := fun t => x t / e t
  let v := fun t => vol (x t) (e t)
  let H := fun t => h (r t)
  let d := fun s t => (x s * v t - x t * v s) * (H t - H s)
  have hr0 : ∀ t, 0 ≤ r t := fun t => div_nonneg (hx t) (he t).le
  have hv0 : ∀ t, 0 < v t := fun t => hvpos _ _ (hx t) (he t)
  have hstep : ∀ s t, r s < r t → d s t < 0 := by
    intro s t hst
    have hrt : 0 < r t := lt_of_le_of_lt (hr0 s) hst
    have hxt : 0 < x t := (div_pos_iff_of_pos_right (he t)).1 hrt
    have hHt : 0 < H t - H s := sub_pos.mpr (hh (hr0 s) (hr0 t) hst)
    have hc : x s * v t - x t * v s < 0 := by
      rcases (hx s).eq_or_lt with hs | hs
      · rw [← hs, zero_mul, zero_sub]
        exact neg_neg_of_pos (mul_pos hxt (hv0 s))
      · have hrs : 0 < r s := div_pos hs (he s)
        have hanti : V (r t) < V (r s) := hV hrs hrt hst
        have hvs : v s = x s * V (r s) := hvform _ _ hs (he s)
        have hvt : v t = x t * V (r t) := hvform _ _ hxt (he t)
        rw [hvs, hvt]
        have heq : x s * (x t * V (r t)) - x t * (x s * V (r s)) =
            (x s * x t) * (V (r t) - V (r s)) := by ring
        rw [heq]
        exact mul_neg_of_pos_of_neg (mul_pos hs hxt) (sub_neg.mpr hanti)
    exact mul_neg_of_neg_of_pos hc hHt
  have hd : ∀ s t, d s t ≤ 0 ∧ (d s t = 0 ↔ r s = r t) := by
    intro s t
    rcases lt_trichotomy (r s) (r t) with hlt | heq | hgt
    · have hn := hstep s t hlt
      exact ⟨hn.le, ⟨fun hz => False.elim (hn.ne hz), fun hr => False.elim (hlt.ne hr)⟩⟩
    · have hz : d s t = 0 := by simp [d, H, heq]
      exact ⟨hz.le, ⟨fun _ => heq, fun _ => hz⟩⟩
    · have hn := hstep t s hgt
      have hsym : d s t = d t s := by dsimp [d]; ring
      rw [← hsym] at hn
      exact ⟨hn.le, ⟨fun hz => False.elim (hn.ne hz), fun hr => False.elim (hgt.ne hr.symm)⟩⟩
  have hsum : ∑ t, ∑ s, d s t ≤ 0 :=
    Finset.sum_nonpos fun t _ => Finset.sum_nonpos fun s _ => (hd s t).1
  have hiden := r9vwap_cov_identity x v H
  change (∑ t, ∑ s, d s t) = _ at hiden
  have hle := hsum
  rw [hiden] at hle
  refine ⟨by dsimp [H, r, v] at hle; linarith, ?_⟩
  constructor
  · intro hhEq
    have hzero : ∑ t, ∑ s, d s t = 0 := by
      rw [hiden]
      change 2 * (_ - _) = 0
      dsimp [H, r, v]
      rw [hhEq, sub_self, mul_zero]
    have hrows : ∀ t ∈ Finset.univ, (∑ s, d s t) ≤ 0 :=
      fun t _ => Finset.sum_nonpos fun s _ => (hd s t).1
    have hrow := (Finset.sum_eq_zero_iff_of_nonpos hrows).1 hzero
    intro s t
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun s _ => (hd s t).1)).1
      (hrow t (Finset.mem_univ t)) s (Finset.mem_univ s)
    exact (hd s t).2.1 hz
  · intro hr
    have hzero : ∑ t, ∑ s, d s t = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      apply Finset.sum_eq_zero
      intro s _
      exact (hd s t).2.2 (hr s t)
    rw [hiden] at hzero
    dsimp [H, r, v] at hzero
    linarith

open VWAPContract.Optimal MeasureTheory Set

theorem r9vwap_jensen
    (h : ℝ → ℝ) (hconv : StrictConvexOn ℝ (Set.Ici 0) (fun y => y * h y)) :
    ∀ (n : ℕ) (x e : Fin n → ℝ), IsSchedule x → (∀ t, 0 < e t) →
      h (1 / ∑ t, e t) ≤ ∑ t, h (x t / e t) * x t ∧
      (h (1 / ∑ t, e t) = ∑ t, h (x t / e t) * x t ↔ ∀ t, x t = xFB e t) := by
  intro n x e hx he
  classical
  have hn : 0 < n := by
    by_contra hh
    have hn0 : n = 0 := by omega
    subst n
    have := hx.2
    simp at this
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < ∑ t, e t := Finset.sum_pos (fun t _ => he t) Finset.univ_nonempty
  refine ⟨vwap_fb_lower h hconv e x he hx.1 hx.2 hS, ?_⟩
  set S := ∑ t, e t with hSdef
  have hw0 : ∀ t ∈ Finset.univ, 0 < e t / S := fun t _ => div_pos (he t) hS
  have hw1 : ∑ t, e t / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
  have hmem : ∀ t ∈ Finset.univ, x t / e t ∈ Set.Ici (0:ℝ) :=
    fun t _ => Set.mem_Ici.2 (div_nonneg (hx.1 t) (he t).le)
  have hpt : ∑ t, (e t / S) • (x t / e t) = 1 / S := by
    simp only [smul_eq_mul]
    rw [show (1:ℝ) / S = (∑ t, x t) / S by rw [hx.2], Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp [(he t).ne']
  have hval : ∑ t, (e t / S) • ((x t / e t) * h (x t / e t))
      = (∑ t, h (x t / e t) * x t) / S := by
    simp only [smul_eq_mul]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp [(he t).ne']
  have hJ := hconv.map_sum_eq_iff hw0 hw1 hmem
  rw [hpt, hval] at hJ
  constructor
  · intro hh t
    have hEq : (1 / S) * h (1 / S) = (∑ s, h (x s / e s) * x s) / S := by
      rw [← hh]
      ring
    have hr := hJ.1 hEq t (Finset.mem_univ t)
    unfold xFB
    apply (div_eq_iff (he t).ne').1 at hr
    rw [hr]
    ring
  · intro hh
    have hr : ∀ t, x t / e t = 1 / S := by
      intro t
      rw [hh t]
      change (e t / S) / e t = 1 / S
      field_simp [(he t).ne']
    simp_rw [hr]
    rw [← Finset.mul_sum, hx.2, mul_one]


theorem r9vwap_cond_noise_sum {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) [IsProbabilityMeasure M.P]
    (heta : Measurable M.eta)
    (heps : ∀ t, Integrable (fun ω => M.eps ω t) M.P)
    (hcond : ∀ t, M.P[fun ω => M.eps ω t | etaAlg M] =ᵐ[M.P] fun _ => M.mu)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (hXm : Measurable X)
    (hsum : ∀ᵐ ω ∂M.P, ∑ t, X (M.eta ω) t = 1)
    (hint : ∀ t, Integrable (fun ω => M.eps ω t * X (M.eta ω) t) M.P) :
    (fun ω => ∑ t, M.P[fun ω' => M.eps ω' t * X (M.eta ω') t | etaAlg M] ω)
      =ᵐ[M.P] fun _ => M.mu := by
  have hp : ∀ t, (M.P[fun ω => M.eps ω t * X (M.eta ω) t | etaAlg M])
      =ᵐ[M.P] fun ω => M.mu * X (M.eta ω) t := by
    intro t
    have hm : StronglyMeasurable[etaAlg M] (fun ω => X (M.eta ω) t) :=
      (((measurable_pi_apply t).comp hXm).comp (comap_measurable M.eta)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_right (μ := M.P) hm (hint t) (heps t)
    simp only [Pi.mul_def] at hpull
    filter_upwards [hpull, hcond t] with ω h1 h2
    simpa only [Pi.mul_apply, h2] using h1
  have ha : ∀ᵐ ω ∂M.P, ∀ t, (M.P[fun ω' => M.eps ω' t * X (M.eta ω') t | etaAlg M]) ω
      = M.mu * X (M.eta ω) t := ae_all_iff.2 hp
  filter_upwards [ha, hsum] with ω h1 h2
  simp_rw [h1]
  rw [← Finset.mul_sum, h2, mul_one]


theorem r9vwap_cov_eq_schedule
    (h : ℝ → ℝ) (vol : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hh : StrictMonoOn h (Set.Ici 0))
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < vol x e)
    (hvform : ∀ x e, 0 < x → 0 < e → vol x e = x * V (x / e))
    (hV : StrictAntiOn V (Set.Ioi 0)) :
    ∀ (n : ℕ) (x e : Fin n → ℝ), IsSchedule x → (∀ t, 0 < e t) →
      ((∑ t, x t) * (∑ t, h (x t / e t) * vol (x t) (e t)) =
        (∑ t, vol (x t) (e t)) * (∑ t, h (x t / e t) * x t) ↔
        ∀ t, x t = xFB e t) := by
  intro n x e hx he
  have hn : 0 < n := by
    by_contra hh
    have hn0 : n = 0 := by omega
    subst n
    have := hx.2
    simp at this
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < ∑ t, e t := Finset.sum_pos (fun t _ => he t) Finset.univ_nonempty
  rw [(r9vwap_covariance h vol V hh hvpos hvform hV x e hx.1 he).2]
  constructor
  · intro hr t
    have hm : (∑ s, e s) * (x t / e t) = ∑ s, x s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hr s t]
      field_simp [(he s).ne']
    rw [hx.2] at hm
    field_simp [(he t).ne'] at hm
    unfold xFB
    apply (eq_div_iff hS.ne').2
    nlinarith
  · intro hxFB s t
    rw [hxFB s, hxFB t]
    unfold xFB
    field_simp [(he s).ne', (he t).ne']

open VWAPContract.Optimal MeasureTheory Set

lemma r9vwap_conditional_cost {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) (hM : M.Standing)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (hX : IsPolicy X) (hXi : Integrable (cost M X) M.P) :
    (M.P[cost M X | etaAlg M]) =ᵐ[M.P]
      fun ω => (∑ t, M.h (X (M.eta ω) t / M.eta ω t) * X (M.eta ω) t) + M.mu := by
  have hm := hM
  obtain ⟨hP, hT, heta, hepsm, hetapos, hepsi, hcond, hhm, _⟩ := hm
  haveI : IsProbabilityMeasure M.P := hP
  let I : Ω → ℝ := fun ω => ∑ t, M.h (X (M.eta ω) t / M.eta ω t) * X (M.eta ω) t
  let N : Ω → ℝ := fun ω => ∑ t, M.eps ω t * X (M.eta ω) t
  have hXt : ∀ t, Measurable (fun e => X e t) := fun t =>
    (measurable_pi_apply t).comp hX.1
  have hb : ∀ t ω, |X (M.eta ω) t| ≤ 1 := by
    intro t ω
    obtain ⟨h0, h1⟩ := hX.2 _ (hetapos ω)
    rw [abs_of_nonneg (h0 t), ← h1]
    exact Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ t)
  have hterm : ∀ t, Integrable (fun ω => M.eps ω t * X (M.eta ω) t) M.P := by
    intro t
    simpa only [mul_comm] using (vwap_noise M hM (fun e => X e t) (hXt t) 1 (hb t) t).2.1
  have hNi : Integrable N M.P := integrable_finsetSum _ fun t _ => hterm t
  have hcost : cost M X = I + N := by
    funext ω
    rw [vwap_cost_split]
    dsimp only [Pi.add_apply, I, N]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hIi : Integrable I M.P := by
    have hci := hXi.sub hNi
    rw [hcost] at hci
    simpa only [add_sub_cancel_right] using hci
  have hIm : StronglyMeasurable[etaAlg M] I := by
    have hXm : Measurable[etaAlg M] (fun ω => X (M.eta ω)) :=
      hX.1.comp (comap_measurable M.eta)
    have hem : Measurable[etaAlg M] M.eta := comap_measurable M.eta
    apply Measurable.stronglyMeasurable
    exact Finset.measurable_sum _ fun t _ =>
      (hhm.comp (((measurable_pi_apply t).comp hXm).div ((measurable_pi_apply t).comp hem))).mul
        ((measurable_pi_apply t).comp hXm)
  have hCI : M.P[I | etaAlg M] = I :=
    condExp_of_stronglyMeasurable heta.comap_le hIm hIi
  have hCS : M.P[N | etaAlg M] =ᵐ[M.P]
      fun ω => ∑ t, M.P[fun ω' => M.eps ω' t * X (M.eta ω') t | etaAlg M] ω := by
    simpa only [N, Finset.sum_fn] using
      (condExp_finsetSum (s := Finset.univ) (fun t _ => hterm t) (etaAlg M))
  have hCN : M.P[N | etaAlg M] =ᵐ[M.P] fun _ => M.mu :=
    hCS.trans (r9vwap_cond_noise_sum M heta hepsi hcond X hX.1
      (Filter.Eventually.of_forall fun ω => (hX.2 _ (hetapos ω)).2) hterm)
  have hCA := condExp_add hIi hNi (etaAlg M)
  rw [hcost]
  filter_upwards [hCA, hCN] with ω ha hn
  simpa only [Pi.add_apply, hCI, hn] using ha

open VWAPContract.Optimal MeasureTheory Set

lemma r9vwap_surplus {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) (hM : M.Standing)
    (Y : (Fin T → ℝ) → (Fin T → ℝ)) (hY : IsPolicy Y) :
    ∃ N : Ω → ℝ, Integrable N M.P ∧ (∫ ω, N ω ∂M.P) = 0 ∧
      (∀ ω, pay M tauVWAP Y ω - cost M Y ω ≤ N ω) ∧
      (∀ ω, pay M tauVWAP Y ω - cost M Y ω = N ω ↔
        Y (M.eta ω) = xFB (M.eta ω)) := by
  have hM' := hM
  obtain ⟨hP, hT, hη, hε, hηpos, hεi, hce, hhm, hhmono, hconv, hvolm, hvolpos, hvolV, hVanti,
    humono, hucon, hhint⟩ := hM'
  haveI : IsProbabilityMeasure M.P := hP
  haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hsched : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → ∀ ω,
      (∀ t, 0 ≤ X (M.eta ω) t) ∧ ∑ t, X (M.eta ω) t = 1 := fun X hX ω =>
    hX.2 _ (hηpos ω)
  have hYt : ∀ t, Measurable (fun e => Y e t) := fun t =>
    (measurable_pi_apply t).comp hY.1
  set G : Fin T → (Fin T → ℝ) → ℝ := fun t e =>
    M.vol (Y e t) (e t) / (∑ s, M.vol (Y e s) (e s)) - Y e t with hGdef
  have hGm : ∀ t, Measurable (G t) := by
    intro t
    have hv : ∀ s, Measurable (fun e : Fin T → ℝ => M.vol (Y e s) (e s)) := fun s =>
      hvolm.comp ((hYt s).prodMk (measurable_pi_apply s))
    exact ((hv t).div (Finset.measurable_sum _ fun s _ => hv s)).sub (hYt t)
  have hvpos : ∀ ω t, 0 < M.vol (Y (M.eta ω) t) (M.eta ω t) := fun ω t =>
    hvolpos _ _ ((hsched Y hY ω).1 t) (hηpos ω t)
  have hVs : ∀ ω, 0 < ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s) := fun ω =>
    Finset.sum_pos (fun s _ => hvpos ω s) Finset.univ_nonempty
  have hGb : ∀ t ω, |G t (M.eta ω)| ≤ 2 := by
    intro t ω
    obtain ⟨h0, h1⟩ := hsched Y hY ω
    have hy1 : Y (M.eta ω) t ≤ 1 := by
      rw [← h1]; exact Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ t)
    have hw0 : 0 ≤ M.vol (Y (M.eta ω) t) (M.eta ω t) / ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s) :=
      div_nonneg (hvpos ω t).le (hVs ω).le
    have hw1 : M.vol (Y (M.eta ω) t) (M.eta ω t) / ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s) ≤ 1 := by
      rw [div_le_one (hVs ω)]
      exact Finset.single_le_sum (fun s _ => (hvpos ω s).le) (Finset.mem_univ t)
    simp only [hGdef]
    rw [abs_le]; constructor <;> linarith [h0 t]
  have hN := fun t => vwap_noise M hM (G t) (hGm t) 2 (hGb t) t
  set N : Ω → ℝ := fun ω => ∑ t, G t (M.eta ω) * M.eps ω t with hNdef
  have hNi : Integrable N M.P := integrable_finsetSum _ fun t _ => (hN t).2.1
  have hNe : ∫ ω, N ω ∂M.P = 0 := by
    simp only [hNdef]
    rw [integral_finsetSum _ fun t _ => (hN t).2.1]
    simp_rw [fun t => (hN t).2.2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun t _ => (hN t).1]
    have : ∀ ω, ∑ t, G t (M.eta ω) = 0 := by
      intro ω
      simp only [hGdef]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self (hVs ω).ne',
        (hsched Y hY ω).2, sub_self]
    simp_rw [this]; simp
  -- pointwise: dealer surplus is at most the noise term
  have hDN : ∀ ω, pay M tauVWAP Y ω - cost M Y ω ≤ N ω := by
    intro ω
    obtain ⟨h0, h1⟩ := hsched Y hY ω
    have himp := vwap_impact M.h M.vol M.V hhmono hvolpos hvolV hVanti (M.eta ω)
      (Y (M.eta ω)) (hηpos ω) h0 h1
    have hVs' := hVs ω
    have hne := hVs'.ne'
    have hdecomp : pay M tauVWAP Y ω - cost M Y ω - N ω
        = (∑ t, M.vol (Y (M.eta ω) t) (M.eta ω t) * M.h (Y (M.eta ω) t / M.eta ω t))
          / ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s)
          - ∑ t, Y (M.eta ω) t * M.h (Y (M.eta ω) t / M.eta ω t) := by
      unfold pay tauVWAP mktVol cost price
      simp only [hNdef, hGdef]
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
      ring
    have : (∑ t, M.vol (Y (M.eta ω) t) (M.eta ω t) * M.h (Y (M.eta ω) t / M.eta ω t))
          / ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s)
        ≤ ∑ t, Y (M.eta ω) t * M.h (Y (M.eta ω) t / M.eta ω t) := by
      rw [div_le_iff₀ hVs', mul_comm]; exact himp
    linarith
  refine ⟨N, hNi, hNe, hDN, ?_⟩
  intro ω
  obtain ⟨h0, h1⟩ := hsched Y hY ω
  have hVs' := hVs ω
  have hne := hVs'.ne'
  have hdecomp : pay M tauVWAP Y ω - cost M Y ω - N ω
      = (∑ t, M.vol (Y (M.eta ω) t) (M.eta ω t) * M.h (Y (M.eta ω) t / M.eta ω t))
        / ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s)
        - ∑ t, Y (M.eta ω) t * M.h (Y (M.eta ω) t / M.eta ω t) := by
    unfold pay tauVWAP mktVol cost price
    simp only [hNdef, hGdef]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
    ring
  have hcov := r9vwap_cov_eq_schedule M.h M.vol M.V hhmono hvolpos hvolV hVanti T
    (Y (M.eta ω)) (M.eta ω) ⟨h0, h1⟩ (hηpos ω)
  rw [h1, one_mul] at hcov
  constructor
  · intro heq
    have hd0 : (∑ t, M.vol (Y (M.eta ω) t) (M.eta ω t) * M.h (Y (M.eta ω) t / M.eta ω t)) /
          ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s) =
        ∑ t, Y (M.eta ω) t * M.h (Y (M.eta ω) t / M.eta ω t) := by
      rw [heq, sub_self] at hdecomp
      exact sub_eq_zero.mp hdecomp.symm
    have hc := (div_eq_iff hne).1 hd0
    apply funext
    apply hcov.1
    simpa only [mul_comm] using hc
  · intro heq
    have hc := hcov.2 (fun t => congrFun heq t)
    have hc' : (∑ t, M.vol (Y (M.eta ω) t) (M.eta ω t) * M.h (Y (M.eta ω) t / M.eta ω t)) =
        (∑ t, Y (M.eta ω) t * M.h (Y (M.eta ω) t / M.eta ω t)) *
        ∑ s, M.vol (Y (M.eta ω) s) (M.eta ω s) := by
      simpa only [mul_comm] using hc
    have hd0 := (div_eq_iff hne).2 hc'
    rw [hd0, sub_self] at hdecomp
    exact sub_eq_zero.mp hdecomp

open VWAPContract.Optimal MeasureTheory Set

theorem solution {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) (hM : M.Standing) :
    ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X →
      Integrable (dealerUtil M tauVWAP X) M.P →
      dealerEU M tauVWAP X ≤ M.u 0 ∧
      (dealerEU M tauVWAP X = M.u 0 ↔
        (fun ω => X (M.eta ω)) =ᵐ[M.P] fun ω => xFB (M.eta ω)) := by
  have hM' := hM
  obtain ⟨hP, hT, heta, heps, hetapos, hepsi, hce, hhm, hhmono, hconv, hvolm, hvolpos,
    hvolV, hVanti, humono, hucon, hhint⟩ := hM'
  haveI : IsProbabilityMeasure M.P := hP
  intro X hX hXi
  obtain ⟨N, hNi, hNe, hDN, hEq⟩ := r9vwap_surplus M hM X hX
  obtain ⟨c, hc0, hc⟩ := vwap_supergrad hucon humono
  have hbound : ∀ ω, dealerUtil M tauVWAP X ω ≤ M.u 0 + c * N ω := by
    intro ω
    unfold dealerUtil
    exact (humono.monotone (hDN ω)).trans (hc (N ω))
  have hbi : Integrable (fun ω => M.u 0 + c * N ω) M.P :=
    (integrable_const _).add (hNi.const_mul c)
  have hbe : (∫ ω, (M.u 0 + c * N ω) ∂M.P) = M.u 0 := by
    rw [integral_add (integrable_const _) (hNi.const_mul c), integral_const_mul, hNe]
    simp
  have hle : dealerEU M tauVWAP X ≤ M.u 0 := by
    rw [← hbe]
    exact integral_mono hXi hbi hbound
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hi : (∫ ω, dealerUtil M tauVWAP X ω ∂M.P) =
        ∫ ω, (M.u 0 + c * N ω) ∂M.P := heq.trans hbe.symm
    have hae := (integral_eq_iff_of_ae_le hXi hbi (Filter.Eventually.of_forall hbound)).1 hi
    filter_upwards [hae] with ω ha
    have hdrev : N ω ≤ pay M tauVWAP X ω - cost M X ω := by
      apply humono.le_iff_le.1
      exact (hc (N ω)).trans_eq ha.symm
    exact (hEq ω).1 (le_antisymm (hDN ω) hdrev)
  · intro hxFB
    have hfull := (r9vwap_facts M hM).2.2.2.1
    have hutil : dealerUtil M tauVWAP X =ᵐ[M.P] fun _ => M.u 0 := by
      filter_upwards [hxFB] with ω hω
      have hp : price M X ω = price M xFB ω := by
        funext t
        simp only [price, hω]
      have hv : mktVol M X ω = mktVol M xFB ω := by
        funext t
        simp only [mktVol, hω]
      have hp' : pay M tauVWAP X ω = pay M tauVWAP xFB ω := by
        unfold pay
        rw [hp, hv]
      have hc' : cost M X ω = cost M xFB ω := by
        simp only [cost, hp, hω]
      simp only [dealerUtil, hp', hc', hfull ω, sub_self]
    unfold dealerEU
    rw [integral_congr_ae hutil]
    simp

