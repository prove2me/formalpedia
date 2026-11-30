-- Prove2me | solution 1 for MonoIncExtrap.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:26:40.314829+00:00
-- url     : https://prove2.me/submissions/6147d074-566a-478b-8433-ca32faaf399a

import Definitions.hex_64.hex_db.Def_MonoIncExtrap_Algorithm2
import Theorems.hex_a2.hex_e0.Thm_MonoIncExtrap_lemma_3
import Theorems.hex_28.hex_a6.Thm_MonoIncExtrap_lemma_5
import Theorems.hex_a3.hex_40.Thm_MonoIncExtrap_lemma_6
import Theorems.hex_c5.hex_e5.Thm_MonoIncExtrap_lemma_7
import Theorems.hex_6b.hex_c2.Thm_MonoIncExtrap_lemma_8
import Theorems.hex_ff.hex_43.Thm_MonoIncExtrap_lemma_9
import Theorems.hex_bf.hex_3a.Thm_MonoIncExtrap_lemma_10
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem rho_pos {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {z : E n}
    (h : Alg2.Standing B I z) (k : ℕ) : 0 < I.rho k :=
  mul_pos (by linarith [h.ρ0_ge]) (pow_pos (by linarith [h.ζ_gt]) _)

private theorem inner_gamma {n : ℕ} {I : Alg1.Input (E n)} {x γ N t}
    (hg : 0 < I.γ0) (hd : 0 < I.δ) (hx : Alg1.IsPrefix I x γ N t) :
    ∀ j ≤ t, 0 < γ j := by
  intro j
  induction j with
  | zero => simp [hx.γ_zero,hg]
  | succ j ih =>
    intro hj
    rw [hx.γ_succ j (by omega)]
    exact mul_pos (lt_min hg (mul_pos (inv_pos.mpr hd) (ih (by omega)))) (pow_pos hd _)

private theorem iterate_dom {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {z c s} (hz : Alg2.IsPrefix I z c s) :
    ∀ j ≤ s, z j ∈ dom B := by
  intro j hj
  cases j with
  | zero => simpa [hz.z_zero] using h.z0_mem
  | succ j =>
    obtain ⟨x,γ,N,t,⟨ht,hx,_⟩,hnext,_⟩ := hz.inner j (by omega)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hg := inner_gamma (I := I.inner j (z j)) h.γ0_pos h.δ_pos hx (i+1) le_rfl
    rw [hnext, hx.x_succ i (by omega)]
    exact ⟨_,h.resolvent _ hg _⟩

private theorem inner_standing {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {k : ℕ} {a w : E n} (ha : a ∈ dom B)
    (hw : IsResolventPoint (I.rho k) (sumOp I.F B) a w) : Alg1.Standing B (I.inner k a) w := by
  have hr := rho_pos h k
  have hi := inv_pos.mpr hr
  obtain ⟨bw,hbw,hew⟩ := hw
  refine ⟨mul_pos h.τ0_pos (pow_pos h.σ_pos _),h.γ0_pos,h.δ_pos,h.δ_lt_one,h.ν_pos,
    h.ν_le,h.η_nonneg,h.η_lt,ha,hi,?_,h.resolvent,?_⟩
  · refine ⟨h.assumption.maximal,h.assumption.dom_nonempty,?_,hi.le,?_,?_⟩
    · intro x hx y hy
      change 0 ≤ ⟪I.F x + _ - (I.F y + _), x-y⟫_ℝ
      rw [show I.F x + (I.rho k)⁻¹ • (x-a) - (I.F y + (I.rho k)⁻¹ • (y-a)) =
        (I.F x-I.F y) + (I.rho k)⁻¹ • (x-y) by module]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact add_nonneg (h.assumption.monotone _ hx _ hy) (mul_nonneg hi.le (sq_nonneg _))
    · rintro x hx y hy _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
      have hm := h.assumption.strong x hx y hy _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
      change _ ≤ ⟪(I.F x + (I.rho k)⁻¹ • (x-a) + b) - (I.F y + (I.rho k)⁻¹ • (y-a) + d),x-y⟫_ℝ
      rw [show _ - (I.F y + (I.rho k)⁻¹ • (y-a) + d) =
        ((I.F x + b) - (I.F y + d)) + (I.rho k)⁻¹ • (x-y) by module,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change (I.rho k)⁻¹ * _ ≤ _
      linarith
    · intro K hK hc
      obtain ⟨L,hL,hlip⟩ := h.assumption.locally_lipschitz K hK hc
      refine ⟨L+(I.rho k)⁻¹,add_pos hL hi,?_⟩
      intro x hx y hy
      change ‖I.F x + _ - (I.F y + _)‖ ≤ _
      rw [show I.F x + (I.rho k)⁻¹ • (x-a) - (I.F y + (I.rho k)⁻¹ • (y-a)) =
        (I.F x-I.F y) + (I.rho k)⁻¹ • (x-y) by module]
      grw [norm_add_le, hlip x hx y hy]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, add_mul]
  · refine ⟨bw,hbw,?_⟩
    change (0 : E n) = I.F w + (I.rho k)⁻¹ • (w-a) + bw
    change (I.rho k)⁻¹ • (a-w) = I.F w + bw at hew
    linear_combination (norm := module) hew

private theorem point_bounds {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v z w : E n}
    (h : Alg2.Standing B I v) {k : ℕ} (hw : IsResolventPoint (I.rho k) (sumOp I.F B) z w) :
    ‖w-v‖ ≤ ‖z-v‖ ∧ ‖z-w‖ ≤ ‖z-v‖ := by
  obtain ⟨b,hb,he⟩ := hw
  obtain ⟨d,hd,_⟩ := h.solution
  have hm := h.assumption.strong w ⟨b,hb⟩ v ⟨d,hd⟩ ((I.rho k)⁻¹ • (z-w)) ⟨b,hb,he⟩ 0 h.solution
  simp only [zero_mul, sub_zero, real_inner_smul_left] at hm
  have hi := nonneg_of_mul_nonneg_right hm (inv_pos.mpr (rho_pos h k))
  have he := norm_add_sq_real (z-w) (w-v)
  rw [sub_add_sub_cancel] at he
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    nlinarith [sq_nonneg ‖z-w‖, sq_nonneg ‖w-v‖]

private theorem global_radius {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {z c s} (hz : Alg2.IsPrefix I z c s) {k : ℕ} (hk : k ≤ s) :
    ‖z k-v‖ ≤ I.rbar v + I.Lam := by
  have hζ : 0 < I.ζ := by linarith [h.ζ_gt]
  have hr : I.ζ*I.σ < 1 := by have := (lt_div_iff₀ hζ).mp h.σ_lt; linarith
  have hp := mul_pos hζ h.σ_pos
  have hsum := geom_sum_mul (I.ζ*I.σ) k
  have hgeom : (∑ i ∈ Finset.range k, (I.ζ*I.σ)^i) ≤ 1/(1-I.σ*I.ζ) := by
    apply (le_div_iff₀ (by linarith)).2
    nlinarith only [hsum, (pow_pos hp k).le]
  have hb := (MonoIncExtrap.lemma_9 h hz).1 k hk
  rw [hz.z_zero] at hb
  apply hb.trans
  apply add_le_add_right
  simp only [Alg2.Input.rho, Alg2.Input.tau]
  simp_rw [show ∀ i : ℕ, I.ρ0 * I.ζ^i * (I.τ0 * I.σ^i) =
      I.ρ0*I.τ0*(I.ζ*I.σ)^i from fun i => by rw [mul_pow]; ring]
  rw [← Finset.mul_sum]
  change _ ≤ I.ρ0 * I.τ0 / (1-I.σ*I.ζ)
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left hgeom
  exact mul_nonneg (by linarith [h.ρ0_ge]) h.τ0_pos.le

open MonoIncExtrap.Alg1

private theorem step_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) :
    ∀ i ≤ k, 0 < γ i ∧ γ i ≤ I.γ0 := by
  intro i
  induction i with
  | zero => simp [hx.γ_zero, h.γ0_pos]
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    rw [hx.γ_succ i (by omega), Input.step]
    have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
    exact ⟨mul_pos hm (pow_pos h.δ_pos _),
      (mul_le_of_le_one_right hm.le (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)⟩

private theorem eta_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : I.η < 1 / 3 := by
  have hν := h.ν_le
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hη := (lt_div_iff₀ hp).mp h.η_lt
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]

private theorem prefix_le {n : ℕ} {I : Input (E n)} {x γ N k j}
    (h : IsPrefix I x γ N k) (hj : j ≤ k) : IsPrefix I x γ N j :=
  ⟨h.x_zero, h.x_one, h.γ_zero, fun i hi => h.least i (by omega),
    fun i hi => h.γ_succ i (by omega), fun i hi => h.x_succ i (by omega),
    fun i hi => h.no_stop i (by omega)⟩

private theorem all_mem {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N s} (hx : IsPrefix I x γ N s) :
    ∀ j ≤ s+1, x j ∈ setS B z (I.r0 z) I.ν := by
  let q := 1-2*I.ν^2
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [h.ν_le, mul_nonneg (sub_nonneg.mpr h.ν_le) (show 0 ≤ 1/2 + I.ν by linarith [h.ν_pos])]
  have hr := Real.sqrt_pos.2 hq
  have hsqrt := Real.sq_sqrt hq.le
  have hsmall : Real.sqrt q ≤ 1 := by nlinarith [show q ≤ 1 by dsimp [q]; nlinarith [sq_nonneg I.ν]]
  have hinit : I.x0 ∈ setS B z (I.r0 z) I.ν := by
    refine ⟨h.x0_mem, (le_div_iff₀ hr).2 ?_⟩
    exact mul_le_of_le_one_right (norm_nonneg _) hsmall
  intro j hj
  rcases j with _ | j
  · simpa [hx.x_zero] using hinit
  by_cases hz : j = 0
  · simpa [hz, hx.x_one] using hinit
  have hjs : j ≤ s := by omega
  have ht : 1 ≤ j := by omega
  have pre := prefix_le hx hjs
  obtain ⟨b,hb,_⟩ := (MonoIncExtrap.lemma_3 h pre ht).1
  have he : 0 < 1-I.η := by linarith [eta_bound h]
  have hθ : 1 ≤ theta I γ j := by
    apply Finset.one_le_prod
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have := (step_bounds h hx i (by omega)).1
    have := h.μ_pos
    exact le_add_of_nonneg_right (by positivity)
  have hd := MonoIncExtrap.lemma_5 h pre ht
  rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hq (by linarith : 0 < theta I γ j)), hx.x_zero] at hd
  refine ⟨⟨b,hb⟩, (le_div_iff₀ hr).2 ?_⟩
  change ‖x (j+1)-z‖ * Real.sqrt q ≤ ‖I.x0-z‖
  have h2 : (‖x (j+1)-z‖ * Real.sqrt q)^2 ≤ ‖I.x0-z‖^2 := by
    rw [mul_pow, hsqrt]
    change ‖x (j+1)-z‖^2 * (q*theta I γ j) ≤ _ at hd
    nlinarith only [hd,mul_nonneg (mul_nonneg (sq_nonneg ‖x (j+1)-z‖) hq.le) (sub_nonneg.mpr hθ)]
  nlinarith [norm_nonneg (I.x0-z), mul_nonneg (norm_nonneg (x (j+1)-z)) hr.le]

private theorem accepts_small {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N j} (hx : IsPrefix I x γ N j)
    {LS L : ℝ} (hv : ValidS B I z LS L)
    (hxp : x j ∈ setS B z (I.r0 z) I.ν) (hxc : x (j+1) ∈ setS B z (I.r0 z) I.ν)
    (m : ℕ) (hsmall : I.step (γ j) m * L ≤ xi I.ν I.η) :
    I.Accepts (x j) (x (j+1)) (γ j) m := by
  let g := I.step (γ j) m
  let y := I.trial (x j) (x (j+1)) (γ j) g
  have hp := (step_bounds h hx j le_rfl).1
  have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
  have hg : 0 < g := mul_pos hm (pow_pos h.δ_pos _)
  have hmax : g ≤ I.γ0 := (mul_le_of_le_one_right hm.le
    (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)
  have hy := MonoIncExtrap.lemma_6 h hx hv.1 hv.2.2.1 hxp hxc hg hmax
  have hc : x (j+1) ∈ setShat B z (I.r0 z) I.ν I.γ0 LS := by
    refine ⟨hxc.1,hxc.2.trans ?_⟩
    unfold setS setShat ballIn at *
    change I.r0 z / Real.sqrt (1-2*I.ν^2) ≤ (5+9*I.γ0*LS)*I.r0 z / (3*Real.sqrt (1-2*I.ν^2))
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hr : 0 ≤ I.r0 z := norm_nonneg _
    nlinarith [mul_nonneg hr (mul_nonneg h.γ0_pos.le hv.1.le)]
  have hf := hv.2.2.2 y hy _ hc
  change ‖I.F y-I.F (x (j+1)) - (I.η*g⁻¹) • (y-x (j+1))‖ ≤ _
  have hcoeff : L + I.η*g⁻¹ ≤ I.ν*(1-I.η)*g⁻¹ := by
    apply le_of_mul_le_mul_right (a := g) _ hg
    change g*L ≤ I.ν*(1-I.η)-I.η at hsmall
    field_simp
    linarith
  calc
    _ ≤ ‖I.F y-I.F (x (j+1))‖ + ‖(I.η*g⁻¹) • (y-x (j+1))‖ := norm_sub_le .. 
    _ ≤ L * ‖y-x (j+1)‖ + (I.η*g⁻¹) * ‖y-x (j+1)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.η_nonneg (inv_pos.mpr hg).le)]
      linarith
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private theorem step_floor {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) {x γ N t} (hx : IsPrefix I x γ N t) {L H : ℝ}
    (hv : ValidS B I v L H) :
    ∀ j ≤ t, minStep H I.δ (xi I.ν I.η) I.γ0 ≤ γ j := by
  let m := minStep H I.δ (xi I.ν I.η) I.γ0
  have hm : m ≤ I.γ0 := min_le_right .. 
  have mem := all_mem h hx
  intro j
  induction j with
  | zero => simp [hx.γ_zero, hm, ← show m = minStep H I.δ (xi I.ν I.η) I.γ0 from rfl]
  | succ j ih =>
    intro hj
    have hj' : j < t := by omega
    have hg := (step_bounds h hx j (by omega)).1
    rw [hx.γ_succ j hj']
    cases hn : N (j+1) with
    | zero =>
      simp only [Input.step, pow_zero, mul_one]
      apply le_min hm
      have hδ : 1 ≤ I.δ⁻¹ := (one_le_inv₀ h.δ_pos).2 h.δ_lt_one.le
      exact (ih (by omega)).trans (le_mul_of_one_le_left hg.le hδ)
    | succ l =>
      have bad : ¬ I.Accepts (x j) (x (j+1)) (γ j) l := by
        intro hpass
        have := (hx.least j hj').2 hpass
        omega
      have big : xi I.ν I.η < I.step (γ j) l * H := lt_of_not_ge fun hh =>
        bad (accepts_small h (prefix_le hx (by omega : j ≤ t)) hv (mem j (by omega)) (mem (j+1) (by omega)) l hh)
      have step : I.step (γ j) (l+1) = I.step (γ j) l * I.δ := by
        simp [Input.step,pow_succ,mul_assoc]
      rw [step]
      apply (min_le_left ..).trans
      have hvH := hv.2.1
      have hdiv := (div_lt_iff₀ hvH).2 (by linarith only [big] : xi I.ν I.η < I.step (γ j) l * H)
      calc H⁻¹ * I.δ * xi I.ν I.η = (xi I.ν I.η / H) * I.δ := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hdiv.le h.δ_pos.le

private theorem stop_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {w : E n}
    (h : Standing B I w) {x γ N t} (hx : IsPrefix I x γ N t) {j : ℕ} (hj : j+1 ≤ t)
    {L H d : ℝ} (hv : ValidS B I w L H) (hd : 0 ≤ d)
    (h0 : ‖x j - w‖ ≤ d) (h1 : ‖x (j+1) - w‖ ≤ d) (h2 : ‖x (j+2) - w‖ ≤ d) :
    γ (j+1) * ‖I.stopVec (x j) (x (j+1)) (x (j+2)) (γ j) (γ (j+1))‖ ≤
      (8+12*I.γ0*L) / 3 * d := by
  let g := γ (j+1)
  let p := γ j
  have gp := step_bounds h hx (j+1) hj
  have pp := step_bounds h hx j (by omega)
  have he : 0 < 1-I.η := by linarith [eta_bound h]
  let f := 1 + 2*I.μ*p/(1-I.η)
  have hf : 1 ≤ f := by
    dsimp [f]; have hp : 0 < p := pp.1
    have := h.μ_pos; exact le_add_of_nonneg_right (by positivity)
  have bf : g * I.beta p g = p/f := by
    dsimp [Input.beta,f]; have hg : g ≠ 0 := gp.1.ne'; field_simp
  have af : I.alpha p g = I.η/f := by
    unfold Input.alpha; rw [mul_assoc,bf]; have hp : p ≠ 0 := pp.1.ne'; field_simp
  have hα : 0 ≤ I.alpha p g := af ▸ div_nonneg h.η_nonneg (by linarith)
  have hβ : 0 ≤ g * I.beta p g := bf ▸ div_nonneg pp.1.le (by linarith)
  have hα' : I.alpha p g ≤ 1/3 := af ▸ (div_le_self h.η_nonneg hf).trans (eta_bound h).le
  have hβ' : g * I.beta p g ≤ I.γ0 := bf ▸ (div_le_self pp.1.le hf).trans pp.2
  have mem := all_mem h hx
  have dn : ‖x (j+2)-x (j+1)‖ ≤ 2*d := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (x (j+2)) w (x (j+1))
    rw [norm_sub_rev w (x (j+1))] at hh; linarith
  have dp : ‖x (j+1)-x j‖ ≤ 2*d := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (x (j+1)) w (x j)
    rw [norm_sub_rev w (x j)] at hh; linarith
  have f1 := (hv.2.2.1 _ (mem (j+2) (by omega)) _ (mem (j+1) (by omega))).trans (mul_le_mul_of_nonneg_left dn hv.1.le)
  have f0 := (hv.2.2.1 _ (mem (j+1) (by omega)) _ (mem j (by omega))).trans (mul_le_mul_of_nonneg_left dp hv.1.le)
  have eq : g • I.stopVec (x j) (x (j+1)) (x (j+2)) p g =
      (x (j+1)-x (j+2)) + I.alpha p g • (x (j+1)-x j) +
        g • (I.F (x (j+2))-I.F (x (j+1))) - (g*I.beta p g) • (I.F (x (j+1))-I.F (x j)) := by
    unfold Input.stopVec; have hg : g ≠ 0 := gp.1.ne'; match_scalars <;> field_simp <;> ring
  change g * ‖_‖ ≤ _
  rw [← abs_of_pos (show 0 < g from gp.1), ← Real.norm_eq_abs, ← norm_smul, eq]
  grw [norm_sub_le, norm_add_le, norm_add_le]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_pos (show 0 < g from gp.1)]
  rw [norm_sub_rev (x (j+1)) (x (j+2))]
  calc
    _ ≤ 2*d + (1/3)*(2*d) + I.γ0*(L*(2*d)) + I.γ0*(L*(2*d)) := by
      have hg' : g ≤ I.γ0 := gp.2
      have hγ := h.γ0_pos.le
      gcongr
    _ = _ := by ring

private theorem run_cost {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {w : E n}
    (h : Standing B I w) {x γ N t} (stop : Stops I x γ N t) {L H R : ℝ}
    (hv : ValidS B I w L H) (hR : 0 < R) (hr : I.r0 w ≤ R) :
    opCount N t ≤ 6 + 2 * ⌈2 * Real.log (R*(8+12*I.γ0*L) /
      (3*I.ε*Real.sqrt (1-2*I.ν^2)*minStep H I.δ (xi I.ν I.η) I.γ0)) /
      Real.log (1+2*I.μ/(1-I.η)*minStep H I.δ (xi I.ν I.η) I.γ0)⌉₊ + I.Mconst H := by
  obtain ⟨ht,hx,_⟩ := stop
  let m := minStep H I.δ (xi I.ν I.η) I.γ0
  let A := 1+2*I.μ/(1-I.η)*m
  let q := 1-2*I.ν^2
  let K := 8+12*I.γ0*L
  let d := 3*I.ε*m/K
  let P := R*K/(3*I.ε*Real.sqrt q*m)
  let e := ⌈2*Real.log P / Real.log A⌉₊
  change opCount N t ≤ 6+2*e+I.Mconst H
  have hξ : 0 < xi I.ν I.η := by
    have hh := (lt_div_iff₀ (by linarith [h.ν_pos] : 0 < 1+I.ν)).mp h.η_lt
    unfold xi; linarith
  have hm : 0 < m := lt_min (mul_pos (mul_pos (inv_pos.mpr hv.2.1) h.δ_pos) hξ) h.γ0_pos
  have he : 0 < 1-I.η := by linarith [eta_bound h]
  have hA : 1 < A := by dsimp [A]; have := h.μ_pos; exact lt_add_of_pos_right _ (by positivity)
  have hAp : 0 < A := by linarith
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [h.ν_le, mul_nonneg (sub_nonneg.mpr h.ν_le) (show 0 ≤ 1/2 + I.ν by linarith [h.ν_pos])]
  have hK : 0 < K := by dsimp [K]; have := h.γ0_pos; have := hv.1; positivity
  have hd : 0 < d := by dsimp [d]; have := h.ε_pos; positivity
  have hP : 0 < P := by dsimp [P]; have := h.ε_pos; positivity
  have hpow : P^2 ≤ A^e := by
    apply (Real.log_le_log_iff (pow_pos hP _) (pow_pos hAp _)).mp
    rw [Real.log_pow,Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos hA)).mp (Nat.le_ceil _)
  have scale : P*d*Real.sqrt q = R := by
    dsimp [P,d]; have := h.ε_pos; field_simp
  have square : R^2 ≤ d^2*q*A^e := by
    calc
      _ = P^2*d^2*q := by rw [← Real.sq_sqrt hq.le, ← mul_pow, ← mul_pow, scale]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg d) hq.le)]
  have htime : t ≤ e+3 := by
    by_contra! hlong
    have close (i : ℕ) (hlo : e+1 ≤ i) (hi : i ≤ t) : ‖x (i+1)-w‖ ≤ d := by
      have hfactor (j : ℕ) (hj : j ∈ Finset.Icc 1 (i-1)) : A ≤ 1+2*I.μ*γ j/(1-I.η) := by
        have bounds := Finset.mem_Icc.mp hj
        have fl := step_floor h hx hv j (by omega)
        change m ≤ γ j at fl
        dsimp [A]
        apply add_le_add_right
        calc
          _ ≤ (2*I.μ/(1-I.η))*γ j := mul_le_mul_of_nonneg_left fl (div_nonneg (mul_nonneg (by norm_num) h.μ_pos.le) he.le)
          _ = _ := by ring
      have hθ : A^e ≤ theta I γ i := by
        calc
          _ ≤ A^(i-1) := pow_le_pow_right₀ hA.le (by omega)
          _ = ∏ _j ∈ Finset.Icc 1 (i-1), A := by simp
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => hAp.le) hfactor
      have posθ := (pow_pos hAp e).trans_le hθ
      have hh := MonoIncExtrap.lemma_5 h (prefix_le hx hi) (by omega : 1 ≤ i)
      rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hq posθ), hx.x_zero] at hh
      change ‖x (i+1)-w‖^2*(q*theta I γ i) ≤ (I.r0 w)^2 at hh
      have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
      change (I.r0 w)^2 ≤ R^2 at hr2
      have hb : ‖x (i+1)-w‖^2*(q*A^e) ≤ d^2*(q*A^e) := by
        linarith only [hh,hr2,square,mul_le_mul_of_nonneg_left hθ (mul_nonneg (sq_nonneg ‖x (i+1)-w‖) hq.le)]
      exact le_of_sq_le_sq (le_of_mul_le_mul_right hb (mul_pos hq (pow_pos hAp e))) hd.le
    have bound := stop_bound h hx (j := e+2) (by omega) hv hd.le
      (close (e+1) (by omega) (by omega)) (close (e+2) (by omega) (by omega))
      (close (e+3) (by omega) (by omega))
    have limit : K/3*d = m*I.ε := by dsimp [d]; field_simp
    change _ ≤ K/3*d at bound
    rw [limit] at bound
    have hstep := step_floor h hx hv (e+3) (by omega)
    change m ≤ γ (e+3) at hstep
    have passed := le_of_mul_le_mul_left (bound.trans (mul_le_mul_of_nonneg_right hstep h.ε_pos.le))
      (step_bounds h hx (e+3) (by omega)).1
    exact hx.no_stop (e+2) (by omega) passed
  have mem := all_mem h hx
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have ns : 1 ≤ j → ¬StoppedAt I x γ j := by
    intro hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simpa [StoppedAt] using hx.no_stop i (by omega)
  obtain ⟨v,hv',hb⟩ := MonoIncExtrap.lemma_7 h (prefix_le hx (Nat.le_succ j)) ns
    (mem j (by omega)) (mem (j+1) (by omega)) hv
  have heq := (hx.least j (by omega)).2 hv'.1
  simp only [opCount,Finset.sum_add_distrib,Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.add_one_sub_one, Nat.cast_id]
  omega

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg2.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg2.Standing B I xstar)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℕ → ℕ} {s : ℕ}
    (hz : Alg2.IsPrefix I z c s) {k : ℕ} (hk : k < s)
    {LQ LQhat : ℝ} (hv : Alg2.ValidQ B I xstar LQ LQhat) :
    c k ≤ I.MbarK (I.rbar xstar) LQ LQhat k := by
  obtain ⟨⟨w,hw⟩,_⟩ := MonoIncExtrap.lemma_8 hI hz hk
  let J := I.inner k (z k)
  have hs : Standing B J w := inner_standing hI (iterate_dom hI hz k hk.le) hw
  obtain ⟨_,_,hL,hH⟩ := MonoIncExtrap.lemma_10 hI hz hk hw hv
  have valid : ValidS B J w LQ LQhat := ⟨hv.1,hv.2.1,hL,hH⟩
  have hzR := global_radius hI hz hk.le
  have hr := (point_bounds hI hw).2.trans hzR
  have hzeta : 0 < I.ζ := by linarith [hI.ζ_gt]
  have hden : 0 < 1-I.σ*I.ζ := by linarith [(lt_div_iff₀ hzeta).mp hI.σ_lt]
  have hR : 0 < I.rbar xstar + I.Lam := add_pos_of_nonneg_of_pos (norm_nonneg _)
    (div_pos (mul_pos (by linarith [hI.ρ0_ge]) hI.τ0_pos) hden)
  obtain ⟨x,γ,N,t,hstop,_,hc⟩ := hz.inner k hk
  rw [hc]
  have bound := run_cost (I := J) hs hstop valid hR hr
  convert bound using 1
  unfold Alg2.Input.MbarK
  dsimp only [J,Alg2.Input.inner,Alg2.Input.minQ,Input.Mconst]
  rw [show 2/(I.rho k*(1-I.η)) = 2*(I.rho k)⁻¹/(1-I.η) by rw [div_mul_eq_div_div, div_eq_mul_inv 2 (I.rho k)]]
