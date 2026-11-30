-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:56.144258+00:00
-- url     : https://prove2.me/submissions/fb8305a1-4da4-4c4d-b643-e19145483be5

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZG_L18

open Real Set Filter Topology

lemma nonneg_of_deriv (f f' : ℝ → ℝ) (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < x → 0 ≤ f' x) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ f v := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hpos x (by simpa [interior_Ici] using hx))
  have := hmono (show (0:ℝ) ∈ Ici (0:ℝ) from self_mem_Ici) (show v ∈ Ici (0:ℝ) from hv) hv
  rwa [h0] at this

lemma n_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ v * cosh v - sinh v := by
  refine nonneg_of_deriv (fun v => v * cosh v - sinh v) (fun v => v * sinh v) (by simp)
    (fun v => ?_) (fun v hv => (mul_pos hv (sinh_pos_iff.2 hv)).le) hv
  exact (((hasDerivAt_id v).mul (hasDerivAt_cosh v)).sub (hasDerivAt_sinh v)).congr_deriv
    (by simp)

lemma m_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ sinh v - (v - v ^ 3 / 3) * cosh v := by
  refine nonneg_of_deriv (fun v => sinh v - (v - v ^ 3 / 3) * cosh v)
    (fun v => v * (v * cosh v - sinh v) + v ^ 3 * sinh v / 3) (by simp)
    (fun v => ?_) (fun v hv => ?_) hv
  · have h3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - v ^ 2) v := by
      have := (hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 3)
      exact this.congr_deriv (by simp)
    exact ((hasDerivAt_sinh v).sub (h3.mul (hasDerivAt_cosh v))).congr_deriv (by ring)
  · have := n_nonneg hv.le
    have hs := sinh_pos_iff.2 hv
    positivity

lemma c_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ cosh v - 1 - v ^ 2 / 2 := by
  refine nonneg_of_deriv (fun v => cosh v - 1 - v ^ 2 / 2) (fun v => sinh v - v) (by simp)
    (fun v => ?_) (fun v hv => (sub_pos.2 (self_lt_sinh_iff.2 hv)).le) hv
  have := ((hasDerivAt_cosh v).sub_const 1).sub ((hasDerivAt_pow 2 v).div_const 2)
  exact this.congr_deriv (by simp)

lemma s_ge {v : ℝ} (hv : 0 ≤ v) : 0 ≤ sinh v - v - v ^ 3 / 6 := by
  refine nonneg_of_deriv (fun v => sinh v - v - v ^ 3 / 6) (fun v => cosh v - 1 - v ^ 2 / 2)
    (by simp) (fun v => ?_) (fun v hv => c_nonneg hv.le) hv
  have := ((hasDerivAt_sinh v).sub (hasDerivAt_id v)).sub ((hasDerivAt_pow 3 v).div_const 6)
  exact this.congr_deriv (by simp; ring)

lemma G_nonneg {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v * sinh v + sinh v ^ 2 * cosh v - 2 * v ^ 2 * cosh v := by
  have hb := m_nonneg hv
  have hd := s_ge hv
  have hC := cosh_pos v
  have h1 : v * ((v - v ^ 3 / 3) * cosh v) ≤ v * sinh v :=
    mul_le_mul_of_nonneg_left (by linarith) hv
  have h2 : (v + v ^ 3 / 6) ^ 2 ≤ sinh v ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : (v + v ^ 3 / 6) ^ 2 * cosh v ≤ sinh v ^ 2 * cosh v :=
    mul_le_mul_of_nonneg_right h2 hC.le
  have h4 : 0 ≤ cosh v * v ^ 6 := mul_nonneg hC.le (pow_nonneg hv 6)
  nlinarith

/-- `f(u) = (u + sinh u)(cosh u - 1) - u² sinh u ≥ 0`. -/
lemma f_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (u + sinh u) * (cosh u - 1) - u ^ 2 * sinh u := by
  set v := u / 2 with hvdef
  have hu2 : u = 2 * v := by rw [hvdef]; ring
  have hv : 0 ≤ v := by rw [hvdef]; linarith
  have hG := G_nonneg hv
  have hS : 0 ≤ sinh v := sinh_nonneg_iff.2 hv
  have key : (u + sinh u) * (cosh u - 1) - u ^ 2 * sinh u =
      4 * sinh v * (v * sinh v + sinh v ^ 2 * cosh v - 2 * v ^ 2 * cosh v) := by
    rw [hu2, sinh_two_mul, cosh_two_mul, cosh_sq]; ring
  rw [key]; positivity


noncomputable def kfun (u : ℝ) : ℝ := (sinh u - u) / (u * (cosh u - 1))

lemma kfun_anti : AntitoneOn kfun (Ioi 0) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt kfun
      (((cosh u - 1) * (u * (cosh u - 1)) - (sinh u - u) * ((cosh u - 1) + u * sinh u)) /
        (u * (cosh u - 1)) ^ 2) u := by
    intro u hu
    have hc : 0 < cosh u - 1 := sub_pos.2 (one_lt_cosh.2 hu.ne')
    have hN : HasDerivAt (fun u => sinh u - u) (cosh u - 1) u :=
      (hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hD : HasDerivAt (fun u => u * (cosh u - 1)) ((cosh u - 1) + u * sinh u) u :=
      ((hasDerivAt_id u).mul ((hasDerivAt_cosh u).sub_const 1)).congr_deriv (by simp)
    exact hN.div hD (mul_pos hu hc).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro u hu
    rw [(hd u hu).deriv]
    have hf := f_nonneg (le_of_lt hu)
    have hnum : ((cosh u - 1) * (u * (cosh u - 1)) - (sinh u - u) * ((cosh u - 1) + u * sinh u))
        = -((u + sinh u) * (cosh u - 1) - u ^ 2 * sinh u) := by
      linear_combination u * cosh_sq u
    rw [hnum]
    exact div_nonpos_iff.2 (Or.inr ⟨by linarith, by positivity⟩)

lemma kfun_pos {u : ℝ} (hu : 0 < u) : 0 < kfun u := by
  have hc : 0 < cosh u - 1 := sub_pos.2 (one_lt_cosh.2 hu.ne')
  exact div_pos (sub_pos.2 (self_lt_sinh_iff.2 hu)) (mul_pos hu hc)

noncomputable def psi0 (u : ℝ) : ℝ := u * cosh (u / 2) / sinh (u / 2)

lemma psi0_hasDeriv {u : ℝ} (hu : 0 < u) : HasDerivAt psi0 (u * kfun u) u := by
  have hS : 0 < sinh (u / 2) := sinh_pos_iff.2 (by linarith)
  have hc : HasDerivAt (fun u : ℝ => cosh (u / 2)) (sinh (u / 2) * (1 / 2)) u :=
    ((hasDerivAt_id u).div_const 2).cosh.congr_deriv (by simp)
  have hs : HasDerivAt (fun u : ℝ => sinh (u / 2)) (cosh (u / 2) * (1 / 2)) u :=
    ((hasDerivAt_id u).div_const 2).sinh.congr_deriv (by simp)
  have h : HasDerivAt psi0 (((1 * cosh (u / 2) + u * (sinh (u / 2) * (1 / 2))) * sinh (u / 2)
      - u * cosh (u / 2) * (cosh (u / 2) * (1 / 2))) / sinh (u / 2) ^ 2) u :=
    ((hasDerivAt_id' u).mul hc).div hs hS.ne'
  refine h.congr_deriv ?_
  have hc1 : 0 < cosh u - 1 := sub_pos.2 (one_lt_cosh.2 hu.ne')
  have e1 : sinh u = 2 * sinh (u / 2) * cosh (u / 2) := by
    rw [← sinh_two_mul]; congr 1; ring
  have e2 : cosh u - 1 = 2 * sinh (u / 2) ^ 2 := by
    rw [show u = 2 * (u / 2) by ring, cosh_two_mul, cosh_sq]; ring_nf
  have hC := cosh_sq (u / 2)
  unfold kfun
  rw [e1, e2]
  field_simp
  linear_combination (-u) * hC

noncomputable def phiT (t : ℝ) : ℝ := if t = 0 then 2 else psi0 (√t)

lemma phiT_hasDeriv {t : ℝ} (ht : 0 < t) : HasDerivAt phiT (kfun (√t) / 2) t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h := (psi0_hasDeriv hs).comp t (Real.hasDerivAt_sqrt ht.ne')
  have heq : phiT =ᶠ[𝓝 t] (psi0 ∘ fun t => √t) := by
    filter_upwards [eventually_ne_nhds ht.ne'] with s hs
    simp [phiT, hs]
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp

lemma psi0_tendsto : Tendsto psi0 (𝓝[>] 0) (𝓝 2) := by
  have hs : HasDerivAt (fun u : ℝ => sinh (u / 2)) (cosh (0 / 2) * (1 / 2)) 0 :=
    ((hasDerivAt_id (0:ℝ)).div_const 2).sinh
  have h1 := hs.tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add, zero_div, sinh_zero, sub_zero, cosh_zero] at h1
  have h2 : Tendsto (fun u : ℝ => cosh (u / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun u : ℝ => cosh (u / 2)) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h3 := h2.div h1 (by norm_num)
  have h4 : (1:ℝ) / (1 * (1 / 2)) = 2 := by norm_num
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (u:ℝ) ≠ 0 := ne_of_gt hu
  have hS : sinh (u / 2) ≠ 0 := (sinh_pos_iff.2 (by simp at hu; linarith)).ne'
  simp only [Pi.div_apply, psi0]
  field_simp

lemma phiT_contOn : ContinuousOn phiT (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ t from ht) with h | h
  · subst h
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have hsq : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
      have := (Real.continuous_sqrt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto_nhdsWithin
        (t := Ioi 0) (fun s hs => Real.sqrt_pos.2 hs)
      simpa using this
    have := psi0_tendsto.comp hsq
    have h0 : phiT 0 = 2 := by simp [phiT]
    rw [ContinuousWithinAt, h0]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [phiT, (ne_of_gt (show (0:ℝ) < s from hs))]
  · exact (phiT_hasDeriv h).continuousAt.continuousWithinAt

lemma phiT_concave : ConcaveOn ℝ (Ici 0) phiT := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) phiT_contOn ?_ ?_
  · rw [interior_Ici]; exact fun t ht => (phiT_hasDeriv ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(phiT_hasDeriv hs).deriv, (phiT_hasDeriv ht).deriv]
    have := kfun_anti (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt hst)
    linarith

lemma phiT_strictMono : StrictMonoOn phiT (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) phiT_contOn ?_
  rw [interior_Ici]
  intro t ht
  rw [(phiT_hasDeriv ht).deriv]
  have := kfun_pos (Real.sqrt_pos.2 ht)
  linarith


open ZCDPtoGDP.Sharp

lemma psi0_pos {u : ℝ} (hu : 0 < u) : 0 < psi0 u := by
  have hS : 0 < sinh (u / 2) := sinh_pos_iff.2 (by linarith)
  unfold psi0; exact div_pos (mul_pos hu (cosh_pos _)) hS

lemma phiT_sq {u : ℝ} (hu : 0 < u) : phiT (u ^ 2) = psi0 u := by
  simp [phiT, hu.ne', Real.sqrt_sq hu.le]

lemma phiT_pos {t : ℝ} (ht : 0 ≤ t) : 0 < phiT t := by
  rcases eq_or_lt_of_le ht with h | h
  · subst h; simp [phiT]
  · simp only [phiT, h.ne', if_false]; exact psi0_pos (Real.sqrt_pos.2 h)

lemma wFun_eq {u : ℝ} (hu : 0 ≤ u) : wFun u = 1 / √(phiT (u ^ 2)) := by
  rcases eq_or_lt_of_le hu with h | h
  · subst h; simp [wFun, phiT]
  · have hS : 0 < sinh (u / 2) := sinh_pos_iff.2 (by linarith)
    rw [phiT_sq h, one_div, ← Real.sqrt_inv]
    simp only [wFun, h.ne', if_false]
    congr 1
    unfold psi0
    rw [tanh_eq_sinh_div_cosh]
    have := cosh_pos (u / 2)
    field_simp

lemma hFun_hasDeriv (u : ℝ) : HasDerivAt hFun (tanh (u / 2) / 2) u := by
  show HasDerivAt (fun s => Real.log (Real.cosh (s / 2))) _ u
  have h := ((hasDerivAt_id' u).div_const 2).cosh.log (cosh_pos _).ne'
  exact h.congr_deriv (by rw [tanh_eq_sinh_div_cosh]; ring)

lemma exp_key {s : ℝ} (hs : 0 ≤ s) : 2 * s * exp s ≤ exp s ^ 2 - 1 := by
  have h1 : s ≤ sinh s := self_le_sinh_iff.2 hs
  rw [Real.sinh_eq] at h1
  have h2 : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos s).le
  nlinarith

lemma logmean {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (Real.log q - Real.log p) / (q - p) ≤ 1 / (√p * √q) := by
  have hq : 0 < q := hp.trans hpq
  have ha : 0 < √p := Real.sqrt_pos.2 hp
  have hb : 0 < √q := Real.sqrt_pos.2 hq
  have hab : √p < √q := Real.sqrt_lt_sqrt hp.le hpq
  have hlog : Real.log q - Real.log p = 2 * (Real.log √q - Real.log √p) := by
    rw [Real.log_sqrt hp.le, Real.log_sqrt hq.le]; ring
  have hqp : q - p = √q ^ 2 - √p ^ 2 := by
    rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  have hs : 0 ≤ Real.log √q - Real.log √p := sub_nonneg.2 (Real.log_le_log ha hab.le)
  have hbexp : √q = √p * exp (Real.log √q - Real.log √p) := by
    rw [exp_sub, exp_log ha, exp_log hb]; field_simp
  have k := exp_key hs
  rw [div_le_div_iff₀ (by linarith) (mul_pos ha hb), hlog, hqp]
  set s := Real.log √q - Real.log √p
  set a := √p
  rw [hbexp]
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg a)]

lemma chordLog_hasDeriv (p q X Y u : ℝ) (hqp : q - p ≠ 0) (hYX : Y - X ≠ 0)
    (hne : p + (q - p) * (u ^ 2 - X) / (Y - X) ≠ 0) :
    HasDerivAt (fun u => (Y - X) / (q - p) * Real.log (p + (q - p) * (u ^ 2 - X) / (Y - X)))
      (2 * u / (p + (q - p) * (u ^ 2 - X) / (Y - X))) u := by
  have h1 : HasDerivAt (fun u => p + (q - p) * (u ^ 2 - X) / (Y - X))
      ((q - p) * (2 * u) / (Y - X)) u := by
    have := ((((hasDerivAt_pow 2 u).sub_const X).const_mul (q - p)).div_const (Y - X)).const_add p
    exact this.congr_deriv (by simp)
  have h2 := (h1.log hne).const_mul ((Y - X) / (q - p))
  refine h2.congr_deriv ?_
  field_simp

lemma main_ineq {a y : ℝ} (ha : 0 ≤ a) (hay : a < y) :
    4 * (hFun y - hFun a) ≤ (y ^ 2 - a ^ 2) * wFun a * wFun y := by
  have hy : 0 < y := lt_of_le_of_lt ha hay
  set X := a ^ 2 with hXd
  set Y := y ^ 2 with hYd
  have hX0 : 0 ≤ X := sq_nonneg a
  have hXY : X < Y := pow_lt_pow_left₀ hay ha two_ne_zero
  have hXm : X ∈ Ici (0:ℝ) := hX0
  have hYm : Y ∈ Ici (0:ℝ) := (hX0.trans hXY.le)
  set p := phiT X with hpd
  set q := phiT Y with hqd
  have hp : 0 < p := phiT_pos hX0
  have hpq : p < q := phiT_strictMono hXm hYm hXY
  have hqp : q - p ≠ 0 := by linarith
  have hYX : Y - X ≠ 0 := by linarith
  -- the chord
  have hlpos : ∀ u, a ≤ u → u ≤ y → p ≤ p + (q - p) * (u ^ 2 - X) / (Y - X) := by
    intro u hu1 hu2
    have : X ≤ u ^ 2 := pow_le_pow_left₀ ha hu1 2
    have : 0 ≤ (q - p) * (u ^ 2 - X) / (Y - X) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hchord : ∀ u, a ≤ u → u ≤ y →
      p + (q - p) * (u ^ 2 - X) / (Y - X) ≤ phiT (u ^ 2) := by
    intro u hu1 hu2
    have hXu : X ≤ u ^ 2 := pow_le_pow_left₀ ha hu1 2
    have huY : u ^ 2 ≤ Y := pow_le_pow_left₀ (ha.trans hu1) hu2 2
    set θ := (u ^ 2 - X) / (Y - X) with hθd
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hc := phiT_concave.2 hXm hYm (by linarith : (0:ℝ) ≤ 1 - θ) hθ0 (by ring)
    simp only [smul_eq_mul] at hc
    have hθe : (1 - θ) * X + θ * Y = u ^ 2 := by
      rw [hθd]; field_simp; ring
    rw [hθe] at hc
    have hle : p + (q - p) * (u ^ 2 - X) / (Y - X) = (1 - θ) * p + θ * q := by
      rw [hθd]; field_simp; ring
    rw [hle]; exact hc
  -- derivative comparison
  set D := fun u => (Y - X) / (q - p) * Real.log (p + (q - p) * (u ^ 2 - X) / (Y - X))
    - 4 * hFun u with hDd
  have hDd' : ∀ u, a ≤ u → u ≤ y → HasDerivAt D
      (2 * u / (p + (q - p) * (u ^ 2 - X) / (Y - X)) - 4 * (tanh (u / 2) / 2)) u := by
    intro u hu1 hu2
    have hne : p + (q - p) * (u ^ 2 - X) / (Y - X) ≠ 0 := by
      have := hlpos u hu1 hu2; linarith
    exact (chordLog_hasDeriv p q X Y u hqp hYX hne).sub ((hFun_hasDeriv u).const_mul 4)
  have hmono : MonotoneOn D (Icc a y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a y)
      (f' := fun u => 2 * u / (p + (q - p) * (u ^ 2 - X) / (Y - X)) - 4 * (tanh (u / 2) / 2)) ?_ ?_ ?_
    · intro u hu; exact (hDd' u hu.1 hu.2).continuousAt.continuousWithinAt
    · rw [interior_Icc]; intro u hu
      exact (hDd' u hu.1.le hu.2.le).hasDerivWithinAt
    · rw [interior_Icc]; intro u hu
      have hu0 : 0 < u := lt_of_le_of_lt ha hu.1
      have hl := hchord u hu.1.le hu.2.le
      have hlp := hlpos u hu.1.le hu.2.le
      rw [phiT_sq hu0] at hl
      have htan : 4 * (tanh (u / 2) / 2) = 2 * u / psi0 u := by
        have hS : 0 < sinh (u / 2) := sinh_pos_iff.2 (by linarith)
        have := cosh_pos (u / 2)
        unfold psi0; rw [tanh_eq_sinh_div_cosh]; field_simp; norm_num
      rw [htan, sub_nonneg]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) hl
  have hDay := hmono (left_mem_Icc.2 hay.le) (right_mem_Icc.2 hay.le) hay.le
  have hla : p + (q - p) * (a ^ 2 - X) / (Y - X) = p := by rw [hXd]; ring
  have hly : p + (q - p) * (y ^ 2 - X) / (Y - X) = q := by rw [← hYd]; field_simp; ring
  simp only [hDd, hla, hly] at hDay
  have hlm := logmean hp hpq
  have hw : wFun a * wFun y = 1 / (√p * √q) := by
    rw [wFun_eq ha, wFun_eq hy.le, ← hXd, ← hYd, ← hpd, ← hqd]; field_simp
  have hYX0 : 0 < Y - X := by linarith
  calc 4 * (hFun y - hFun a) ≤ (Y - X) / (q - p) * (Real.log q - Real.log p) := by linarith
    _ = (Y - X) * ((Real.log q - Real.log p) / (q - p)) := by ring
    _ ≤ (Y - X) * (1 / (√p * √q)) := mul_le_mul_of_nonneg_left hlm hYX0.le
    _ = (y ^ 2 - a ^ 2) * wFun a * wFun y := by rw [mul_assoc, hw]

lemma hFun_abs (x : ℝ) : hFun x = hFun |x| := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]; simp [hFun, neg_div, cosh_neg]

lemma wFun_abs (x : ℝ) : wFun x = wFun |x| := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]
    by_cases hx : x = 0
    · subst hx; simp
    · have : -x ≠ 0 := neg_ne_zero.2 hx
      simp only [wFun, hx, this, if_false]
      rw [neg_div, tanh_neg, neg_div_neg_eq]

end ZG_L18

open ZCDPtoGDP.Sharp in
theorem solution (x y : ℝ) (hxy : |x| < y) :
    4 * (hFun y - hFun x) ≤ (y ^ 2 - x ^ 2) * wFun x * wFun y := by
  rw [ZG_L18.hFun_abs x, ZG_L18.wFun_abs x, ← sq_abs x]
  exact ZG_L18.main_ineq (abs_nonneg x) hxy
