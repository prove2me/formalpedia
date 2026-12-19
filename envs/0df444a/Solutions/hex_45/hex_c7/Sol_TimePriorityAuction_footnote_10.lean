-- Prove2me | solution 1 for TimePriorityAuction.footnote_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:13.704705+00:00
-- url     : https://prove2.me/submissions/da77596b-1a62-496d-a11d-159b5ae16aa4

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff

set_option autoImplicit false

open TimePriorityAuction Set Filter Topology

private noncomputable def Lpay (V t a w : ℝ) (C : ℝ → ℝ) (x : ℝ) :=
  V * (x / (x+a) * Real.exp (-(t*w))) - C x

private noncomputable def Wpay (V t a : ℝ) (C : ℝ → ℝ) (x : ℝ) :=
  V * (1 - a / (x+a) * Real.exp (-(t*x))) - C x

private def Opt (n V t : ℝ) (C : ℝ → ℝ) (l w : ℝ) :=
  0 ≤ l ∧ 0 ≤ w ∧
  (∀ x : ℝ, 0 ≤ x → Lpay V t (w + (n-1)*l) w C x ≤ Lpay V t (w + (n-1)*l) w C l) ∧
  (∀ x : ℝ, 0 ≤ x → Wpay V t (n*l) C x ≤ Wpay V t (n*l) C w)

private def Stationary (n V t : ℝ) (D : ℝ → ℝ) (l w : ℝ) :=
  let K := w + n*l
  let B := V * Real.exp (-(t*w)) / K^2
  0 < l ∧ 0 < w ∧ D l = B * (K-l) ∧ D w = B * (n*l*(1+t*K))

private lemma corners {n V t l w : ℝ} {C : ℝ → ℝ} (hV : 0 < V)
    (hc : ContinuousWithinAt C (Ici 0) 0) (hm : StrictMonoOn C (Ici 0))
    (o : Opt n V t C l w) : 0 < l := by
  rcases o.1.eq_or_lt with e|e
  · subst l
    rcases o.2.1.eq_or_lt with e|e
    · subst w
      have ht : Tendsto C (𝓝[>] 0) (𝓝 (C 0)) := hc.mono Ioi_subset_Ici_self
      obtain ⟨x,hx,hcost⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
        (ht.eventually (gt_mem_nhds (show C 0 < V + C 0 by linarith)))).exists
      change 0 < x at hx
      have := o.2.2.1 x hx.le
      simp [Lpay,hx.ne'] at this
      linarith
    · have hx := half_pos e
      have := o.2.2.2 (w/2) hx.le
      simp [Wpay] at this
      linarith [hm hx.le e.le (half_lt_self e)]
  · exact e

private lemma stationary {n V t l w : ℝ} {C D : ℝ → ℝ} (hn : 2 ≤ n) (hV : 0 < V)
    (ht : 0 ≤ t) (hd : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt C (D x) (Ici 0) x)
    (hm : StrictMonoOn C (Ici 0)) (hD : MonotoneOn D (Ici 0))
    (o : Opt n V t C l w) : Stationary n V t D l w := by
  have hl := corners hV (hd 0 le_rfl).continuousWithinAt hm o
  obtain ⟨_,hw,lo,wo⟩ := o
  let K := w + n*l
  let a := w + (n-1)*l
  let B := V * Real.exp (-(t*w)) / K^2
  have hn0 : 0 < n := by linarith
  have hK : 0 < K := by unfold K; positivity
  have hB : 0 < B := by unfold B; positivity
  have leq : D l = B * (K-l) := by
    have he : l+a = K := by unfold a K; ring
    have hm : IsLocalMax (Lpay V t a w C) l := by
      filter_upwards [Ici_mem_nhds hl] with x hx using lo x hx
    have d := hasDerivAt_id' l
    have h := hm.hasDerivAt_eq_zero ((((d.div (d.add_const a) (show l+a ≠ 0 by rw [he]; exact hK.ne')).mul_const
      (Real.exp (-(t*w)))).const_mul V).sub ((hd l hl.le).hasDerivAt (Ici_mem_nhds hl)))
    rw [he, sub_eq_zero] at h
    rw [← h]
    unfold B
    ring
  have wd : HasDerivWithinAt (Wpay V t (n*l) C) (B * (n*l*(1+t*K)) - D w) (Ici 0) w := by
    have d := hasDerivAt_id' w
    apply (((((hasDerivAt_const w (n*l)).div (d.add_const (n*l)) hK.ne').mul
      ((d.const_mul t).neg.exp)).const_sub 1).const_mul V).hasDerivWithinAt.sub (hd w hw)
      |>.congr_deriv
    simp only [Pi.div_apply,Pi.neg_apply]
    unfold B K
    field_simp
    ring
  have hp : 0 < w := by
    rcases hw.eq_or_lt with e|e
    · have hm : IsLocalMaxOn (Wpay V t (n*l) C) (Ici 0) w := by
        filter_upwards [self_mem_nhdsWithin] with y hy using wo y hy
      have hc : (1 : ℝ) ∈ posTangentConeAt (Ici 0) w :=
        mem_posTangentConeAt_of_segment_subset ((convex_Ici (0 : ℝ)).segment_subset hw
          (mem_Ici.mpr (by linarith)))
      have h := hm.hasFDerivWithinAt_nonpos wd.hasFDerivWithinAt hc
      have hw' : B * (n*l*(1+t*K)) ≤ D w := by simpa [sub_nonpos] using h
      have hh := hw'.trans (hD hw hl.le (by linarith))
      rw [leq] at hh
      have hle := le_of_mul_le_mul_left hh hB
      have hk : K = n*l := by unfold K; linarith
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hn0.le hl.le) ht) hK.le]
    · exact e
  have hm : IsLocalMax (Wpay V t (n*l) C) w := by
    filter_upwards [Ici_mem_nhds hp] with x hx using wo x hx
  exact ⟨hl,hp,leq,(sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    (wd.hasDerivAt (Ici_mem_nhds hp)))).symm⟩

private lemma optimal {n V t l w : ℝ} {C D : ℝ → ℝ} (hn : 2 ≤ n) (hV : 0 < V)
    (ht : 0 ≤ t) (hc : ∀ x y : ℝ, 0 < x → 0 ≤ y → D x * (y-x) ≤ C y - C x)
    (s : Stationary n V t D l w) : Opt n V t C l w := by
  obtain ⟨hl,hw,leq,weq⟩ := s
  let K := w + n*l
  let E := Real.exp (-(t*w))
  have hn0 : 0 < n := by linarith
  have hK : 0 < K := by unfold K; positivity
  have hE : 0 < E := Real.exp_pos _
  refine ⟨hl.le,hw.le,fun y hy => ?_,fun y hy => ?_⟩
  · let a := w + (n-1)*l
    have ha : 0 < a := add_pos hw (mul_pos (by linarith) hl)
    have hA : l + a = K := by unfold a K; ring
    have hd : 0 < y+a := by positivity
    have e : V * (l / K * E) + D l * (y-l) - V * (y/(y+a)*E) =
        V * E * a * (y-l)^2 / (K^2 * (y+a)) := by
      rw [leq]
      change V * (l / K * E) + V * E / K^2 * (K-l) * (y-l) - _ = _
      field_simp
      rw [← hA]
      ring
    change V * (y/(y+a)*E) - C y ≤ V * (l/(l+a)*E) - C l
    rw [hA]
    have hp : 0 ≤ V * E * a * (y-l)^2 / (K^2 * (y+a)) := by positivity
    linarith only [e,hp,hc l y hl hy]
  · have hd : 0 < y+n*l := by positivity
    have he : E * (1 - t*(y-w)) ≤ Real.exp (-(t*y)) := by
      rw [show -(t*y) = -(t*w) + (-(t*(y-w))) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t*(y-w)))]) hE.le
    have hb : E/K - E/K^2*(1+t*K)*(y-w) ≤ Real.exp (-(t*y))/(y+n*l) := by
      rw [le_div_iff₀ hd]
      apply le_trans _ he
      rw [show y+n*l = K+(y-w) by unfold K; ring]
      field_simp
      nlinarith only [mul_nonneg (show 0 ≤ 1+t*K by positivity) (sq_nonneg (y-w))]
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ V*(n*l) by positivity)
    have hh := hc w y hw hy
    rw [weq] at hh
    change V * E / K^2 * (n*l*(1+t*K)) * (y-w) ≤ _ at hh
    change V * (1 - n*l/(y+n*l)*Real.exp (-(t*y))) - C y ≤ V * (1 - n*l/K*E) - C w
    simp only [div_eq_mul_inv] at hm hh ⊢
    linarith only [hm,hh]

private lemma change_sum {n : ℕ} (i : Fin n) (x k : ℝ) :
    (∑ j : Fin n, if j = i then x else k) = n * k + (x-k) := by
  have e (j : Fin n) : (if j = i then x else k) = k + (if j = i then x-k else 0) := by
    split <;> ring
  simp_rw [e]
  simp [Finset.sum_add_distrib]

private lemma linearOpt {n : ℕ} (hn : 2 ≤ n) {V c lam T l w : ℝ} (hv : 0 < V) (hc : 0 < c)
    (ht : 0 ≤ lam*T) : IsTSNE 1 n V c lam T l w ↔
      Stationary n V (lam*T) (fun _ => c) l w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let C := fun x => c*x
  let p := tsProfile 1 n l w
  have dl (j : Fin n) (x : ℝ) : mwPayoff 1 n V c lam T (.inr j)
      (Function.update p (.inr j) x) = Lpay V (lam*T) (w + ((n:ℝ)-1)*l) w C x := by
    simp [mwPayoff, p, tsProfile, Function.update_apply, change_sum,Lpay,C]
    ring_nf
    simp
  have dw (j : Fin 1) (x : ℝ) (hl : 0 < l) : mwPayoff 1 n V c lam T (.inl j)
      (Function.update p (.inl j) x) = Wpay V (lam*T) (n*l) C x := by
    fin_cases j
    simp [mwPayoff, p, tsProfile,Function.update_apply,Wpay,C]
    by_cases h : x = 0
    · subst x
      have h : 0 < (n:ℝ)*l := mul_pos (by linarith) hl
      simp [h.ne']
    · simp [h]
  have ol (j : Fin n) : mwPayoff 1 n V c lam T (.inr j) p =
      Lpay V (lam*T) (w + ((n:ℝ)-1)*l) w C l := by
    have := dl j (p (.inr j))
    rw [Function.update_eq_self] at this
    exact this
  have ow (j : Fin 1) (hl : 0 < l) : mwPayoff 1 n V c lam T (.inl j) p =
      Wpay V (lam*T) (n*l) C w := by
    have := dw j (p (.inl j)) hl
    rw [Function.update_eq_self] at this
    exact this
  constructor
  · intro h
    have hl : 0 ≤ l := h.1 (.inr ⟨0,by omega⟩)
    have hw : 0 ≤ w := h.1 (.inl 0)
    have lo : ∀ x, 0 ≤ x → Lpay V (lam*T) (w + ((n:ℝ)-1)*l) w C x ≤
        Lpay V (lam*T) (w + ((n:ℝ)-1)*l) w C l := by
      intro x hx
      let j : Fin n := ⟨0,by omega⟩
      rw [← dl j, ← ol j]; exact h.2 _ x hx
    have lp : 0 < l := by
      rcases hl.eq_or_lt with e|e
      · subst l
        rcases hw.eq_or_lt with e|e
        · subst w
          have hy : 0 < V / (2*c) := by positivity
          have hh := lo _ hy.le
          simp [Lpay,C,hy.ne'] at hh
          field_simp at hh
          linarith
        · have hh := h.2 (.inl 0) (w/2) (half_pos e).le
          simp [mwPayoff,tsProfile,Function.update_apply,e.ne',(half_pos e).ne'] at hh
          nlinarith
      · exact e
    apply stationary (C := C) hn' hv ht (fun x _ => by
      simpa [C] using ((hasDerivAt_id' x).const_mul c).hasDerivWithinAt (s := Ici 0))
      (fun _ _ _ _ h => mul_lt_mul_of_pos_left h hc) (fun _ _ _ _ _ => le_rfl)
    refine ⟨lp.le,hw,lo,fun x hx => ?_⟩
    rw [← dw 0 x lp,← ow 0 lp]; exact h.2 _ x hx
  · intro s
    have o := optimal (C := C) hn' hv ht (fun x y _ _ => le_of_eq (by unfold C; ring)) s
    refine ⟨?_,?_⟩
    · rintro (i|i)
      · exact o.2.1
      · exact o.1
    · rintro (j|j) x hx
      · change mwPayoff _ _ _ _ _ _ _ (Function.update p _ _) ≤ mwPayoff _ _ _ _ _ _ _ p
        rw [dw j x s.1,ow j s.1]
        exact o.2.2.2 x hx
      · change mwPayoff _ _ _ _ _ _ _ (Function.update p _ _) ≤ mwPayoff _ _ _ _ _ _ _ p
        rw [dl,ol]
        exact o.2.2.1 x hx

private noncomputable def den (n z : ℝ) := n+1+n*z
private noncomputable def share (n z : ℝ) := 1-n / den n z
private noncomputable def scale (n V c z : ℝ) :=
  V/c * Real.exp (-(z * share n z)) * (1-1/den n z)

private lemma denGt {n z : ℝ} (hn : 2 ≤ n) (hz : 0 ≤ z) : 1 < den n z := by
  unfold den; nlinarith

private lemma scalePos {n V c z : ℝ} (hn : 2 ≤ n) (hv : 0 < V) (hc : 0 < c) (hz : 0 ≤ z) :
    0 < scale n V c z := by
  have h := denGt hn hz
  exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by linarith)).mpr h))

private lemma scaleProps {n V c : ℝ} (hn : 2 ≤ n) (hv : 0 < V) (hc : 0 < c) :
    ContinuousOn (scale n V c) (Ici 0) ∧ StrictAntiOn (scale n V c) (Ici 0) := by
  let s := fun z => 1 - 1 / den n z
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt (scale n V c)
      (V/c * Real.exp (-(z * share n z)) *
        (n/(den n z)^2 - (share n z + z*(n^2/(den n z)^2))*s z)) z := by
    have hp : 0 < den n z := zero_lt_one.trans (denGt hn hz)
    have dd : HasDerivAt (den n) n z := by
      exact (((hasDerivAt_id' z).const_mul n).const_add (n+1)).congr_deriv (mul_one n)
    have ds (a : ℝ) : HasDerivAt (fun x => 1-a/den n x) (a*n / den n z ^ 2) z := by
      apply (((hasDerivAt_const z a).div dd hp.ne').const_sub 1).congr_deriv
      ring
    have dp : HasDerivAt (share n) (n^2 / den n z ^ 2) z := (ds n).congr_deriv (by ring)
    have dq : HasDerivAt s (n / den n z ^ 2) z := (ds 1).congr_deriv (by ring)
    apply ((((hasDerivAt_id' z).mul dp).neg.exp.const_mul (V/c)).mul dq).congr_deriv
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
  have hcont : ContinuousOn (scale n V c) (Ici 0) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  refine ⟨hcont,strictAntiOn_of_deriv_neg (convex_Ici _) hcont ?_⟩
  intro z hz
  rw [interior_Ici] at hz
  change 0 < z at hz
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < den n z := zero_lt_one.trans (denGt hn hz.le)
  have h1 : n+1 < den n z := by unfold den; exact lt_add_of_pos_right _ (by positivity)
  have hs : 0 < s z := sub_pos.mpr ((div_lt_one hd0).mpr (denGt hn hz.le))
  rw [(hd z hz.le).deriv]
  apply mul_neg_of_pos_of_neg (by positivity)
  apply sub_neg.mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (show 0 ≤ z * (n^2 / den n z ^ 2) by positivity)) hs.le)
  unfold share s
  field_simp
  nlinarith [mul_lt_mul_of_pos_right (show n < den n z - 1 by linarith)
    (show 0 < den n z - n by linarith)]

private lemma solveScale {n V c : ℝ} (hn : 2 ≤ n) (hv : 0 < V) (hc : 0 < c)
    {t : ℝ} (ht : 0 ≤ t) : ∃ K : ℝ, 0 < K ∧ K = scale n V c (t*K) := by
  obtain ⟨hc',ha⟩ := scaleProps hn hv hc
  let A := scale n V c 0
  have hp : 0 < A := scalePos hn hv hc le_rfl
  have hq : ContinuousOn (fun x => scale n V c (t*x)) (Icc 0 A) :=
    hc'.comp (by fun_prop : ContinuousOn (fun x => t*x) (Icc 0 A))
      (fun x hx => mul_nonneg ht hx.1)
  obtain ⟨x,hx,he⟩ := (isPreconnected_Icc : IsPreconnected (Icc 0 A)).intermediate_value₂
    (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) continuousOn_id hq
    (by simpa [A] using hp.le) (ha.antitoneOn (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (mul_nonneg ht hp.le)) (mul_nonneg ht hp.le))
  exact ⟨x,lt_of_lt_of_eq (scalePos hn hv hc (mul_nonneg ht hx.1)) he.symm,he⟩

private lemma scaleSystem {n V c t K l w : ℝ} (hn : 2 ≤ n) (hv : 0 < V) (hc : 0 < c)
    (ht : 0 ≤ t) (e : K = w + n*l) :
    Stationary n V t (fun _ => c) l w ↔
      0 < K ∧ l = K / den n (t*K) ∧ K = scale n V c (t*K) := by
  let D := den n (t*K)
  let E := Real.exp (-(t*w))
  have hp : 0 < n := by linarith
  have trans (hk : 0 < K) (hl : l = K / D) :
      c = V * E / K^2 * (K-l) ↔ K = scale n V c (t*K) := by
    have hd : 0 < D := zero_lt_one.trans (denGt hn (mul_nonneg ht hk.le))
    have hw : t*K * share n (t*K) = t*w := by
      change t*K * (1-n/D) = _
      rw [show w = K-n*l by linarith,hl]
      ring
    unfold scale
    rw [hw,hl]
    change c = V * E / K^2 * (K-K/D) ↔ K = V/c * E * (1-1/D)
    field_simp
  unfold Stationary
  dsimp only
  rw [← e]
  constructor
  · rintro ⟨hl,hw,el,ew⟩
    have hk : 0 < K := by rw [e]; positivity
    have hd : 0 < D := zero_lt_one.trans (denGt hn (mul_nonneg ht hk.le))
    have he := mul_left_cancel₀ (by positivity : V * Real.exp (-(t*w)) / K^2 ≠ 0)
      (el.symm.trans ew)
    have h : l = K / D := (eq_div_iff hd.ne').mpr (by unfold D den; linarith)
    exact ⟨hk,h,(trans hk h).mp el⟩
  · rintro ⟨hk,hl,he⟩
    have hd : n < D := by unfold D den; nlinarith [mul_nonneg hp.le (mul_nonneg ht hk.le)]
    have hd0 := hp.trans hd
    change l = K / D at hl
    have h := (trans hk hl).mpr he
    have h1 := (eq_div_iff hd0.ne').mp hl
    have hl0 : 0 < l := by rw [hl]; positivity
    have hw0 : 0 < w := by nlinarith
    refine ⟨hl0,hw0,h,?_⟩
    rw [show n*l*(1+t*K) = K-l by unfold D den at h1; linarith]
    exact h

set_option maxHeartbeats 900000 in
theorem solution (nl : ℕ) (hnl : 2 ≤ nl) (V C lam : ℝ) (hV : 0 < V) (hC : 0 < C)
    (hlam : 0 < lam) :
    ∃ kl kw : ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ T →
        0 < kl T ∧ 0 < kw T ∧
        ∀ a b : ℝ, IsTSNE 1 nl V C lam T a b ↔ (a = kl T ∧ b = kw T)) ∧
      StrictAntiOn (fun T => kw T + (nl : ℝ) * kl T) (Set.Ici 0) ∧
      StrictMonoOn (fun T => V - ((1 + nl : ℕ) : ℝ) * mwLoserValue 1 nl V C lam T (kl T) (kw T))
        (Set.Ici 0) := by
  have hn : (2 : ℝ) ≤ nl := by exact_mod_cast hnl
  let n := (nl : ℝ)
  have hn0 : 0 < n := by unfold n; linarith
  have hex : ∀ T : ℝ, ∃ a : ℝ, 0 ≤ T → 0 < a ∧ a = scale n V C (lam*T*a) := by
    intro T
    by_cases hT : 0 ≤ T
    · obtain ⟨a,h⟩ := solveScale hn hV hC (mul_nonneg hlam.le hT)
      exact ⟨a,fun _ => h⟩
    · exact ⟨0,fun h => (hT h).elim⟩
  choose K hk using hex
  let z := fun T => lam*T*K T
  let D := fun T => den n (z T)
  let l := fun T => K T / D T
  let w := fun T => K T - n*l T
  have ke (T : ℝ) : K T = w T + n*l T := by unfold w; ring
  have hz (T : ℝ) (h : 0 ≤ T) : 0 ≤ z T := mul_nonneg (mul_nonneg hlam.le h) (hk T h).1.le
  have hd (T : ℝ) (h : 0 ≤ T) : 1 < D T := denGt hn (hz T h)
  have ha := (scaleProps hn hV hC).2
  have eqs (T : ℝ) (hT : 0 ≤ T) : Stationary n V (lam*T) (fun _ => C) (l T) (w T) :=
    (scaleSystem hn hV hC (mul_nonneg hlam.le hT) (ke T)).mpr
      ⟨(hk T hT).1,rfl,(hk T hT).2⟩
  have mz : StrictMonoOn z (Ici 0) := by
    intro T hT U hU htu
    by_contra! h
    have hle : K T ≤ K U := (hk T hT).2.trans_le
      ((ha.antitoneOn (hz U hU) (hz T hT) h).trans_eq (hk U hU).2.symm)
    exact (not_lt_of_ge h) (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (mul_lt_mul_of_pos_left htu hlam) hle (mul_nonneg hlam.le hT) (hk U hU).1)
  have mk : StrictAntiOn K (Ici 0) := by
    intro T hT U hU htu
    exact (hk U hU).2.trans_lt ((ha (hz T hT) (hz U hU) (mz hT hU htu)).trans_eq (hk T hT).2.symm)
  refine ⟨l,w,?_,?_,?_⟩
  · intro T hT
    have ht := mul_nonneg hlam.le hT
    refine ⟨(eqs T hT).1,(eqs T hT).2.1,fun a b => ?_⟩
    rw [linearOpt hnl hV hC ht]
    constructor
    · intro s
      obtain ⟨hp,hl,he⟩ := (scaleSystem hn hV hC ht (K := b+n*a) rfl).mp s
      have hke : b + n*a = K T := by
        rcases lt_trichotomy (b+n*a) (K T) with h|h|h
        · have hu := ha.antitoneOn (mul_nonneg ht hp.le) (hz T hT)
            (mul_le_mul_of_nonneg_left h.le ht)
          exact absurd ((hk T hT).2.trans_le (hu.trans_eq he.symm)) (not_le.mpr h)
        · exact h
        · have hu := ha.antitoneOn (hz T hT) (mul_nonneg ht hp.le)
            (mul_le_mul_of_nonneg_left h.le ht)
          exact absurd (he.trans_le (hu.trans_eq (hk T hT).2.symm)) (not_le.mpr h)
      rw [hke] at hl
      change a = l T at hl
      exact ⟨hl,by unfold w; rw [← hl]; linarith⟩
    · rintro ⟨rfl,rfl⟩
      exact eqs T hT
  · intro T hT U hU htu
    exact (ke U).symm.trans_lt ((mk hT hU htu).trans_eq (ke T))
  · have val (T : ℝ) (h : 0 ≤ T) : mwLoserValue 1 nl V C lam T (l T) (w T) =
        C * K T / (D T * (D T-1)) := by
      have hc := (eqs T h).2.2.1
      rw [← ke] at hc
      simp only [mwLoserValue,Nat.cast_one,one_mul]
      change V * (l T / (w T + n*l T) * _) - C*l T = _
      dsimp only at hc
      rw [← ke,hc]
      have hp := (hk T h).1
      have hd0 := zero_lt_one.trans (hd T h)
      have hd1 := sub_pos.mpr (hd T h)
      change V * (K T / D T / K T * _) - _ * (K T / D T) = _
      generalize Real.exp (-(lam*T*w T)) = E
      unfold l
      field_simp
      ring
    intro T hT U hU htu
    dsimp only
    rw [val T hT,val U hU]
    have hm : D T < D U := add_lt_add_right (mul_lt_mul_of_pos_left (mz hT hU htu) hn0) _
    have hd0 := zero_lt_one.trans (hd T hT)
    have hd1 := sub_pos.mpr (hd T hT)
    apply sub_lt_sub_left
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact (div_le_div_of_nonneg_left (mul_pos hC (hk U hU).1).le (mul_pos hd0 hd1)
      (mul_le_mul hm.le (sub_le_sub_right hm.le _) hd1.le (hd0.trans hm).le)).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (mk hT hU htu) hC) (mul_pos hd0 hd1))
