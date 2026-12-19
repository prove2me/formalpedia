-- Prove2me | solution 1 for TimePriorityAuction.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:14.953522+00:00
-- url     : https://prove2.me/submissions/6321d031-d592-4e62-b516-8583c58db3f9

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_7b.hex_af.Def_TimePriorityAuction_IsSymSPNE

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

private noncomputable def R (n t l w : ℝ) :=
  n * (l / (w+(n-1)*l)) * (1+t*(w+n*l))

private lemma ratioRoot {D : ℝ → ℝ} {n t : ℝ} (hn : 2 ≤ n) (ht : 0 < t)
    (hp : ∀ x, 0 < x → 0 < D x) (hm : MonotoneOn D (Ici 0)) (hc : ContinuousOn D (Ici 0)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioi 0) ∧ MonotoneOn f (Ioi 0) ∧
      ∀ w, 0 < w → 0 < f w ∧ f w < w ∧ ∀ l, 0 < l → (D l * R n t l w = D w ↔ l = f w) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  let H := fun l w => D l * R n t l w
  have inc (w : ℝ) (hw : 0 < w) : StrictMonoOn (fun l => H l w) (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    have hr : R n t x w < R n t y w := by
      have h1 : x / (w+(n-1)*x) < y / (w+(n-1)*y) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : 1+t*(w+n*x) ≤ 1+t*(w+n*y) := by gcongr
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (mul_lt_mul_of_pos_left h1 hn0) h2
        (by positivity) (by positivity)
    exact (mul_lt_mul_of_pos_left hr (hp x hx)).trans_le (mul_le_mul_of_nonneg_right
      (hm hx.le hy.le hxy.le) (by unfold R; positivity))
  have dec (l : ℝ) (hl : 0 < l) : AntitoneOn (H l) (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    have e (w : ℝ) (hw : 0 < w) : R n t l w = n*l*(t+(1+t*l)/(w+(n-1)*l)) := by
      unfold R
      field_simp
      ring
    unfold H
    rw [e x hx,e y hy]
    have := hp l hl
    gcongr
  have ex : ∀ w : ℝ, ∃ l, 0 < w → 0 < l ∧ l < w ∧ H l w = D w := by
    intro w
    by_cases hw : 0 < w
    · have hlo : H 0 w < D w := by simpa [H,R] using hp w hw
      have hhi : D w < H w w := by
        have e : R n t w w = 1+t*(w+n*w) := by
          unfold R
          rw [show w+(n-1)*w = n*w by ring]
          field_simp
        unfold H
        rw [e]
        exact lt_mul_of_one_lt_right (hp w hw) (lt_add_of_pos_right _ (by positivity))
      have hh : ContinuousOn (fun l => H l w) (Icc 0 w) := by
        intro l hl
        have h := hl.1
        exact ((hc l h).mono Icc_subset_Ici_self).mul (by unfold R; fun_prop (disch := positivity))
      obtain ⟨l,hl,he⟩ := intermediate_value_Icc hw.le hh (show D w ∈ Icc _ _ from ⟨hlo.le,hhi.le⟩)
      exact ⟨l,fun _ => ⟨hl.1.lt_of_ne (by intro eq; subst l; exact hlo.ne he),
        hl.2.lt_of_ne (by intro eq; subst l; exact hhi.ne he.symm),he⟩⟩
    · exact ⟨0,fun h => (hw h).elim⟩
  choose f hf using ex
  have hct (w l : ℝ) (hw : 0 < w) (hl : 0 < l) : ContinuousAt (H l) w := by
    unfold H R
    fun_prop (disch := positivity)
  refine ⟨f,?_,?_,?_⟩
  · intro w hw
    change 0 < w at hw
    have hfw := hf w hw
    have hd := (hc w hw.le).continuousAt (Ici_mem_nhds hw)
    apply tendsto_order.mpr
    constructor
    · intro a ha
      by_cases ha0 : 0 < a
      · have h : H a w < D w := ((inc w hw ha0 hfw.1 ha)).trans_eq hfw.2.2
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (Tendsto.eventually_lt (hct w a hw ha0).tendsto hd.tendsto h)] with y hy hlt
        by_contra! hbad
        exact (not_le.mpr hlt) ((hf y hy).2.2.symm.trans_le
          ((inc y hy).monotoneOn (hf y hy).1 ha0 hbad))
      · filter_upwards [self_mem_nhdsWithin] with y hy using (le_of_not_gt ha0).trans_lt (hf y hy).1
    · intro a ha
      have ha0 := hfw.1.trans ha
      have h : D w < H a w := hfw.2.2.symm.trans_lt (inc w hw hfw.1 ha0 ha)
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (Tendsto.eventually_lt hd.tendsto (hct w a hw ha0).tendsto h)] with y hy hlt
      by_contra! hbad
      exact (not_le.mpr hlt) (((inc y hy).monotoneOn ha0 (hf y hy).1 hbad).trans_eq (hf y hy).2.2)
  · intro x hx y hy hxy
    by_contra! hbad
    exact (not_lt_of_ge (hm (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy))
      ((hf y hy).2.2.symm.trans_lt (((dec (f y) (hf y hy).1 hx hy hxy).trans_lt
        (inc x hx (hf y hy).1 (hf x hx).1 hbad)).trans_eq (hf x hx).2.2))
  · intro w hw
    exact ⟨(hf w hw).1,(hf w hw).2.1,fun l hl => ⟨fun h =>
      (inc w hw).injOn hl (hf w hw).1 (h.trans (hf w hw).2.2.symm),
      fun h => h.symm ▸ (hf w hw).2.2⟩⟩


private lemma rising {k K l L : ℝ} (hl : 0 < l) (h : 2*l < k) (h' : 2*L < K)
    (hk : k ≤ K) (hL : l ≤ L) : k^2 / (k-l) ≤ K^2 / (K-L) := by
  have a : 0 < k-l := by linarith
  have b : 0 < K-L := by linarith
  rw [div_le_div_iff₀ a b]
  have hp : 0 ≤ k*K - l*(k+K) := by nlinarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) hp, mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hL)]

set_option maxHeartbeats 900000 in
private lemma stationaryRoot {D : ℝ → ℝ} {n V t : ℝ} (hn : 2 ≤ n) (hv : 0 < V) (ht : 0 < t)
    (hp : ∀ x, 0 < x → 0 < D x) (hm : MonotoneOn D (Ici 0)) (hc : ContinuousOn D (Ici 0)) :
    (∃! p : ℝ × ℝ, Stationary n V t D p.1 p.2) ∧
    ∀ l w : ℝ, Stationary n V t D l w → l < w := by
  obtain ⟨f,hf,mf,pf⟩ := ratioRoot hn ht hp hm hc
  let K := fun w => w+n*f w
  let Q := fun w => D (f w) * (K w ^ 2 / (K w-f w))
  let P := fun w => V * Real.exp (-(t*w))
  have hn0 : 0 < n := by linarith
  have lk (w : ℝ) (hw : 0 < w) : 2*f w < K w := by
    unfold K; nlinarith [(pf w hw).1]
  have pk (w : ℝ) (hw : 0 < w) : 0 < K w - f w := by linarith [lk w hw,(pf w hw).1]
  have k0 (w : ℝ) (hw : 0 < w) : 0 < K w := by linarith [pk w hw,(pf w hw).1]
  have qmono : MonotoneOn Q (Ioi 0) := by
    intro x hx y hy h
    have hxy := mf hx hy h
    have h1 := (pf x hx).1
    have h2 := (pf y hy).1
    exact mul_le_mul (hm h1.le h2.le hxy) (rising h1 (lk x hx) (lk y hy)
      (add_le_add h (mul_le_mul_of_nonneg_left hxy hn0.le)) hxy)
      (div_nonneg (sq_nonneg _) (pk x hx).le) (hp _ h2).le
  have panti : StrictAnti P := fun _ _ h => mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h ht))) hv
  have qcont : ContinuousOn Q (Ioi 0) := by
    have ck : ContinuousOn K (Ioi 0) := continuousOn_id.add (continuousOn_const.mul hf)
    exact (hc.comp hf (fun x hx => (pf x hx).1.le)).mul
      ((ck.pow 2).div (ck.sub hf) (fun x hx => (pk x hx).ne'))
  have eqv (l w : ℝ) : Stationary n V t D l w ↔ 0 < w ∧ l = f w ∧ Q w = P w := by
    have er (hl : 0 < l) (hw : 0 < w) :
        (w+n*l-l) * R n t l w = n*l*(1+t*(w+n*l)) := by
      have h : 0 < n-1 := by linarith
      unfold R
      rw [show w+n*l-l = w+(n-1)*l by ring]
      field_simp
    have eq (hw : 0 < w) : Q w = P w ↔ D (f w) = P w / K w ^ 2 * (K w-f w) := by
      have := pk w hw
      have := k0 w hw
      unfold Q
      field_simp
    constructor
    · rintro ⟨hl,hw,el,ew⟩
      have e : l = f w := by
        apply ((pf w hw).2.2 l hl).mp
        rw [el,ew,mul_assoc,er hl hw]
      subst l
      exact ⟨hw,rfl,(eq hw).mpr el⟩
    · rintro ⟨hw,rfl,h⟩
      have hl := (pf w hw).1
      have e := (eq hw).mp h
      refine ⟨hl,hw,e,?_⟩
      rw [← ((pf w hw).2.2 _ hl).mpr rfl,e,mul_assoc,er hl hw]
  have ex : ∃ x : ℝ, 0 < x ∧ Q x = P x := by
    have hd1 := hp 1 one_pos
    have he : ∀ᶠ x in 𝓝 (0 : ℝ), D 1*(2*((n+1)*x)) < P x := by
      have hP : Continuous P := by unfold P; fun_prop
      exact Tendsto.eventually_lt (by fun_prop : ContinuousAt (fun x => D 1*(2*((n+1)*x))) 0).tendsto
        (hP.continuousAt.tendsto) (by simpa [P] using hv)
    obtain ⟨x,hx,hx1,hx2⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num) :
        ∀ᶠ x in 𝓝 (0:ℝ), x < 1)).and (eventually_nhdsWithin_of_eventually_nhds he))).exists
    change 0 < x at hx
    have lo : Q x ≤ P x := by
      have h1 := (pf x hx).1
      have h2 := (pf x hx).2.1
      apply le_trans _ hx2.le
      refine mul_le_mul (hm h1.le (mem_Ici.mpr zero_le_one) (by linarith)) ?_
        (div_nonneg (sq_nonneg _) (pk x hx).le) hd1.le
      apply le_trans (b := 2*K x)
      · rw [div_le_iff₀ (pk x hx)]
        nlinarith [mul_nonneg (k0 x hx).le (sub_nonneg.mpr (lk x hx).le)]
      · unfold K; nlinarith
    have hf1 := (pf 1 one_pos).1
    have hD1 := hp _ hf1
    let y := 1 + V / D (f 1)
    have h1 : 1 < y := lt_add_of_pos_right _ (by positivity)
    have hy : 0 < y := one_pos.trans h1
    have high : P y ≤ Q y := calc
      P y ≤ P 0 := panti.antitone hy.le
      _ = V := by simp [P]
      _ ≤ D (f 1) * y := by unfold y; rw [mul_add,mul_one,mul_div_cancel₀ _ hD1.ne']; linarith
      _ ≤ Q y := by
        have hfy := (pf y hy).1
        apply mul_le_mul (hm hf1.le hfy.le (mf (mem_Ioi.mpr one_pos) hy h1.le)) _ hy.le (hp _ hfy).le
        rw [le_div_iff₀ (pk y hy)]
        have hky : y ≤ K y := le_add_of_nonneg_right (by positivity)
        nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hky)]
    obtain ⟨w,hw,h⟩ := isPreconnected_Ioi.intermediate_value₂ hx hy qcont
      (by unfold P; fun_prop) lo high
    exact ⟨w,hw,h⟩
  obtain ⟨w,hw,he⟩ := ex
  refine ⟨⟨(f w,w),(eqv _ _).mpr ⟨hw,rfl,he⟩,?_⟩,?_⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨hb,rfl,eq⟩ := (eqv a b).mp h
    have : b = w := by
      rcases lt_trichotomy b w with t|t|t
      · exact absurd (eq.symm.trans_le ((qmono hb hw t.le).trans_eq he)) (not_le.mpr (panti t))
      · exact t
      · exact absurd (he.symm.trans_le ((qmono hw hb t.le).trans_eq eq)) (not_le.mpr (panti t))
    rw [this]
  · intro l w h
    exact ((eqv _ _).mp h).2.1.trans_lt (pf w h.2.1).2.1

private lemma asOpt {N : ℕ} (hN : 3 ≤ N) (V lam T : ℝ) (C : ℝ → ℝ) (l w : ℝ) :
    IsSymRaceNE N V lam T C l w ↔ Opt ((N : ℝ)-1) V (lam*T) C l w := by
  let n := (N : ℝ) - 1
  let p := fun i => raceProfile N i l w
  have hsum (i : Fin N) : ∑ j ∈ Finset.univ.erase i, p i j = n*l := by
    rw [Finset.sum_congr rfl (f := p i) (g := fun _ => l) (fun j hj => if_neg (Finset.mem_erase.mp hj).1),
      Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have dw (i : Fin N) (x : ℝ) : racePayoff N V lam T C i i (Function.update (p i) i x) =
      Wpay V (lam*T) (n*l) C x := by
    have e : ∑ j ∈ Finset.univ.erase i, Function.update (p i) i x j = n*l := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    simp [racePayoff,Wpay,e,show x * lam * T = lam*T*x by ring]
  have dl (i j : Fin N) (hne : j ≠ i) (x : ℝ) :
      racePayoff N V lam T C i j (Function.update (p i) j x) =
        Lpay V (lam*T) (w+(n-1)*l) w C x := by
    let s := Finset.univ.erase i
    have hj : j ∈ s := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ j⟩
    have e : ∑ a ∈ s, Function.update (p i) j x a = x+(n-1)*l := by
      have e' := hsum i
      rw [← Finset.add_sum_erase s _ hj] at e' ⊢
      rw [Function.update_self,Finset.sum_congr rfl (g := p i) (fun a ha =>
        Function.update_of_ne (Finset.mem_erase.mp ha).1 _ _)]
      rw [show p i j = l from if_neg hne] at e'
      linarith
    unfold s at e
    simp only [racePayoff, if_neg hne,Function.update_self,Function.update_of_ne hne.symm,e,
      show p i i = w from if_pos rfl,Lpay]
    rw [show w + (x + (n-1)*l) = x + (w+(n-1)*l) by ring,
      show w*lam*T = lam*T*w by ring]
  have ow (i : Fin N) : racePayoff N V lam T C i i (p i) = Wpay V (lam*T) (n*l) C w := by
    have h := dw i (p i i)
    rw [Function.update_eq_self,show p i i = w from if_pos rfl] at h
    exact h
  have ol (i j : Fin N) (hne : j ≠ i) :
      racePayoff N V lam T C i j (p i) = Lpay V (lam*T) (w+(n-1)*l) w C l := by
    have h := dl i j hne (p i j)
    rw [Function.update_eq_self,show p i j = l from if_neg hne] at h
    exact h
  constructor
  · intro h
    let i : Fin N := ⟨0,by omega⟩
    let j : Fin N := ⟨1,by omega⟩
    have hne : j ≠ i := by simp [i,j]
    have hl := (h i).1 j
    have hw := (h i).1 i
    simp [raceProfile,hne] at hl hw
    refine ⟨hl,hw,fun x hx => ?_,fun x hx => ?_⟩
    · rw [← dl i j hne,← ol i j hne]; exact (h i).2 _ _ hx
    · rw [← dw i,← ow i]; exact (h i).2 _ _ hx
  · rintro ⟨hl,hw,lo,wo⟩ i
    refine ⟨fun j => ?_,fun j x hx => ?_⟩
    · unfold raceProfile; split <;> assumption
    · change racePayoff _ _ _ _ _ _ _ (Function.update (p i) _ _) ≤ racePayoff _ _ _ _ _ _ _ (p i)
      by_cases h : j = i
      · subst j; rw [dw,ow]; exact wo x hx
      · rw [dl i j h,ol i j h]; exact lo x hx

set_option maxHeartbeats 850000 in
private lemma continuation (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) :
    (∃! p : ℝ × ℝ, IsSymRaceNE N V lam T C p.1 p.2) ∧
    ∀ kl kw : ℝ, IsSymRaceNE N V lam T C kl kw →
      (0 < kl ∧ kl < kw) ∧
      raceLoserValue N V lam T C kl kw < raceWinnerValue N V lam T C kl kw ∧
          -C 0 < raceLoserValue N V lam T C kl kw := by
  let D := derivWithin C (Ici 0)
  let n := (N : ℝ)-1
  let t := lam*T
  have hn : 2 ≤ n := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    unfold n; linarith
  have hn0 : 0 < n := by linarith
  have ht := mul_pos hlam hT
  obtain ⟨_,hd,hdd,hm,hcv,_⟩ := hC
  have hmono : MonotoneOn D (Ici 0) := hcv.monotoneOn_derivWithin hd
  have hdpos (x : ℝ) (hx : 0 < x) : 0 < D x := by
    apply lt_of_lt_of_le _ (hcv.slope_le_derivWithin (mem_Ici.mpr le_rfl) hx.le hx (hd x hx.le))
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (hm (mem_Ici.mpr le_rfl) hx.le hx)) (sub_pos.mpr hx)
  have bound (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) : D x * (y-x) ≤ C y - C x := by
    rcases lt_trichotomy x y with h | rfl | h
    · have hs := hcv.derivWithin_le_slope hx.le hy h (hd x hx.le)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      exact hs
    · simp
    · have hs := hcv.slope_le_derivWithin hy hx.le h (hd x hx.le)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      unfold D
      linarith
  have eqs (l w : ℝ) : IsSymRaceNE N V lam T C l w ↔ Stationary n V t D l w := by
    rw [asOpt hN]
    exact ⟨stationary hn hV ht.le (fun x hx => (hd x hx).hasDerivWithinAt) hm hmono,
      optimal hn hV ht.le bound⟩
  obtain ⟨⟨p,hp,hu⟩,ord⟩ := stationaryRoot hn hV ht hdpos hmono hdd.continuousOn
  refine ⟨⟨p,(eqs _ _).mpr hp,fun q h => hu q ((eqs _ _).mp h)⟩,?_⟩
  intro l w h
  have s := (eqs l w).mp h
  have hlt := ord _ _ s
  have hl := s.1
  have hw := s.2.1
  have hwo := ((asOpt hN _ _ _ _ _ _).mp h).2.2.2 l hl.le
  let K := w+n*l
  let E := Real.exp (-(t*w))
  have hK : 0 < K := by unfold K; positivity
  have hE : 0 < E := Real.exp_pos _
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ht hw).le)
  have he' : Real.exp (-(t*l)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ht hl).le)
  refine ⟨⟨hl,hlt⟩,?_,?_⟩
  · unfold raceLoserValue raceWinnerValue
    rw [show w*lam*T = lam*T*w by ring]
    apply lt_of_lt_of_le _ hwo
    change V*(l/K*E)-C l < V*(1-n*l/(l+n*l)*Real.exp (-(t*l)))-C l
    apply sub_lt_sub_right
    apply mul_lt_mul_of_pos_left _ hV
    have hp := mul_le_of_le_one_right (show 0 ≤ l/K by positivity) he
    have hq := mul_le_of_le_one_right (show 0 ≤ n*l/(l+n*l) by positivity) he'
    have hr : l/K < l/(l+n*l) := div_lt_div_of_pos_left hl (by positivity)
      (by unfold K; linarith)
    have heq : l/(l+n*l) + n*l/(l+n*l) = 1 := by rw [← add_div,div_self (by positivity)]
    linarith
  · have b := bound l 0 hl le_rfl
    have e := s.2.2.1
    rw [e] at b
    unfold raceLoserValue
    rw [show w*lam*T = lam*T*w by ring]
    change V*E/K^2*(K-l)*(0-l) ≤ _ at b
    change -C 0 < V*(l/K*E)-C l
    have hp : V*E/K^2*(K-l)*l < V*(l/K*E) := by field_simp; linarith
    linarith

private noncomputable def ranks {N : ℕ} (x : Fin N → ℝ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    (fun σ => ∀ p q : Fin N, p ≤ q → x (σ q) ≤ x (σ p))

private lemma ranked {N : ℕ} (x : Fin N → ℝ) : 0 < ((ranks x).card : ℝ) := by
  have h : (ranks x).Nonempty := by
    let f := fun j => -x j
    refine ⟨Tuple.sort f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p q hpq => ?_⟩⟩
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hpq)
  exact_mod_cast Finset.card_pos.mpr h

private lemma gsp_one {N : ℕ} (hN : 3 ≤ N) (uw ul b : ℝ) (i : Fin N) (x : Fin N → ℝ)
    (hb : ∀ j, j ≠ i → x j = b) : gspPayoff N 1 uw ul i x =
      (∑ σ ∈ ranks x, if (σ.symm i).val < 1 then uw-b else ul) / (ranks x).card := by
  classical
  unfold gspPayoff
  dsimp only
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs with hwin hnext
  · rw [hb _ (by
      intro eq
      have h := congrArg Fin.val (σ.injective (eq.trans (σ.apply_symm_apply i).symm))
      simp at h)]
  · omega
  · rfl

private lemma deviation {N : ℕ} (hN : 3 ≤ N) (uw ul b v y : ℝ) (i : Fin N)
    (h : ∀ σ ∈ ranks (Function.update (fun _ => b) i y),
      (if (σ.symm i).val < 1 then uw-b else ul) = v) :
    gspPayoff N 1 uw ul i (Function.update (fun _ => b) i y) = v := by
  rw [gsp_one hN uw ul b i _ (fun j hj => Function.update_of_ne hj _ _),
    Finset.sum_congr rfl (g := fun _ => v) h, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (ranked _).ne']

private lemma strictMean {N : ℕ} (hN : 3 ≤ N) (uw ul b v : ℝ) (i : Fin N)
    (hw : uw-b ≤ v) (hl : ul ≤ v) (hi : (if i.val < 1 then uw-b else ul) < v) :
    gspPayoff N 1 uw ul i (fun _ => b) < v := by
  rw [gsp_one hN uw ul b i _ (fun _ _ => rfl), div_lt_iff₀ (ranked _),
    mul_comm v, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_lt_sum
  · intro σ _
    split <;> assumption
  · exact ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ _ => le_rfl⟩,hi⟩

private lemma bid_unique {N : ℕ} (hN : 3 ≤ N) {uw ul b : ℝ} (hv : ul < uw) :
    IsPureNE (Ici (0 : ℝ)) (gspPayoff N 1 uw ul) (fun _ => b) ↔ b = uw-ul := by
  let z : Fin N := ⟨0,by omega⟩
  let o : Fin N := ⟨1,by omega⟩
  constructor
  · intro h
    have hb : 0 ≤ b := h.1 z
    rcases lt_trichotomy b (uw-ul) with hlo|he|hhi
    · have hlt : ul < uw-b := by linarith
      have hbase := strictMean hN uw ul b (uw-b) o le_rfl hlt.le (by simpa [o])
      have hdev := h.2 o (b+1) (mem_Ici.mpr (by linarith))
      rw [deviation hN uw ul b (uw-b)] at hdev
      · exact (not_le.mpr hbase hdev).elim
      intro σ hσ
      apply if_pos
      by_contra! bad
      have hne : σ z ≠ o := by
        intro e
        have he := congrArg Fin.val (σ.injective (e.trans (σ.apply_symm_apply o).symm))
        change 0 = (σ.symm o).val at he
        omega
      have hq := (Finset.mem_filter.mp hσ).2 z (σ.symm o) (by exact Nat.zero_le _)
      rw [σ.apply_symm_apply,Function.update_self,Function.update_of_ne hne] at hq
      linarith
    · exact he
    · have hlt : uw-b < ul := by linarith
      have hbase := strictMean hN uw ul b ul z hlt.le le_rfl (by simpa [z])
      have hdev := h.2 z 0 (mem_Ici.mpr le_rfl)
      rw [deviation hN uw ul b ul] at hdev
      · exact (not_le.mpr hbase hdev).elim
      intro σ hσ
      apply if_neg
      intro bad
      have hne : σ o ≠ z := by
        intro e
        have he := congrArg Fin.val (σ.injective (e.trans (σ.apply_symm_apply z).symm))
        change 1 = (σ.symm z).val at he
        omega
      have hq := (Finset.mem_filter.mp hσ).2 (σ.symm z) o (by exact bad.le)
      rw [σ.apply_symm_apply,Function.update_self,Function.update_of_ne hne] at hq
      linarith
  · rintro rfl
    refine ⟨fun _ => sub_nonneg.mpr hv.le,fun i y hy => ?_⟩
    have hd (x : ℝ) := deviation hN uw ul (uw-ul) ul x i (fun _ _ => by simp)
    have h := hd (uw-ul)
    rw [Function.update_eq_self] at h
    rw [hd,h]

theorem solution (N : ℕ) (hN : 3 ≤ N) (V lam T : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hT : 0 < T) (C : ℝ → ℝ) (hC : IsLatencyCost C) :
    (∃! p : ℝ × ℝ × ℝ, IsSymSPNE N V lam T C p.1 p.2.1 p.2.2) ∧
    ∀ b kl kw : ℝ, IsSymSPNE N V lam T C b kl kw →
      IsSymRaceNE N V lam T C kl kw ∧
      b = raceWinnerValue N V lam T C kl kw - raceLoserValue N V lam T C kl kw := by
  obtain ⟨⟨⟨l,w⟩,he,hu⟩,ho⟩ := continuation N hN V lam T hV hlam hT C hC
  let bid := fun a b => raceWinnerValue N V lam T C a b - raceLoserValue N V lam T C a b
  have eq (b a d : ℝ) (h : IsSymSPNE N V lam T C b a d) :
      IsSymRaceNE N V lam T C a d ∧ b = bid a d :=
    ⟨h.1,(bid_unique hN (ho a d h.1).2.1).mp h.2⟩
  refine ⟨⟨(bid l w,l,w),⟨he,(bid_unique hN (ho l w he).2.1).mpr rfl⟩,?_⟩,eq⟩
  rintro ⟨b,a,d⟩ h
  obtain ⟨hr,hb⟩ := eq b a d h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hu (a,d) hr)
  rw [hb]
